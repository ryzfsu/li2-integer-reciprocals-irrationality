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
def q11EdgeS001G034082F01U : Rat := ((782163360277779863429 : Rat) / 200654437900266605000)
def q11EdgeS001G034082F01LogArgument : Rat := ((612465909719585683373197175406633891638041 : Rat) / 40262203449071947362832730078226025000000)
def q11EdgeS001G034082F01AtanArgument : Rat := ((782163360277779863429 : Rat) / 26198999190000000000)
theorem q11EdgeS001G034082F01U_exact : q11EdgeS001G034082X + frequencyEdge 1 = q11EdgeS001G034082F01U := by
  have hBridge1 : q11EdgeS001G034082X = N3.frac (481181703427379955929) (200654437900266605000) := rfl
  have hBridge2 : frequencyEdge 1 = N3.frac (3) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200654437900266605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (200654437900266605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((481181703427379955929 : Int) * 2 + (3 : Int) * 200654437900266605000) * (200654437900266605000 : Int) = (782163360277779863429 : Int) * 200654437900266605000 * 2 := rfl
  have hBridge7 : (q11EdgeS001G034082X + frequencyEdge 1) = N3.frac (782163360277779863429) (200654437900266605000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G034082F01U = N3.frac (782163360277779863429) (200654437900266605000) := rfl
  have hInt9 : (200654437900266605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (200654437900266605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (782163360277779863429 : Int) * 200654437900266605000 = (782163360277779863429 : Int) * 200654437900266605000 := rfl
  have hBridge12 : (q11EdgeS001G034082X + frequencyEdge 1) = q11EdgeS001G034082F01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G034082F01LogArgument_exact : q11EdgeS001G034082F01U ^ 2 + q11EdgeS001G034082Y ^ 2 = q11EdgeS001G034082F01LogArgument := by
  have hBridge1 : q11EdgeS001G034082F01U = N3.frac (782163360277779863429) (200654437900266605000) := rfl
  have hInt2 : (200654437900266605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (200654437900266605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (40262203449071947362832730078226025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (782163360277779863429 : Int) * (782163360277779863429 : Int) * (40262203449071947362832730078226025000000 : Int) = (611779522161028062717097175406633891638041 : Int) * 200654437900266605000 * 200654437900266605000 := rfl
  have hBridge6 : (q11EdgeS001G034082F01U * q11EdgeS001G034082F01U) = N3.frac (611779522161028062717097175406633891638041) (40262203449071947362832730078226025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G034082F01U ^ 2) = (q11EdgeS001G034082F01U * q11EdgeS001G034082F01U) := pow_two q11EdgeS001G034082F01U
  have hBridge8 : (q11EdgeS001G034082F01U ^ 2) = N3.frac (611779522161028062717097175406633891638041) (40262203449071947362832730078226025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((611779522161028062717097175406633891638041 : Int) * 1610488137962877894513309203129041 + (27455502342304826244000000000000 : Int) * 40262203449071947362832730078226025000000) * (40262203449071947362832730078226025000000 : Int) = (612465909719585683373197175406633891638041 : Int) * 40262203449071947362832730078226025000000 * 1610488137962877894513309203129041 := rfl
  have hBridge21 : ((q11EdgeS001G034082F01U ^ 2) + (q11EdgeS001G034082Y ^ 2)) = N3.frac (612465909719585683373197175406633891638041) (40262203449071947362832730078226025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G034082F01LogArgument = N3.frac (612465909719585683373197175406633891638041) (40262203449071947362832730078226025000000) := rfl
  have hInt23 : (40262203449071947362832730078226025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (40262203449071947362832730078226025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (612465909719585683373197175406633891638041 : Int) * 40262203449071947362832730078226025000000 = (612465909719585683373197175406633891638041 : Int) * 40262203449071947362832730078226025000000 := rfl
  have hBridge26 : ((q11EdgeS001G034082F01U ^ 2) + (q11EdgeS001G034082Y ^ 2)) = q11EdgeS001G034082F01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G034082F01AtanArgument_exact : q11EdgeS001G034082F01U / q11EdgeS001G034082Y = q11EdgeS001G034082F01AtanArgument := by
  have hBridge1 : q11EdgeS001G034082F01U = N3.frac (782163360277779863429) (200654437900266605000) := rfl
  have hBridge2 : q11EdgeS001G034082Y = N3.frac (5239799838000000) (40130887580053321) := rfl
  have hInt3 : (200654437900266605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (40130887580053321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (26198999190000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5239799838000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (782163360277779863429 : Int) * 40130887580053321 * (26198999190000000000 : Int) = (782163360277779863429 : Int) * 200654437900266605000 * (5239799838000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G034082F01U / q11EdgeS001G034082Y) = N3.frac (782163360277779863429) (26198999190000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G034082F01AtanArgument = N3.frac (782163360277779863429) (26198999190000000000) := rfl
  have hInt10 : (26198999190000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (26198999190000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (782163360277779863429 : Int) * 26198999190000000000 = (782163360277779863429 : Int) * 26198999190000000000 := rfl
  have hBridge13 : (q11EdgeS001G034082F01U / q11EdgeS001G034082Y) = q11EdgeS001G034082F01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G034082F01LogK : Int := 4
def q11EdgeS001G034082F01LogDown : Rat := ((522678011001 : Rat) / 549755813888)
def q11EdgeS001G034082F01LogUp : Rat := ((1045356022003 : Rat) / 1099511627776)
def q11EdgeS001G034082F01LogY : Rat := ((-27077802887 : Rat) / 1072433824889)
theorem q11EdgeS001G034082F01LogK_exact : logRed q11EdgeS001G034082F01LogArgument = q11EdgeS001G034082F01LogK := by
  have hBridge1 : q11EdgeS001G034082F01LogArgument = N3.frac (612465909719585683373197175406633891638041) (40262203449071947362832730078226025000000) := rfl
  have hInt2 : (40262203449071947362832730078226025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (16621385044182762639875640649857350099561 : Int) * 612465909719585683373197175406633891638041 + (-252843382622159085185953827495293532228109 : Int) * 40262203449071947362832730078226025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G034082F01LogArgument.num = (612465909719585683373197175406633891638041 : Int) ∧ q11EdgeS001G034082F01LogArgument.den = (40262203449071947362832730078226025000000 : Nat) := N3.canonical hInt2 (16621385044182762639875640649857350099561) (-252843382622159085185953827495293532228109) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 138 ≤ 612465909719585683373197175406633891638041 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (612465909719585683373197175406633891638041 : Nat) < 2 ^ (138 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 612465909719585683373197175406633891638041 = 138 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 134 ≤ 40262203449071947362832730078226025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (40262203449071947362832730078226025000000 : Nat) < 2 ^ (134 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 40262203449071947362832730078226025000000 = 134 := N3.log2 hInt8 hInt9
  have hBridge11 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt12 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt13 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge14 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (4 : Int) = (16 : Rat) := hBridge14
  have hBridge16 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge15.trans hBridge11
  have hInt17 : (40262203449071947362832730078226025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (644195255185151157805323681251616400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (612465909719585683373197175406633891638041 : Int) * 1 * (644195255185151157805323681251616400000000 : Int) = (612465909719585683373197175406633891638041 : Int) * 40262203449071947362832730078226025000000 * (16 : Int) := rfl
  have hBridge22 : (q11EdgeS001G034082F01LogArgument / pow2z (4 : Int)) = N3.frac (612465909719585683373197175406633891638041) (644195255185151157805323681251616400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (644195255185151157805323681251616400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 644195255185151157805323681251616399999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (612465909719585683373197175406633891638041 : Int) * 3 ≤ (4 : Int) * 644195255185151157805323681251616400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 739383291581847581101703198786563925085877 rfl
  have hBridge42 : (q11EdgeS001G034082F01LogArgument / pow2z (4 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (644195255185151157805323681251616400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 644195255185151157805323681251616399999999 rfl
  have hInt45 : (2 : Int) * 644195255185151157805323681251616400000000 ≤ (612465909719585683373197175406633891638041 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 549007218788454734508944163716668874914123 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS001G034082F01LogArgument / pow2z (4 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (138 : Int) - 134 = 4 := rfl
  have he : (Nat.log2 q11EdgeS001G034082F01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G034082F01LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 612465909719585683373197175406633891638041 : Int) - (Nat.log2 40262203449071947362832730078226025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS001G034082F01LogArgument (4) he hBridge42 hBridge46
theorem q11EdgeS001G034082F01LogDown_exact : rdn (q11EdgeS001G034082F01LogArgument / pow2z q11EdgeS001G034082F01LogK) = q11EdgeS001G034082F01LogDown := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G034082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS001G034082F01LogK]
  have hBridge8 : pow2z q11EdgeS001G034082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G034082F01LogArgument = N3.frac (612465909719585683373197175406633891638041) (40262203449071947362832730078226025000000) := rfl
  have hInt10 : (40262203449071947362832730078226025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (644195255185151157805323681251616400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (612465909719585683373197175406633891638041 : Int) * 1 * (644195255185151157805323681251616400000000 : Int) = (612465909719585683373197175406633891638041 : Int) * 40262203449071947362832730078226025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS001G034082F01LogArgument / pow2z q11EdgeS001G034082F01LogK) = N3.frac (612465909719585683373197175406633891638041) (644195255185151157805323681251616400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (644195255185151157805323681251616400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1045356022002 : Int) * 644195255185151157805323681251616400000000 ≤ (612465909719585683373197175406633891638041 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 177436131531648649557076567368022113826816 rfl
  have hInt18 : (612465909719585683373197175406633891638041 : Int) * 1099511627776 < ((1045356022002 : Int)+1) * 644195255185151157805323681251616400000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 466759123653502508248247113883594286173183 rfl
  have hBridge19 : (rdn (q11EdgeS001G034082F01LogArgument / pow2z q11EdgeS001G034082F01LogK)) = N3.frac (1045356022002) 1099511627776 := root129_rdn_cert (1045356022002 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G034082F01LogDown = N3.frac (522678011001) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1045356022002 : Int) * 549755813888 = (522678011001 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G034082F01LogArgument / pow2z q11EdgeS001G034082F01LogK)) = q11EdgeS001G034082F01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G034082F01LogUp_exact : rup (q11EdgeS001G034082F01LogArgument / pow2z q11EdgeS001G034082F01LogK) = q11EdgeS001G034082F01LogUp := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G034082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS001G034082F01LogK]
  have hBridge8 : pow2z q11EdgeS001G034082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G034082F01LogArgument = N3.frac (612465909719585683373197175406633891638041) (40262203449071947362832730078226025000000) := rfl
  have hInt10 : (40262203449071947362832730078226025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (644195255185151157805323681251616400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (612465909719585683373197175406633891638041 : Int) * 1 * (644195255185151157805323681251616400000000 : Int) = (612465909719585683373197175406633891638041 : Int) * 40262203449071947362832730078226025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS001G034082F01LogArgument / pow2z q11EdgeS001G034082F01LogK) = N3.frac (612465909719585683373197175406633891638041) (644195255185151157805323681251616400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (644195255185151157805323681251616400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1045356022003 : Int)-1) * 644195255185151157805323681251616400000000 < (612465909719585683373197175406633891638041 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 177436131531648649557076567368022113826815 rfl
  have hInt18 : (612465909719585683373197175406633891638041 : Int) * 1099511627776 ≤ (1045356022003 : Int) * 644195255185151157805323681251616400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 466759123653502508248247113883594286173184 rfl
  have hBridge19 : (rup (q11EdgeS001G034082F01LogArgument / pow2z q11EdgeS001G034082F01LogK)) = N3.frac (1045356022003) 1099511627776 := root129_rup_cert (1045356022003 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G034082F01LogUp = N3.frac (1045356022003) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1045356022003 : Int) * 1099511627776 = (1045356022003 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G034082F01LogArgument / pow2z q11EdgeS001G034082F01LogK)) = q11EdgeS001G034082F01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G034082F01LogY_exact : logCoordinate q11EdgeS001G034082F01LogDown = q11EdgeS001G034082F01LogY := by
  have hBridge1 : q11EdgeS001G034082F01LogDown = N3.frac (522678011001) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((522678011001 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-27077802887 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS001G034082F01LogDown - (1 : Rat)) = N3.frac (-27077802887) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((522678011001 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1072433824889 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS001G034082F01LogDown + (1 : Rat)) = N3.frac (1072433824889) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1072433824889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1072433824889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-27077802887 : Int) * 549755813888 * (1072433824889 : Int) = (-27077802887 : Int) * 549755813888 * (1072433824889 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G034082F01LogDown - (1 : Rat)) / (q11EdgeS001G034082F01LogDown + (1 : Rat))) = N3.frac (-27077802887) (1072433824889) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G034082F01LogDown = ((q11EdgeS001G034082F01LogDown - (1 : Rat)) / (q11EdgeS001G034082F01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G034082F01LogDown = N3.frac (-27077802887) (1072433824889) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G034082F01LogY = N3.frac (-27077802887) (1072433824889) := rfl
  have hInt23 : (1072433824889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1072433824889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-27077802887 : Int) * 1072433824889 = (-27077802887 : Int) * 1072433824889 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G034082F01LogDown = q11EdgeS001G034082F01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G034082F01LogH0 : Rat := ((996328483450232320783486180682641962048549169721452675459126509500120338676478696808615619793751834496009675098434957911284 : Rat) / 996116724888146507084349525108158607468328998863596080249041954006536128272289952930852254767877715795836053229179803722495)
def q11EdgeS001G034082F01LogH1 : Rat := ((288811268724837523978613402614731114093961811211334959473451646643696800106413164136953947654552581 : Rat) / 866102366778545037842048396292735084959956379986990059927151151614672248785567329813093887764962095)
def q11EdgeS001G034082F01LogH2 : Rat := ((150680144896944879648922013279192061554547606387862378149299795141056860064 : Rat) / 753057639729550251856089850593200878180829182715384202552732459558980569695)
def q11EdgeS001G034082F01LogH3 : Rat := ((18716927891084047552454028625676302445306153620025 : Rat) / 130953529399612562520489074114239279537476923197059)
def q11EdgeS001G034082F01LogH4 : Rat := ((12657856263109238504298452 : Rat) / 113861316567838981270369779)
def q11EdgeS001G034082F01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G034082F01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G034082F01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G034082F01LogP1 : Rat := ((733207409187225534769 : Rat) / 1150114308766050315862321)
def q11EdgeS001G034082F01LogP2 : Rat := ((537593104887043579528289207911538027883361 : Rat) / 1322762923228409722429182566810497773105827507041)
def q11EdgeS001G034082F01LogP3 : Rat := ((394167247631145617166626213852073026344258005937390896382078609 : Rat) / 1521328565110202529002201718370102784203695318616937782934813049614102161)
def q11EdgeS001G034082F01LogP4 : Rat := ((289006346422091839390614014164090512392650282377404925610628918646941015917820656321 : Rat) / 1749701751067767753216259386449969868605972484822202141266972023463984340980944100632512904575681)
def q11EdgeS001G034082F01LogP5 : Rat := ((211901594498807745680147254669880673314035090884288596474115466181500071221022767959013996025733785124849 : Rat) / 2012357019976053549665352575976077994885513129017365818684933240417244703580383743294651019733086294537042531776120815601)
def q11EdgeS001G034082F01LogP6 : Rat := ((155367819105112870147714780052851278201994753940986767993075186100759506975366655274204444747015559995026925411871391455374881 : Rat) / 2314440603020267735624725441495526326055291950719605682587734756629886928234829524713450662069699529728943585639800119986311632420919242144869921)
theorem q11EdgeS001G034082F01LogH6_exact : hsum (q11EdgeS001G034082F01LogY ^ 2) 6 0 = q11EdgeS001G034082F01LogH6 := by
  have hBridge1 : q11EdgeS001G034082F01LogY = N3.frac (-27077802887) (1072433824889) := rfl
  have hInt2 : (1072433824889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1072433824889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1150114308766050315862321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-27077802887 : Int) * (-27077802887 : Int) * (1150114308766050315862321 : Int) = (733207409187225534769 : Int) * 1072433824889 * 1072433824889 := rfl
  have hBridge6 : (q11EdgeS001G034082F01LogY * q11EdgeS001G034082F01LogY) = N3.frac (733207409187225534769) (1150114308766050315862321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G034082F01LogY ^ 2) = (q11EdgeS001G034082F01LogY * q11EdgeS001G034082F01LogY) := pow_two q11EdgeS001G034082F01LogY
  have hBridge8 : (q11EdgeS001G034082F01LogY ^ 2) = N3.frac (733207409187225534769) (1150114308766050315862321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G034082F01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G034082F01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G034082F01LogH5_exact : hsum (q11EdgeS001G034082F01LogY ^ 2) 5 1 = q11EdgeS001G034082F01LogH5 := by
  have hBridge1 : q11EdgeS001G034082F01LogY = N3.frac (-27077802887) (1072433824889) := rfl
  have hInt2 : (1072433824889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1072433824889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1150114308766050315862321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-27077802887 : Int) * (-27077802887 : Int) * (1150114308766050315862321 : Int) = (733207409187225534769 : Int) * 1072433824889 * 1072433824889 := rfl
  have hBridge6 : (q11EdgeS001G034082F01LogY * q11EdgeS001G034082F01LogY) = N3.frac (733207409187225534769) (1150114308766050315862321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G034082F01LogY ^ 2) = (q11EdgeS001G034082F01LogY * q11EdgeS001G034082F01LogY) := pow_two q11EdgeS001G034082F01LogY
  have hBridge8 : (q11EdgeS001G034082F01LogY ^ 2) = N3.frac (733207409187225534769) (1150114308766050315862321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G034082F01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G034082F01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1150114308766050315862321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (733207409187225534769 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1150114308766050315862321 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G034082F01LogY ^ 2) * q11EdgeS001G034082F01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G034082F01LogY ^ 2) * q11EdgeS001G034082F01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G034082F01LogY ^ 2) * q11EdgeS001G034082F01LogH6)) = q11EdgeS001G034082F01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G034082F01LogY ^ 2) 5 0 q11EdgeS001G034082F01LogH6 q11EdgeS001G034082F01LogH5 q11EdgeS001G034082F01LogH6_exact hBridge32
theorem q11EdgeS001G034082F01LogH4_exact : hsum (q11EdgeS001G034082F01LogY ^ 2) 4 2 = q11EdgeS001G034082F01LogH4 := by
  have hBridge1 : q11EdgeS001G034082F01LogY = N3.frac (-27077802887) (1072433824889) := rfl
  have hInt2 : (1072433824889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1072433824889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1150114308766050315862321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-27077802887 : Int) * (-27077802887 : Int) * (1150114308766050315862321 : Int) = (733207409187225534769 : Int) * 1072433824889 * 1072433824889 := rfl
  have hBridge6 : (q11EdgeS001G034082F01LogY * q11EdgeS001G034082F01LogY) = N3.frac (733207409187225534769) (1150114308766050315862321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G034082F01LogY ^ 2) = (q11EdgeS001G034082F01LogY * q11EdgeS001G034082F01LogY) := pow_two q11EdgeS001G034082F01LogY
  have hBridge8 : (q11EdgeS001G034082F01LogY ^ 2) = N3.frac (733207409187225534769) (1150114308766050315862321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G034082F01LogH4 = N3.frac (12657856263109238504298452) (113861316567838981270369779) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G034082F01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1150114308766050315862321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (12651257396426553474485531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (733207409187225534769 : Int) * (1 : Int) * (12651257396426553474485531 : Int) = (733207409187225534769 : Int) * 1150114308766050315862321 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G034082F01LogY ^ 2) * q11EdgeS001G034082F01LogH5) = N3.frac (733207409187225534769) (12651257396426553474485531) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (12651257396426553474485531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (113861316567838981270369779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 12651257396426553474485531 + (733207409187225534769 : Int) * 9) * (113861316567838981270369779 : Int) = (12657856263109238504298452 : Int) * 9 * 12651257396426553474485531 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G034082F01LogY ^ 2) * q11EdgeS001G034082F01LogH5)) = N3.frac (12657856263109238504298452) (113861316567838981270369779) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (113861316567838981270369779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (113861316567838981270369779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (12657856263109238504298452 : Int) * 113861316567838981270369779 = (12657856263109238504298452 : Int) * 113861316567838981270369779 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G034082F01LogY ^ 2) * q11EdgeS001G034082F01LogH5)) = q11EdgeS001G034082F01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G034082F01LogY ^ 2) 4 1 q11EdgeS001G034082F01LogH5 q11EdgeS001G034082F01LogH4 q11EdgeS001G034082F01LogH5_exact hBridge32
theorem q11EdgeS001G034082F01LogH3_exact : hsum (q11EdgeS001G034082F01LogY ^ 2) 3 3 = q11EdgeS001G034082F01LogH3 := by
  have hBridge1 : q11EdgeS001G034082F01LogY = N3.frac (-27077802887) (1072433824889) := rfl
  have hInt2 : (1072433824889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1072433824889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1150114308766050315862321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-27077802887 : Int) * (-27077802887 : Int) * (1150114308766050315862321 : Int) = (733207409187225534769 : Int) * 1072433824889 * 1072433824889 := rfl
  have hBridge6 : (q11EdgeS001G034082F01LogY * q11EdgeS001G034082F01LogY) = N3.frac (733207409187225534769) (1150114308766050315862321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G034082F01LogY ^ 2) = (q11EdgeS001G034082F01LogY * q11EdgeS001G034082F01LogY) := pow_two q11EdgeS001G034082F01LogY
  have hBridge8 : (q11EdgeS001G034082F01LogY ^ 2) = N3.frac (733207409187225534769) (1150114308766050315862321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G034082F01LogH3 = N3.frac (18716927891084047552454028625676302445306153620025) (130953529399612562520489074114239279537476923197059) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G034082F01LogH4 = N3.frac (12657856263109238504298452) (113861316567838981270369779) := rfl
  have hInt19 : (1150114308766050315862321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (113861316567838981270369779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (130953529399612562520489074114239279537476923197059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (733207409187225534769 : Int) * (12657856263109238504298452 : Int) * (130953529399612562520489074114239279537476923197059 : Int) = (9280833996538620955589466499262511380878877588 : Int) * 1150114308766050315862321 * 113861316567838981270369779 := rfl
  have hBridge23 : ((q11EdgeS001G034082F01LogY ^ 2) * q11EdgeS001G034082F01LogH4) = N3.frac (9280833996538620955589466499262511380878877588) (130953529399612562520489074114239279537476923197059) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (130953529399612562520489074114239279537476923197059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (130953529399612562520489074114239279537476923197059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 130953529399612562520489074114239279537476923197059 + (9280833996538620955589466499262511380878877588 : Int) * 7) * (130953529399612562520489074114239279537476923197059 : Int) = (18716927891084047552454028625676302445306153620025 : Int) * 7 * 130953529399612562520489074114239279537476923197059 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G034082F01LogY ^ 2) * q11EdgeS001G034082F01LogH4)) = N3.frac (18716927891084047552454028625676302445306153620025) (130953529399612562520489074114239279537476923197059) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (130953529399612562520489074114239279537476923197059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (130953529399612562520489074114239279537476923197059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (18716927891084047552454028625676302445306153620025 : Int) * 130953529399612562520489074114239279537476923197059 = (18716927891084047552454028625676302445306153620025 : Int) * 130953529399612562520489074114239279537476923197059 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G034082F01LogY ^ 2) * q11EdgeS001G034082F01LogH4)) = q11EdgeS001G034082F01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G034082F01LogY ^ 2) 3 2 q11EdgeS001G034082F01LogH4 q11EdgeS001G034082F01LogH3 q11EdgeS001G034082F01LogH4_exact hBridge32
theorem q11EdgeS001G034082F01LogH2_exact : hsum (q11EdgeS001G034082F01LogY ^ 2) 2 4 = q11EdgeS001G034082F01LogH2 := by
  have hBridge1 : q11EdgeS001G034082F01LogY = N3.frac (-27077802887) (1072433824889) := rfl
  have hInt2 : (1072433824889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1072433824889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1150114308766050315862321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-27077802887 : Int) * (-27077802887 : Int) * (1150114308766050315862321 : Int) = (733207409187225534769 : Int) * 1072433824889 * 1072433824889 := rfl
  have hBridge6 : (q11EdgeS001G034082F01LogY * q11EdgeS001G034082F01LogY) = N3.frac (733207409187225534769) (1150114308766050315862321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G034082F01LogY ^ 2) = (q11EdgeS001G034082F01LogY * q11EdgeS001G034082F01LogY) := pow_two q11EdgeS001G034082F01LogY
  have hBridge8 : (q11EdgeS001G034082F01LogY ^ 2) = N3.frac (733207409187225534769) (1150114308766050315862321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G034082F01LogH2 = N3.frac (150680144896944879648922013279192061554547606387862378149299795141056860064) (753057639729550251856089850593200878180829182715384202552732459558980569695) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G034082F01LogH3 = N3.frac (18716927891084047552454028625676302445306153620025) (130953529399612562520489074114239279537476923197059) := rfl
  have hInt19 : (1150114308766050315862321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (130953529399612562520489074114239279537476923197059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (150611527945910050371217970118640175636165836543076840510546491911796113939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (733207409187225534769 : Int) * (18716927891084047552454028625676302445306153620025 : Int) * (150611527945910050371217970118640175636165836543076840510546491911796113939 : Int) = (13723390206965855540808632110377183676353968957107527750660645852149225 : Int) * 1150114308766050315862321 * 130953529399612562520489074114239279537476923197059 := rfl
  have hBridge23 : ((q11EdgeS001G034082F01LogY ^ 2) * q11EdgeS001G034082F01LogH3) = N3.frac (13723390206965855540808632110377183676353968957107527750660645852149225) (150611527945910050371217970118640175636165836543076840510546491911796113939) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (150611527945910050371217970118640175636165836543076840510546491911796113939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (753057639729550251856089850593200878180829182715384202552732459558980569695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 150611527945910050371217970118640175636165836543076840510546491911796113939 + (13723390206965855540808632110377183676353968957107527750660645852149225 : Int) * 5) * (753057639729550251856089850593200878180829182715384202552732459558980569695 : Int) = (150680144896944879648922013279192061554547606387862378149299795141056860064 : Int) * 5 * 150611527945910050371217970118640175636165836543076840510546491911796113939 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G034082F01LogY ^ 2) * q11EdgeS001G034082F01LogH3)) = N3.frac (150680144896944879648922013279192061554547606387862378149299795141056860064) (753057639729550251856089850593200878180829182715384202552732459558980569695) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (753057639729550251856089850593200878180829182715384202552732459558980569695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (753057639729550251856089850593200878180829182715384202552732459558980569695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (150680144896944879648922013279192061554547606387862378149299795141056860064 : Int) * 753057639729550251856089850593200878180829182715384202552732459558980569695 = (150680144896944879648922013279192061554547606387862378149299795141056860064 : Int) * 753057639729550251856089850593200878180829182715384202552732459558980569695 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G034082F01LogY ^ 2) * q11EdgeS001G034082F01LogH3)) = q11EdgeS001G034082F01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G034082F01LogY ^ 2) 2 3 q11EdgeS001G034082F01LogH3 q11EdgeS001G034082F01LogH2 q11EdgeS001G034082F01LogH3_exact hBridge32
theorem q11EdgeS001G034082F01LogH1_exact : hsum (q11EdgeS001G034082F01LogY ^ 2) 1 5 = q11EdgeS001G034082F01LogH1 := by
  have hBridge1 : q11EdgeS001G034082F01LogY = N3.frac (-27077802887) (1072433824889) := rfl
  have hInt2 : (1072433824889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1072433824889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1150114308766050315862321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-27077802887 : Int) * (-27077802887 : Int) * (1150114308766050315862321 : Int) = (733207409187225534769 : Int) * 1072433824889 * 1072433824889 := rfl
  have hBridge6 : (q11EdgeS001G034082F01LogY * q11EdgeS001G034082F01LogY) = N3.frac (733207409187225534769) (1150114308766050315862321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G034082F01LogY ^ 2) = (q11EdgeS001G034082F01LogY * q11EdgeS001G034082F01LogY) := pow_two q11EdgeS001G034082F01LogY
  have hBridge8 : (q11EdgeS001G034082F01LogY ^ 2) = N3.frac (733207409187225534769) (1150114308766050315862321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G034082F01LogH1 = N3.frac (288811268724837523978613402614731114093961811211334959473451646643696800106413164136953947654552581) (866102366778545037842048396292735084959956379986990059927151151614672248785567329813093887764962095) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G034082F01LogH2 = N3.frac (150680144896944879648922013279192061554547606387862378149299795141056860064) (753057639729550251856089850593200878180829182715384202552732459558980569695) := rfl
  have hInt19 : (1150114308766050315862321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (753057639729550251856089850593200878180829182715384202552732459558980569695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (866102366778545037842048396292735084959956379986990059927151151614672248785567329813093887764962095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (733207409187225534769 : Int) * (150680144896944879648922013279192061554547606387862378149299795141056860064 : Int) * (866102366778545037842048396292735084959956379986990059927151151614672248785567329813093887764962095 : Int) = (110479798655844697930603850486085773976351215671606164401262772139383844557387532589318399565216 : Int) * 1150114308766050315862321 * 753057639729550251856089850593200878180829182715384202552732459558980569695 := rfl
  have hBridge23 : ((q11EdgeS001G034082F01LogY ^ 2) * q11EdgeS001G034082F01LogH2) = N3.frac (110479798655844697930603850486085773976351215671606164401262772139383844557387532589318399565216) (866102366778545037842048396292735084959956379986990059927151151614672248785567329813093887764962095) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (866102366778545037842048396292735084959956379986990059927151151614672248785567329813093887764962095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (866102366778545037842048396292735084959956379986990059927151151614672248785567329813093887764962095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 866102366778545037842048396292735084959956379986990059927151151614672248785567329813093887764962095 + (110479798655844697930603850486085773976351215671606164401262772139383844557387532589318399565216 : Int) * 3) * (866102366778545037842048396292735084959956379986990059927151151614672248785567329813093887764962095 : Int) = (288811268724837523978613402614731114093961811211334959473451646643696800106413164136953947654552581 : Int) * 3 * 866102366778545037842048396292735084959956379986990059927151151614672248785567329813093887764962095 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G034082F01LogY ^ 2) * q11EdgeS001G034082F01LogH2)) = N3.frac (288811268724837523978613402614731114093961811211334959473451646643696800106413164136953947654552581) (866102366778545037842048396292735084959956379986990059927151151614672248785567329813093887764962095) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (866102366778545037842048396292735084959956379986990059927151151614672248785567329813093887764962095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (866102366778545037842048396292735084959956379986990059927151151614672248785567329813093887764962095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (288811268724837523978613402614731114093961811211334959473451646643696800106413164136953947654552581 : Int) * 866102366778545037842048396292735084959956379986990059927151151614672248785567329813093887764962095 = (288811268724837523978613402614731114093961811211334959473451646643696800106413164136953947654552581 : Int) * 866102366778545037842048396292735084959956379986990059927151151614672248785567329813093887764962095 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G034082F01LogY ^ 2) * q11EdgeS001G034082F01LogH2)) = q11EdgeS001G034082F01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G034082F01LogY ^ 2) 1 4 q11EdgeS001G034082F01LogH2 q11EdgeS001G034082F01LogH1 q11EdgeS001G034082F01LogH2_exact hBridge32
theorem q11EdgeS001G034082F01LogH0_exact : hsum (q11EdgeS001G034082F01LogY ^ 2) 0 6 = q11EdgeS001G034082F01LogH0 := by
  have hBridge1 : q11EdgeS001G034082F01LogY = N3.frac (-27077802887) (1072433824889) := rfl
  have hInt2 : (1072433824889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1072433824889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1150114308766050315862321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-27077802887 : Int) * (-27077802887 : Int) * (1150114308766050315862321 : Int) = (733207409187225534769 : Int) * 1072433824889 * 1072433824889 := rfl
  have hBridge6 : (q11EdgeS001G034082F01LogY * q11EdgeS001G034082F01LogY) = N3.frac (733207409187225534769) (1150114308766050315862321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G034082F01LogY ^ 2) = (q11EdgeS001G034082F01LogY * q11EdgeS001G034082F01LogY) := pow_two q11EdgeS001G034082F01LogY
  have hBridge8 : (q11EdgeS001G034082F01LogY ^ 2) = N3.frac (733207409187225534769) (1150114308766050315862321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G034082F01LogH0 = N3.frac (996328483450232320783486180682641962048549169721452675459126509500120338676478696808615619793751834496009675098434957911284) (996116724888146507084349525108158607468328998863596080249041954006536128272289952930852254767877715795836053229179803722495) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G034082F01LogH1 = N3.frac (288811268724837523978613402614731114093961811211334959473451646643696800106413164136953947654552581) (866102366778545037842048396292735084959956379986990059927151151614672248785567329813093887764962095) := rfl
  have hInt19 : (1150114308766050315862321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (866102366778545037842048396292735084959956379986990059927151151614672248785567329813093887764962095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (996116724888146507084349525108158607468328998863596080249041954006536128272289952930852254767877715795836053229179803722495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (733207409187225534769 : Int) * (288811268724837523978613402614731114093961811211334959473451646643696800106413164136953947654552581 : Int) * (996116724888146507084349525108158607468328998863596080249041954006536128272289952930852254767877715795836053229179803722495 : Int) = (211758562085813699136655574483354580220170857856595210084555493584210404188743877763365025874118700173621869255154188789 : Int) * 1150114308766050315862321 * 866102366778545037842048396292735084959956379986990059927151151614672248785567329813093887764962095 := rfl
  have hBridge23 : ((q11EdgeS001G034082F01LogY ^ 2) * q11EdgeS001G034082F01LogH1) = N3.frac (211758562085813699136655574483354580220170857856595210084555493584210404188743877763365025874118700173621869255154188789) (996116724888146507084349525108158607468328998863596080249041954006536128272289952930852254767877715795836053229179803722495) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (996116724888146507084349525108158607468328998863596080249041954006536128272289952930852254767877715795836053229179803722495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (996116724888146507084349525108158607468328998863596080249041954006536128272289952930852254767877715795836053229179803722495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 996116724888146507084349525108158607468328998863596080249041954006536128272289952930852254767877715795836053229179803722495 + (211758562085813699136655574483354580220170857856595210084555493584210404188743877763365025874118700173621869255154188789 : Int) * 1) * (996116724888146507084349525108158607468328998863596080249041954006536128272289952930852254767877715795836053229179803722495 : Int) = (996328483450232320783486180682641962048549169721452675459126509500120338676478696808615619793751834496009675098434957911284 : Int) * 1 * 996116724888146507084349525108158607468328998863596080249041954006536128272289952930852254767877715795836053229179803722495 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G034082F01LogY ^ 2) * q11EdgeS001G034082F01LogH1)) = N3.frac (996328483450232320783486180682641962048549169721452675459126509500120338676478696808615619793751834496009675098434957911284) (996116724888146507084349525108158607468328998863596080249041954006536128272289952930852254767877715795836053229179803722495) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (996116724888146507084349525108158607468328998863596080249041954006536128272289952930852254767877715795836053229179803722495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (996116724888146507084349525108158607468328998863596080249041954006536128272289952930852254767877715795836053229179803722495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (996328483450232320783486180682641962048549169721452675459126509500120338676478696808615619793751834496009675098434957911284 : Int) * 996116724888146507084349525108158607468328998863596080249041954006536128272289952930852254767877715795836053229179803722495 = (996328483450232320783486180682641962048549169721452675459126509500120338676478696808615619793751834496009675098434957911284 : Int) * 996116724888146507084349525108158607468328998863596080249041954006536128272289952930852254767877715795836053229179803722495 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G034082F01LogY ^ 2) * q11EdgeS001G034082F01LogH1)) = q11EdgeS001G034082F01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G034082F01LogY ^ 2) 0 5 q11EdgeS001G034082F01LogH1 q11EdgeS001G034082F01LogH0 q11EdgeS001G034082F01LogH1_exact hBridge32
theorem q11EdgeS001G034082F01LogP0_exact : (q11EdgeS001G034082F01LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G034082F01LogP0 := by
  have hBridge1 : q11EdgeS001G034082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G034082F01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G034082F01LogP1_exact : (q11EdgeS001G034082F01LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G034082F01LogP1 := by
  have hBridge1 : q11EdgeS001G034082F01LogP1 = N3.frac (733207409187225534769) (1150114308766050315862321) := rfl
  have hBridge2 : q11EdgeS001G034082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G034082F01LogY = N3.frac (-27077802887) (1072433824889) := rfl
  have hInt4 : (1072433824889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1072433824889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1150114308766050315862321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-27077802887 : Int) * (-27077802887 : Int) * (1150114308766050315862321 : Int) = (733207409187225534769 : Int) * 1072433824889 * 1072433824889 := rfl
  have hBridge8 : (q11EdgeS001G034082F01LogY * q11EdgeS001G034082F01LogY) = N3.frac (733207409187225534769) (1150114308766050315862321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G034082F01LogY ^ 2) = (q11EdgeS001G034082F01LogY * q11EdgeS001G034082F01LogY) := pow_two q11EdgeS001G034082F01LogY
  have hBridge10 : (q11EdgeS001G034082F01LogY ^ 2) = N3.frac (733207409187225534769) (1150114308766050315862321) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1150114308766050315862321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1150114308766050315862321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (733207409187225534769 : Int) * (1150114308766050315862321 : Int) = (733207409187225534769 : Int) * 1 * 1150114308766050315862321 := rfl
  have hBridge15 : (q11EdgeS001G034082F01LogP0 * (q11EdgeS001G034082F01LogY ^ 2)) = N3.frac (733207409187225534769) (1150114308766050315862321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1150114308766050315862321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1150114308766050315862321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (733207409187225534769 : Int) * 1150114308766050315862321 = (733207409187225534769 : Int) * 1150114308766050315862321 := rfl
  have hBridge19 : (q11EdgeS001G034082F01LogP0 * (q11EdgeS001G034082F01LogY ^ 2)) = q11EdgeS001G034082F01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G034082F01LogY ^ 2) 0 q11EdgeS001G034082F01LogP0 q11EdgeS001G034082F01LogP1 q11EdgeS001G034082F01LogP0_exact hBridge19
theorem q11EdgeS001G034082F01LogP2_exact : (q11EdgeS001G034082F01LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G034082F01LogP2 := by
  have hBridge1 : q11EdgeS001G034082F01LogP2 = N3.frac (537593104887043579528289207911538027883361) (1322762923228409722429182566810497773105827507041) := rfl
  have hBridge2 : q11EdgeS001G034082F01LogP1 = N3.frac (733207409187225534769) (1150114308766050315862321) := rfl
  have hBridge3 : q11EdgeS001G034082F01LogY = N3.frac (-27077802887) (1072433824889) := rfl
  have hInt4 : (1072433824889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1072433824889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1150114308766050315862321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-27077802887 : Int) * (-27077802887 : Int) * (1150114308766050315862321 : Int) = (733207409187225534769 : Int) * 1072433824889 * 1072433824889 := rfl
  have hBridge8 : (q11EdgeS001G034082F01LogY * q11EdgeS001G034082F01LogY) = N3.frac (733207409187225534769) (1150114308766050315862321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G034082F01LogY ^ 2) = (q11EdgeS001G034082F01LogY * q11EdgeS001G034082F01LogY) := pow_two q11EdgeS001G034082F01LogY
  have hBridge10 : (q11EdgeS001G034082F01LogY ^ 2) = N3.frac (733207409187225534769) (1150114308766050315862321) := hBridge9.trans hBridge8
  have hInt11 : (1150114308766050315862321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1150114308766050315862321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1322762923228409722429182566810497773105827507041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (733207409187225534769 : Int) * (733207409187225534769 : Int) * (1322762923228409722429182566810497773105827507041 : Int) = (537593104887043579528289207911538027883361 : Int) * 1150114308766050315862321 * 1150114308766050315862321 := rfl
  have hBridge15 : (q11EdgeS001G034082F01LogP1 * (q11EdgeS001G034082F01LogY ^ 2)) = N3.frac (537593104887043579528289207911538027883361) (1322762923228409722429182566810497773105827507041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1322762923228409722429182566810497773105827507041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1322762923228409722429182566810497773105827507041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (537593104887043579528289207911538027883361 : Int) * 1322762923228409722429182566810497773105827507041 = (537593104887043579528289207911538027883361 : Int) * 1322762923228409722429182566810497773105827507041 := rfl
  have hBridge19 : (q11EdgeS001G034082F01LogP1 * (q11EdgeS001G034082F01LogY ^ 2)) = q11EdgeS001G034082F01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G034082F01LogY ^ 2) 1 q11EdgeS001G034082F01LogP1 q11EdgeS001G034082F01LogP2 q11EdgeS001G034082F01LogP1_exact hBridge19
theorem q11EdgeS001G034082F01LogP3_exact : (q11EdgeS001G034082F01LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G034082F01LogP3 := by
  have hBridge1 : q11EdgeS001G034082F01LogP3 = N3.frac (394167247631145617166626213852073026344258005937390896382078609) (1521328565110202529002201718370102784203695318616937782934813049614102161) := rfl
  have hBridge2 : q11EdgeS001G034082F01LogP2 = N3.frac (537593104887043579528289207911538027883361) (1322762923228409722429182566810497773105827507041) := rfl
  have hBridge3 : q11EdgeS001G034082F01LogY = N3.frac (-27077802887) (1072433824889) := rfl
  have hInt4 : (1072433824889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1072433824889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1150114308766050315862321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-27077802887 : Int) * (-27077802887 : Int) * (1150114308766050315862321 : Int) = (733207409187225534769 : Int) * 1072433824889 * 1072433824889 := rfl
  have hBridge8 : (q11EdgeS001G034082F01LogY * q11EdgeS001G034082F01LogY) = N3.frac (733207409187225534769) (1150114308766050315862321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G034082F01LogY ^ 2) = (q11EdgeS001G034082F01LogY * q11EdgeS001G034082F01LogY) := pow_two q11EdgeS001G034082F01LogY
  have hBridge10 : (q11EdgeS001G034082F01LogY ^ 2) = N3.frac (733207409187225534769) (1150114308766050315862321) := hBridge9.trans hBridge8
  have hInt11 : (1322762923228409722429182566810497773105827507041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1150114308766050315862321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1521328565110202529002201718370102784203695318616937782934813049614102161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (537593104887043579528289207911538027883361 : Int) * (733207409187225534769 : Int) * (1521328565110202529002201718370102784203695318616937782934813049614102161 : Int) = (394167247631145617166626213852073026344258005937390896382078609 : Int) * 1322762923228409722429182566810497773105827507041 * 1150114308766050315862321 := rfl
  have hBridge15 : (q11EdgeS001G034082F01LogP2 * (q11EdgeS001G034082F01LogY ^ 2)) = N3.frac (394167247631145617166626213852073026344258005937390896382078609) (1521328565110202529002201718370102784203695318616937782934813049614102161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1521328565110202529002201718370102784203695318616937782934813049614102161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1521328565110202529002201718370102784203695318616937782934813049614102161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (394167247631145617166626213852073026344258005937390896382078609 : Int) * 1521328565110202529002201718370102784203695318616937782934813049614102161 = (394167247631145617166626213852073026344258005937390896382078609 : Int) * 1521328565110202529002201718370102784203695318616937782934813049614102161 := rfl
  have hBridge19 : (q11EdgeS001G034082F01LogP2 * (q11EdgeS001G034082F01LogY ^ 2)) = q11EdgeS001G034082F01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G034082F01LogY ^ 2) 2 q11EdgeS001G034082F01LogP2 q11EdgeS001G034082F01LogP3 q11EdgeS001G034082F01LogP2_exact hBridge19
theorem q11EdgeS001G034082F01LogP4_exact : (q11EdgeS001G034082F01LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G034082F01LogP4 := by
  have hBridge1 : q11EdgeS001G034082F01LogP4 = N3.frac (289006346422091839390614014164090512392650282377404925610628918646941015917820656321) (1749701751067767753216259386449969868605972484822202141266972023463984340980944100632512904575681) := rfl
  have hBridge2 : q11EdgeS001G034082F01LogP3 = N3.frac (394167247631145617166626213852073026344258005937390896382078609) (1521328565110202529002201718370102784203695318616937782934813049614102161) := rfl
  have hBridge3 : q11EdgeS001G034082F01LogY = N3.frac (-27077802887) (1072433824889) := rfl
  have hInt4 : (1072433824889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1072433824889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1150114308766050315862321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-27077802887 : Int) * (-27077802887 : Int) * (1150114308766050315862321 : Int) = (733207409187225534769 : Int) * 1072433824889 * 1072433824889 := rfl
  have hBridge8 : (q11EdgeS001G034082F01LogY * q11EdgeS001G034082F01LogY) = N3.frac (733207409187225534769) (1150114308766050315862321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G034082F01LogY ^ 2) = (q11EdgeS001G034082F01LogY * q11EdgeS001G034082F01LogY) := pow_two q11EdgeS001G034082F01LogY
  have hBridge10 : (q11EdgeS001G034082F01LogY ^ 2) = N3.frac (733207409187225534769) (1150114308766050315862321) := hBridge9.trans hBridge8
  have hInt11 : (1521328565110202529002201718370102784203695318616937782934813049614102161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1150114308766050315862321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1749701751067767753216259386449969868605972484822202141266972023463984340980944100632512904575681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (394167247631145617166626213852073026344258005937390896382078609 : Int) * (733207409187225534769 : Int) * (1749701751067767753216259386449969868605972484822202141266972023463984340980944100632512904575681 : Int) = (289006346422091839390614014164090512392650282377404925610628918646941015917820656321 : Int) * 1521328565110202529002201718370102784203695318616937782934813049614102161 * 1150114308766050315862321 := rfl
  have hBridge15 : (q11EdgeS001G034082F01LogP3 * (q11EdgeS001G034082F01LogY ^ 2)) = N3.frac (289006346422091839390614014164090512392650282377404925610628918646941015917820656321) (1749701751067767753216259386449969868605972484822202141266972023463984340980944100632512904575681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1749701751067767753216259386449969868605972484822202141266972023463984340980944100632512904575681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1749701751067767753216259386449969868605972484822202141266972023463984340980944100632512904575681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (289006346422091839390614014164090512392650282377404925610628918646941015917820656321 : Int) * 1749701751067767753216259386449969868605972484822202141266972023463984340980944100632512904575681 = (289006346422091839390614014164090512392650282377404925610628918646941015917820656321 : Int) * 1749701751067767753216259386449969868605972484822202141266972023463984340980944100632512904575681 := rfl
  have hBridge19 : (q11EdgeS001G034082F01LogP3 * (q11EdgeS001G034082F01LogY ^ 2)) = q11EdgeS001G034082F01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G034082F01LogY ^ 2) 3 q11EdgeS001G034082F01LogP3 q11EdgeS001G034082F01LogP4 q11EdgeS001G034082F01LogP3_exact hBridge19
theorem q11EdgeS001G034082F01LogP5_exact : (q11EdgeS001G034082F01LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G034082F01LogP5 := by
  have hBridge1 : q11EdgeS001G034082F01LogP5 = N3.frac (211901594498807745680147254669880673314035090884288596474115466181500071221022767959013996025733785124849) (2012357019976053549665352575976077994885513129017365818684933240417244703580383743294651019733086294537042531776120815601) := rfl
  have hBridge2 : q11EdgeS001G034082F01LogP4 = N3.frac (289006346422091839390614014164090512392650282377404925610628918646941015917820656321) (1749701751067767753216259386449969868605972484822202141266972023463984340980944100632512904575681) := rfl
  have hBridge3 : q11EdgeS001G034082F01LogY = N3.frac (-27077802887) (1072433824889) := rfl
  have hInt4 : (1072433824889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1072433824889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1150114308766050315862321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-27077802887 : Int) * (-27077802887 : Int) * (1150114308766050315862321 : Int) = (733207409187225534769 : Int) * 1072433824889 * 1072433824889 := rfl
  have hBridge8 : (q11EdgeS001G034082F01LogY * q11EdgeS001G034082F01LogY) = N3.frac (733207409187225534769) (1150114308766050315862321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G034082F01LogY ^ 2) = (q11EdgeS001G034082F01LogY * q11EdgeS001G034082F01LogY) := pow_two q11EdgeS001G034082F01LogY
  have hBridge10 : (q11EdgeS001G034082F01LogY ^ 2) = N3.frac (733207409187225534769) (1150114308766050315862321) := hBridge9.trans hBridge8
  have hInt11 : (1749701751067767753216259386449969868605972484822202141266972023463984340980944100632512904575681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1150114308766050315862321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2012357019976053549665352575976077994885513129017365818684933240417244703580383743294651019733086294537042531776120815601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (289006346422091839390614014164090512392650282377404925610628918646941015917820656321 : Int) * (733207409187225534769 : Int) * (2012357019976053549665352575976077994885513129017365818684933240417244703580383743294651019733086294537042531776120815601 : Int) = (211901594498807745680147254669880673314035090884288596474115466181500071221022767959013996025733785124849 : Int) * 1749701751067767753216259386449969868605972484822202141266972023463984340980944100632512904575681 * 1150114308766050315862321 := rfl
  have hBridge15 : (q11EdgeS001G034082F01LogP4 * (q11EdgeS001G034082F01LogY ^ 2)) = N3.frac (211901594498807745680147254669880673314035090884288596474115466181500071221022767959013996025733785124849) (2012357019976053549665352575976077994885513129017365818684933240417244703580383743294651019733086294537042531776120815601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2012357019976053549665352575976077994885513129017365818684933240417244703580383743294651019733086294537042531776120815601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2012357019976053549665352575976077994885513129017365818684933240417244703580383743294651019733086294537042531776120815601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (211901594498807745680147254669880673314035090884288596474115466181500071221022767959013996025733785124849 : Int) * 2012357019976053549665352575976077994885513129017365818684933240417244703580383743294651019733086294537042531776120815601 = (211901594498807745680147254669880673314035090884288596474115466181500071221022767959013996025733785124849 : Int) * 2012357019976053549665352575976077994885513129017365818684933240417244703580383743294651019733086294537042531776120815601 := rfl
  have hBridge19 : (q11EdgeS001G034082F01LogP4 * (q11EdgeS001G034082F01LogY ^ 2)) = q11EdgeS001G034082F01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G034082F01LogY ^ 2) 4 q11EdgeS001G034082F01LogP4 q11EdgeS001G034082F01LogP5 q11EdgeS001G034082F01LogP4_exact hBridge19
theorem q11EdgeS001G034082F01LogP6_exact : (q11EdgeS001G034082F01LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G034082F01LogP6 := by
  have hBridge1 : q11EdgeS001G034082F01LogP6 = N3.frac (155367819105112870147714780052851278201994753940986767993075186100759506975366655274204444747015559995026925411871391455374881) (2314440603020267735624725441495526326055291950719605682587734756629886928234829524713450662069699529728943585639800119986311632420919242144869921) := rfl
  have hBridge2 : q11EdgeS001G034082F01LogP5 = N3.frac (211901594498807745680147254669880673314035090884288596474115466181500071221022767959013996025733785124849) (2012357019976053549665352575976077994885513129017365818684933240417244703580383743294651019733086294537042531776120815601) := rfl
  have hBridge3 : q11EdgeS001G034082F01LogY = N3.frac (-27077802887) (1072433824889) := rfl
  have hInt4 : (1072433824889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1072433824889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1150114308766050315862321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-27077802887 : Int) * (-27077802887 : Int) * (1150114308766050315862321 : Int) = (733207409187225534769 : Int) * 1072433824889 * 1072433824889 := rfl
  have hBridge8 : (q11EdgeS001G034082F01LogY * q11EdgeS001G034082F01LogY) = N3.frac (733207409187225534769) (1150114308766050315862321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G034082F01LogY ^ 2) = (q11EdgeS001G034082F01LogY * q11EdgeS001G034082F01LogY) := pow_two q11EdgeS001G034082F01LogY
  have hBridge10 : (q11EdgeS001G034082F01LogY ^ 2) = N3.frac (733207409187225534769) (1150114308766050315862321) := hBridge9.trans hBridge8
  have hInt11 : (2012357019976053549665352575976077994885513129017365818684933240417244703580383743294651019733086294537042531776120815601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1150114308766050315862321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2314440603020267735624725441495526326055291950719605682587734756629886928234829524713450662069699529728943585639800119986311632420919242144869921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (211901594498807745680147254669880673314035090884288596474115466181500071221022767959013996025733785124849 : Int) * (733207409187225534769 : Int) * (2314440603020267735624725441495526326055291950719605682587734756629886928234829524713450662069699529728943585639800119986311632420919242144869921 : Int) = (155367819105112870147714780052851278201994753940986767993075186100759506975366655274204444747015559995026925411871391455374881 : Int) * 2012357019976053549665352575976077994885513129017365818684933240417244703580383743294651019733086294537042531776120815601 * 1150114308766050315862321 := rfl
  have hBridge15 : (q11EdgeS001G034082F01LogP5 * (q11EdgeS001G034082F01LogY ^ 2)) = N3.frac (155367819105112870147714780052851278201994753940986767993075186100759506975366655274204444747015559995026925411871391455374881) (2314440603020267735624725441495526326055291950719605682587734756629886928234829524713450662069699529728943585639800119986311632420919242144869921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2314440603020267735624725441495526326055291950719605682587734756629886928234829524713450662069699529728943585639800119986311632420919242144869921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2314440603020267735624725441495526326055291950719605682587734756629886928234829524713450662069699529728943585639800119986311632420919242144869921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (155367819105112870147714780052851278201994753940986767993075186100759506975366655274204444747015559995026925411871391455374881 : Int) * 2314440603020267735624725441495526326055291950719605682587734756629886928234829524713450662069699529728943585639800119986311632420919242144869921 = (155367819105112870147714780052851278201994753940986767993075186100759506975366655274204444747015559995026925411871391455374881 : Int) * 2314440603020267735624725441495526326055291950719605682587734756629886928234829524713450662069699529728943585639800119986311632420919242144869921 := rfl
  have hBridge19 : (q11EdgeS001G034082F01LogP5 * (q11EdgeS001G034082F01LogY ^ 2)) = q11EdgeS001G034082F01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G034082F01LogY ^ 2) 5 q11EdgeS001G034082F01LogP5 q11EdgeS001G034082F01LogP6 q11EdgeS001G034082F01LogP5_exact hBridge19
def q11EdgeS001G034082F01LogPositive : QI := ⟨((1496479379577 : Rat) / 549755813888), ((2992958759157 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G034082F01LogPositive_exact : logPos q11EdgeS001G034082F01LogArgument q11EdgeS001G034082F01LogK = q11EdgeS001G034082F01LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G034082F01LogArgument q11EdgeS001G034082F01LogK q11EdgeS001G034082F01LogDown q11EdgeS001G034082F01LogUp q11EdgeS001G034082F01LogY q11EdgeS001G034082F01LogH0 q11EdgeS001G034082F01LogP6 q11EdgeS001G034082F01LogPositive
    q11EdgeS001G034082F01LogDown_exact q11EdgeS001G034082F01LogUp_exact q11EdgeS001G034082F01LogY_exact q11EdgeS001G034082F01LogH0_exact q11EdgeS001G034082F01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G034082F01LogDown = N3.frac (522678011001) (549755813888) := rfl
  have hBridge5 : q11EdgeS001G034082F01LogUp = N3.frac (1045356022003) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G034082F01LogY = N3.frac (-27077802887) (1072433824889) := rfl
  have hBridge7 : q11EdgeS001G034082F01LogH0 = N3.frac (996328483450232320783486180682641962048549169721452675459126509500120338676478696808615619793751834496009675098434957911284) (996116724888146507084349525108158607468328998863596080249041954006536128272289952930852254767877715795836053229179803722495) := rfl
  have hBridge8 : q11EdgeS001G034082F01LogP6 = N3.frac (155367819105112870147714780052851278201994753940986767993075186100759506975366655274204444747015559995026925411871391455374881) (2314440603020267735624725441495526326055291950719605682587734756629886928234829524713450662069699529728943585639800119986311632420919242144869921) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (522678011001 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 522678011000 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G034082F01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1072433824889 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1072433824888 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-27077802887 : Int) * 1 < (0 : Int) * 1072433824889 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27077802886 rfl
  have hBridge16 : q11EdgeS001G034082F01LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G034082F01LogY) = N3.frac (27077802887) (1072433824889) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-27077802887) (1072433824889))
  have hInt18 : (1072433824889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (996116724888146507084349525108158607468328998863596080249041954006536128272289952930852254767877715795836053229179803722495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1068269269307698699290274296562313276826928029180722478722627850413059958149017045492479659315264985603956951184135096610425593180178055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-27077802887 : Int) * (996328483450232320783486180682641962048549169721452675459126509500120338676478696808615619793751834496009675098434957911284 : Int) * (1068269269307698699290274296562313276826928029180722478722627850413059958149017045492479659315264985603956951184135096610425593180178055 : Int) = (-26978386285569032456531792205213046150745549142045004241381009849440591433461372615438329716124547768677596970360334112511889385076908 : Int) * 1072433824889 * 996116724888146507084349525108158607468328998863596080249041954006536128272289952930852254767877715795836053229179803722495 := rfl
  have hBridge22 : (q11EdgeS001G034082F01LogY * q11EdgeS001G034082F01LogH0) = N3.frac (-26978386285569032456531792205213046150745549142045004241381009849440591433461372615438329716124547768677596970360334112511889385076908) (1068269269307698699290274296562313276826928029180722478722627850413059958149017045492479659315264985603956951184135096610425593180178055) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1068269269307698699290274296562313276826928029180722478722627850413059958149017045492479659315264985603956951184135096610425593180178055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1068269269307698699290274296562313276826928029180722478722627850413059958149017045492479659315264985603956951184135096610425593180178055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-26978386285569032456531792205213046150745549142045004241381009849440591433461372615438329716124547768677596970360334112511889385076908 : Int) * (1068269269307698699290274296562313276826928029180722478722627850413059958149017045492479659315264985603956951184135096610425593180178055 : Int) = (-53956772571138064913063584410426092301491098284090008482762019698881182866922745230876659432249095537355193940720668225023778770153816 : Int) * 1 * 1068269269307698699290274296562313276826928029180722478722627850413059958149017045492479659315264985603956951184135096610425593180178055 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G034082F01LogY * q11EdgeS001G034082F01LogH0)) = N3.frac (-53956772571138064913063584410426092301491098284090008482762019698881182866922745230876659432249095537355193940720668225023778770153816) (1068269269307698699290274296562313276826928029180722478722627850413059958149017045492479659315264985603956951184135096610425593180178055) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1072433824889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2314440603020267735624725441495526326055291950719605682587734756629886928234829524713450662069699529728943585639800119986311632420919242144869921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2482084388375429373304863351143516494233670486009800818139424052370795189778461276377311845228997259778175534956993176906361318280679841670802017627397263769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (27077802887 : Int) * (155367819105112870147714780052851278201994753940986767993075186100759506975366655274204444747015559995026925411871391455374881 : Int) * (2482084388375429373304863351143516494233670486009800818139424052370795189778461276377311845228997259778175534956993176906361318280679841670802017627397263769 : Int) = (4207019180711319031746647387767666353479613717422106133991690470207208050870279856067386890598969915067261786560304827623057084409081447 : Int) * 1072433824889 * 2314440603020267735624725441495526326055291950719605682587734756629886928234829524713450662069699529728943585639800119986311632420919242144869921 := rfl
  have hBridge32 : ((-q11EdgeS001G034082F01LogY) * q11EdgeS001G034082F01LogP6) = N3.frac (4207019180711319031746647387767666353479613717422106133991690470207208050870279856067386890598969915067261786560304827623057084409081447) (2482084388375429373304863351143516494233670486009800818139424052370795189778461276377311845228997259778175534956993176906361318280679841670802017627397263769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1072433824889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1072433824889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (1150114308766050315862321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-27077802887 : Int) * (-27077802887 : Int) * (1150114308766050315862321 : Int) = (733207409187225534769 : Int) * 1072433824889 * 1072433824889 := rfl
  have hBridge37 : (q11EdgeS001G034082F01LogY * q11EdgeS001G034082F01LogY) = N3.frac (733207409187225534769) (1150114308766050315862321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G034082F01LogY ^ 2) = (q11EdgeS001G034082F01LogY * q11EdgeS001G034082F01LogY) := pow_two q11EdgeS001G034082F01LogY
  have hBridge39 : (q11EdgeS001G034082F01LogY ^ 2) = N3.frac (733207409187225534769) (1150114308766050315862321) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1150114308766050315862321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1150114308766050315862321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 1150114308766050315862321 - (733207409187225534769 : Int) * 1) * (1150114308766050315862321 : Int) = (1149381101356863090327552 : Int) * 1 * 1150114308766050315862321 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G034082F01LogY ^ 2)) = N3.frac (1149381101356863090327552) (1150114308766050315862321) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (2482084388375429373304863351143516494233670486009800818139424052370795189778461276377311845228997259778175534956993176906361318280679841670802017627397263769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1150114308766050315862321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (2480502038995099215179039684631869830292896453599112526710949079443730093828985221201496720752783574809637646076952972658442935749741347059066558292613398528 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (1149381101356863090327552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (4207019180711319031746647387767666353479613717422106133991690470207208050870279856067386890598969915067261786560304827623057084409081447 : Int) * 1150114308766050315862321 * (2480502038995099215179039684631869830292896453599112526710949079443730093828985221201496720752783574809637646076952972658442935749741347059066558292613398528 : Int) = (4207019180711319031746647387767666353479613717422106133991690470207208050870279856067386890598969915067261786560304827623057084409081447 : Int) * 2482084388375429373304863351143516494233670486009800818139424052370795189778461276377311845228997259778175534956993176906361318280679841670802017627397263769 * (1149381101356863090327552 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G034082F01LogY) * q11EdgeS001G034082F01LogP6) / ((1 : Rat) - (q11EdgeS001G034082F01LogY ^ 2))) = N3.frac (4207019180711319031746647387767666353479613717422106133991690470207208050870279856067386890598969915067261786560304827623057084409081447) (2480502038995099215179039684631869830292896453599112526710949079443730093828985221201496720752783574809637646076952972658442935749741347059066558292613398528) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (2480502038995099215179039684631869830292896453599112526710949079443730093828985221201496720752783574809637646076952972658442935749741347059066558292613398528 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1240251019497549607589519842315934915146448226799556263355474539721865046914492610600748360376391787404818823038476486329221467874870673529533279146306699264 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (4207019180711319031746647387767666353479613717422106133991690470207208050870279856067386890598969915067261786560304827623057084409081447 : Int) * (1240251019497549607589519842315934915146448226799556263355474539721865046914492610600748360376391787404818823038476486329221467874870673529533279146306699264 : Int) = (4207019180711319031746647387767666353479613717422106133991690470207208050870279856067386890598969915067261786560304827623057084409081447 : Int) * 1 * 2480502038995099215179039684631869830292896453599112526710949079443730093828985221201496720752783574809637646076952972658442935749741347059066558292613398528 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G034082F01LogY) * q11EdgeS001G034082F01LogP6) / ((1 : Rat) - (q11EdgeS001G034082F01LogY ^ 2)))) = N3.frac (4207019180711319031746647387767666353479613717422106133991690470207208050870279856067386890598969915067261786560304827623057084409081447) (1240251019497549607589519842315934915146448226799556263355474539721865046914492610600748360376391787404818823038476486329221467874870673529533279146306699264) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge61 : (q11EdgeS001G034082F01LogK : Rat) = (4 : Rat) := by simp only [q11EdgeS001G034082F01LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS001G034082F01LogK : Rat) = N3.frac (4) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (4 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G034082F01LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((1045356022003 : Int) * 549755813888 - (522678011001 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS001G034082F01LogUp - q11EdgeS001G034082F01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1045356022002 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (522678011001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (1045356022002 : Int) = (1 : Int) * 1099511627776 * (522678011001 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G034082F01LogUp - q11EdgeS001G034082F01LogDown) / q11EdgeS001G034082F01LogDown) = N3.frac (1) (1045356022002) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (1068269269307698699290274296562313276826928029180722478722627850413059958149017045492479659315264985603956951184135096610425593180178055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1240251019497549607589519842315934915146448226799556263355474539721865046914492610600748360376391787404818823038476486329221467874870673529533279146306699264 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (204641418217095685252270773982129260999163957421926783453653299054107732740891280749123479462104644921795105801348620244321542199353661132372991059140605378560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-53956772571138064913063584410426092301491098284090008482762019698881182866922745230876659432249095537355193940720668225023778770153816 : Int) * 1240251019497549607589519842315934915146448226799556263355474539721865046914492610600748360376391787404818823038476486329221467874870673529533279146306699264 - (4207019180711319031746647387767666353479613717422106133991690470207208050870279856067386890598969915067261786560304827623057084409081447 : Int) * 1068269269307698699290274296562313276826928029180722478722627850413059958149017045492479659315264985603956951184135096610425593180178055) * (204641418217095685252270773982129260999163957421926783453653299054107732740891280749123479462104644921795105801348620244321542199353661132372991059140605378560 : Int) = (-10336149113912741746798110725380675204604821686249297791608872965527757341224508083010948141433627422036730315810811878756126456338709681102453641722975561827 : Int) * 1068269269307698699290274296562313276826928029180722478722627850413059958149017045492479659315264985603956951184135096610425593180178055 * 1240251019497549607589519842315934915146448226799556263355474539721865046914492610600748360376391787404818823038476486329221467874870673529533279146306699264 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G034082F01LogY * q11EdgeS001G034082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS001G034082F01LogY) * q11EdgeS001G034082F01LogP6) / ((1 : Rat) - (q11EdgeS001G034082F01LogY ^ 2))))) = N3.frac (-10336149113912741746798110725380675204604821686249297791608872965527757341224508083010948141433627422036730315810811878756126456338709681102453641722975561827) (204641418217095685252270773982129260999163957421926783453653299054107732740891280749123479462104644921795105801348620244321542199353661132372991059140605378560) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (4 : Int) * (693147180559945309417 : Int) * (250000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G034082F01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (204641418217095685252270773982129260999163957421926783453653299054107732740891280749123479462104644921795105801348620244321542199353661132372991059140605378560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (19516126462659424329020573995793272113720317594711950631490068345461629175271156382477138467989410869769583301672803902084497661528936494099902254022656000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-10336149113912741746798110725380675204604821686249297791608872965527757341224508083010948141433627422036730315810811878756126456338709681102453641722975561827 : Int) * 250000000000000000000 + (693147180559945309417 : Int) * 204641418217095685252270773982129260999163957421926783453653299054107732740891280749123479462104644921795105801348620244321542199353661132372991059140605378560) * (19516126462659424329020573995793272113720317594711950631490068345461629175271156382477138467989410869769583301672803902084497661528936494099902254022656000000000000000000000 : Int) = (53124460138126494914697605842004204214169584770871241907655041914728147677662476635567169156270106085160158413628086713625244626327883415359512531492668542957003511660184333 : Int) * 204641418217095685252270773982129260999163957421926783453653299054107732740891280749123479462104644921795105801348620244321542199353661132372991059140605378560 * 250000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G034082F01LogY * q11EdgeS001G034082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS001G034082F01LogY) * q11EdgeS001G034082F01LogP6) / ((1 : Rat) - (q11EdgeS001G034082F01LogY ^ 2))))) + ((q11EdgeS001G034082F01LogK : Rat) * L2.lo)) = N3.frac (53124460138126494914697605842004204214169584770871241907655041914728147677662476635567169156270106085160158413628086713625244626327883415359512531492668542957003511660184333) (19516126462659424329020573995793272113720317594711950631490068345461629175271156382477138467989410869769583301672803902084497661528936494099902254022656000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (1068269269307698699290274296562313276826928029180722478722627850413059958149017045492479659315264985603956951184135096610425593180178055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1240251019497549607589519842315934915146448226799556263355474539721865046914492610600748360376391787404818823038476486329221467874870673529533279146306699264 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (204641418217095685252270773982129260999163957421926783453653299054107732740891280749123479462104644921795105801348620244321542199353661132372991059140605378560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-53956772571138064913063584410426092301491098284090008482762019698881182866922745230876659432249095537355193940720668225023778770153816 : Int) * 1240251019497549607589519842315934915146448226799556263355474539721865046914492610600748360376391787404818823038476486329221467874870673529533279146306699264 + (4207019180711319031746647387767666353479613717422106133991690470207208050870279856067386890598969915067261786560304827623057084409081447 : Int) * 1068269269307698699290274296562313276826928029180722478722627850413059958149017045492479659315264985603956951184135096610425593180178055) * (204641418217095685252270773982129260999163957421926783453653299054107732740891280749123479462104644921795105801348620244321542199353661132372991059140605378560 : Int) = (-10336149113912741745409794395745939924128428048285967894960600438778462317007250227842569484646435069534492641913151806783930066773809087986844803867978684317 : Int) * 1068269269307698699290274296562313276826928029180722478722627850413059958149017045492479659315264985603956951184135096610425593180178055 * 1240251019497549607589519842315934915146448226799556263355474539721865046914492610600748360376391787404818823038476486329221467874870673529533279146306699264 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G034082F01LogY * q11EdgeS001G034082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS001G034082F01LogY) * q11EdgeS001G034082F01LogP6) / ((1 : Rat) - (q11EdgeS001G034082F01LogY ^ 2))))) = N3.frac (-10336149113912741745409794395745939924128428048285967894960600438778462317007250227842569484646435069534492641913151806783930066773809087986844803867978684317) (204641418217095685252270773982129260999163957421926783453653299054107732740891280749123479462104644921795105801348620244321542199353661132372991059140605378560) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (204641418217095685252270773982129260999163957421926783453653299054107732740891280749123479462104644921795105801348620244321542199353661132372991059140605378560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1045356022002 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (204641418217095685252270773982129260999163957421926783453653299054107732740891280749123479462104644921795105801348620244321542199353661132372991059140605378560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-10336149113912741745409794395745939924128428048285967894960600438778462317007250227842569484646435069534492641913151806783930066773809087986844803867978684317 : Int) * 1045356022002 + (1 : Int) * 204641418217095685252270773982129260999163957421926783453653299054107732740891280749123479462104644921795105801348620244321542199353661132372991059140605378560) * (204641418217095685252270773982129260999163957421926783453653299054107732740891280749123479462104644921795105801348620244321542199353661132372991059140605378560 : Int) = (-10336149113716979331543196743501738686171967642949295872028251138735123971505260996416984123369133977237776487598787821140080308310339077305233480916218075037 : Int) * 204641418217095685252270773982129260999163957421926783453653299054107732740891280749123479462104644921795105801348620244321542199353661132372991059140605378560 * 1045356022002 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G034082F01LogY * q11EdgeS001G034082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS001G034082F01LogY) * q11EdgeS001G034082F01LogP6) / ((1 : Rat) - (q11EdgeS001G034082F01LogY ^ 2))))) + ((q11EdgeS001G034082F01LogUp - q11EdgeS001G034082F01LogDown) / q11EdgeS001G034082F01LogDown)) = N3.frac (-10336149113716979331543196743501738686171967642949295872028251138735123971505260996416984123369133977237776487598787821140080308310339077305233480916218075037) (204641418217095685252270773982129260999163957421926783453653299054107732740891280749123479462104644921795105801348620244321542199353661132372991059140605378560) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (4 : Int) * (693147180559945309418 : Int) * (125000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G034082F01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (125000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (204641418217095685252270773982129260999163957421926783453653299054107732740891280749123479462104644921795105801348620244321542199353661132372991059140605378560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (19516126462659424329020573995793272113720317594711950631490068345461629175271156382477138467989410869769583301672803902084497661528936494099902254022656000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-10336149113716979331543196743501738686171967642949295872028251138735123971505260996416984123369133977237776487598787821140080308310339077305233480916218075037 : Int) * 125000000000000000000 + (346573590279972654709 : Int) * 204641418217095685252270773982129260999163957421926783453653299054107732740891280749123479462104644921795105801348620244321542199353661132372991059140605378560) * (19516126462659424329020573995793272113720317594711950631490068345461629175271156382477138467989410869769583301672803902084497661528936494099902254022656000000000000000000000 : Int) = (53124460138145164273530297001705295909901886210082946062964459415842071752172465447328109226329697241909449618658570210987689176959765614148585171873925803405410872141118707 : Int) * 204641418217095685252270773982129260999163957421926783453653299054107732740891280749123479462104644921795105801348620244321542199353661132372991059140605378560 * 125000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G034082F01LogY * q11EdgeS001G034082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS001G034082F01LogY) * q11EdgeS001G034082F01LogP6) / ((1 : Rat) - (q11EdgeS001G034082F01LogY ^ 2))))) + ((q11EdgeS001G034082F01LogUp - q11EdgeS001G034082F01LogDown) / q11EdgeS001G034082F01LogDown)) + ((q11EdgeS001G034082F01LogK : Rat) * L2.hi)) = N3.frac (53124460138145164273530297001705295909901886210082946062964459415842071752172465447328109226329697241909449618658570210987689176959765614148585171873925803405410872141118707) (19516126462659424329020573995793272113720317594711950631490068345461629175271156382477138467989410869769583301672803902084497661528936494099902254022656000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (19516126462659424329020573995793272113720317594711950631490068345461629175271156382477138467989410869769583301672803902084497661528936494099902254022656000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (2992958759154 : Int) * 19516126462659424329020573995793272113720317594711950631490068345461629175271156382477138467989410869769583301672803902084497661528936494099902254022656000000000000000000000 ≤ (53124460138126494914697605842004204214169584770871241907655041914728147677662476635567169156270106085160158413628086713625244626327883415359512531492668542957003511660184333 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 18994267963174687565818328375286548662785545513040937448761977853139252302562318068657152425596726563965905079783642030907507672181451435038245913292087484837472145042833408 rfl
  have hInt115 : (53124460138126494914697605842004204214169584770871241907655041914728147677662476635567169156270106085160158413628086713625244626327883415359512531492668542957003511660184333 : Int) * 1099511627776 < ((2992958759154 : Int)+1) * 19516126462659424329020573995793272113720317594711950631490068345461629175271156382477138467989410869769583301672803902084497661528936494099902254022656000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 521858499484736763202245620506723450934772081671013182728090492322376872708838313819986042392684305803678221889161871176989989347485059061656340730568515162527854957166591 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G034082F01LogY * q11EdgeS001G034082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS001G034082F01LogY) * q11EdgeS001G034082F01LogP6) / ((1 : Rat) - (q11EdgeS001G034082F01LogY ^ 2))))) + ((q11EdgeS001G034082F01LogK : Rat) * L2.lo))) = N3.frac (2992958759154) 1099511627776 := root129_rdn_cert (2992958759154 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (19516126462659424329020573995793272113720317594711950631490068345461629175271156382477138467989410869769583301672803902084497661528936494099902254022656000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((2992958759157 : Int)-1) * 19516126462659424329020573995793272113720317594711950631490068345461629175271156382477138467989410869769583301672803902084497661528936494099902254022656000000000000000000000 < (53124460138145164273530297001705295909901886210082946062964459415842071752172465447328109226329697241909449618658570210987689176959765614148585171873925803405410872141118707 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 489192157522339153409684362558872205713260398817785777934793545568101942839274710907429568085846401734208361724844742540158102374853353940881082293536073969239915214405631 rfl
  have hInt119 : (53124460138145164273530297001705295909901886210082946062964459415842071752172465447328109226329697241909449618658570210987689176959765614148585171873925803405410872141118707 : Int) * 1099511627776 ≤ (2992958759157 : Int) * 19516126462659424329020573995793272113720317594711950631490068345461629175271156382477138467989410869769583301672803902084497661528936494099902254022656000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19026934305137085175610889633234399908007057195894164853555274799893527232431881671569708899903564468035374939947959159544339559154083140159021171729119926030760084785594368 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G034082F01LogY * q11EdgeS001G034082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS001G034082F01LogY) * q11EdgeS001G034082F01LogP6) / ((1 : Rat) - (q11EdgeS001G034082F01LogY ^ 2))))) + ((q11EdgeS001G034082F01LogUp - q11EdgeS001G034082F01LogDown) / q11EdgeS001G034082F01LogDown)) + ((q11EdgeS001G034082F01LogK : Rat) * L2.hi))) = N3.frac (2992958759157) 1099511627776 := root129_rup_cert (2992958759157 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G034082F01LogPositive.lo = N3.frac (1496479379577) (549755813888) := rfl
  have hBridge122 : q11EdgeS001G034082F01LogPositive.hi = N3.frac (2992958759157) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (2992958759154 : Int) * 549755813888 = (1496479379577 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G034082F01LogY * q11EdgeS001G034082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS001G034082F01LogY) * q11EdgeS001G034082F01LogP6) / ((1 : Rat) - (q11EdgeS001G034082F01LogY ^ 2))))) + ((q11EdgeS001G034082F01LogK : Rat) * L2.lo))) = q11EdgeS001G034082F01LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (2992958759157 : Int) * 1099511627776 = (2992958759157 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G034082F01LogY * q11EdgeS001G034082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS001G034082F01LogY) * q11EdgeS001G034082F01LogP6) / ((1 : Rat) - (q11EdgeS001G034082F01LogY ^ 2))))) + ((q11EdgeS001G034082F01LogUp - q11EdgeS001G034082F01LogDown) / q11EdgeS001G034082F01LogDown)) + ((q11EdgeS001G034082F01LogK : Rat) * L2.hi))) = q11EdgeS001G034082F01LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G034082F01LogValue : QI := ⟨((1496479379577 : Rat) / 549755813888), ((2992958759157 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G034082F01LogValue_exact : logI q11EdgeS001G034082F01LogArgument = q11EdgeS001G034082F01LogValue := by
  refine q11LogI082_exact q11EdgeS001G034082F01LogArgument q11EdgeS001G034082F01LogK q11EdgeS001G034082F01LogPositive q11EdgeS001G034082F01LogValue q11EdgeS001G034082F01LogK_exact q11EdgeS001G034082F01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G034082F01LogArgument = N3.frac (612465909719585683373197175406633891638041) (40262203449071947362832730078226025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (40262203449071947362832730078226025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40262203449071947362832730078226024999999 rfl
  have hInt7 : (0 : Int) * 40262203449071947362832730078226025000000 < (612465909719585683373197175406633891638041 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 612465909719585683373197175406633891638040 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G034082F01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G034082F01LogPositive.lo = N3.frac (1496479379577) (549755813888) := rfl
  have hBridge10 : q11EdgeS001G034082F01LogPositive.hi = N3.frac (2992958759157) (1099511627776) := rfl
  have hBridge11 : q11EdgeS001G034082F01LogValue.lo = N3.frac (1496479379577) (549755813888) := rfl
  have hBridge12 : q11EdgeS001G034082F01LogValue.hi = N3.frac (2992958759157) (1099511627776) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1496479379577 : Int) * 549755813888 = (1496479379577 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS001G034082F01LogPositive.lo = q11EdgeS001G034082F01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2992958759157 : Int) * 1099511627776 = (2992958759157 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS001G034082F01LogPositive.hi = q11EdgeS001G034082F01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G034082F01AtanMagnitude : Rat := ((782163360277779863429 : Rat) / 26198999190000000000)
def q11EdgeS001G034082F01AtanReduced : Rat := ((26198999190000000000 : Rat) / 782163360277779863429)
def q11EdgeS001G034082F01AtanRatio : Rat := ((26198999190000000000 : Rat) / 782163360277779863429)
def q11EdgeS001G034082F01AtanDown : Rat := ((36828756891 : Rat) / 1099511627776)
def q11EdgeS001G034082F01AtanUp : Rat := ((9207189223 : Rat) / 274877906944)
def q11EdgeS001G034082F01AtanIndex : Nat := 0
theorem q11EdgeS001G034082F01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G034082F01AtanArgument = q11EdgeS001G034082F01AtanMagnitude := by
  have hBridge1 : q11EdgeS001G034082F01AtanArgument = N3.frac (782163360277779863429) (26198999190000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (26198999190000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26198999189999999999 rfl
  have hInt5 : (0 : Int) * 26198999190000000000 ≤ (782163360277779863429 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 782163360277779863429 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G034082F01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G034082F01AtanMagnitude = N3.frac (782163360277779863429) (26198999190000000000) := rfl
  have hInt8 : (26198999190000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (26198999190000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (782163360277779863429 : Int) * 26198999190000000000 = (782163360277779863429 : Int) * 26198999190000000000 := rfl
  have hBridge11 : q11EdgeS001G034082F01AtanArgument = q11EdgeS001G034082F01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G034082F01AtanReduced_exact : q11AtanPArg082 q11EdgeS001G034082F01AtanMagnitude = q11EdgeS001G034082F01AtanReduced := by
  have hBridge1 : q11EdgeS001G034082F01AtanMagnitude = N3.frac (782163360277779863429) (26198999190000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (26198999190000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26198999189999999999 rfl
  have hInt5 : (1 : Int) * 26198999190000000000 < (782163360277779863429 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 755964361087779863428 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G034082F01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (26198999190000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (782163360277779863429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (782163360277779863429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 26198999190000000000 * (782163360277779863429 : Int) = (26198999190000000000 : Int) * 1 * (782163360277779863429 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G034082F01AtanMagnitude) = N3.frac (26198999190000000000) (782163360277779863429) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G034082F01AtanReduced = N3.frac (26198999190000000000) (782163360277779863429) := rfl
  have hInt14 : (782163360277779863429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (782163360277779863429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (26198999190000000000 : Int) * 782163360277779863429 = (26198999190000000000 : Int) * 782163360277779863429 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G034082F01AtanMagnitude) = q11EdgeS001G034082F01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G034082F01AtanIndex_exact : atIdx q11EdgeS001G034082F01AtanReduced = q11EdgeS001G034082F01AtanIndex := by
  have hBridge1 : q11EdgeS001G034082F01AtanReduced = N3.frac (26198999190000000000) (782163360277779863429) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (782163360277779863429 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 782163360277779863428 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (26198999190000000000 : Int) * 8 < (1 : Int) * 782163360277779863429 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 572571366757779863428 rfl
  have hBridge13 : q11EdgeS001G034082F01AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G034082F01AtanIndex]
theorem q11EdgeS001G034082F01AtanRatio_exact : (q11EdgeS001G034082F01AtanReduced - (q11EdgeS001G034082F01AtanIndex : Rat) / 4) / (1 + q11EdgeS001G034082F01AtanReduced * ((q11EdgeS001G034082F01AtanIndex : Rat) / 4)) = q11EdgeS001G034082F01AtanRatio := by
  have hBridge1 : q11EdgeS001G034082F01AtanReduced = N3.frac (26198999190000000000) (782163360277779863429) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G034082F01AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G034082F01AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G034082F01AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G034082F01AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (782163360277779863429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (782163360277779863429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((26198999190000000000 : Int) * 1 - (0 : Int) * 782163360277779863429) * (782163360277779863429 : Int) = (26198999190000000000 : Int) * 782163360277779863429 * 1 := rfl
  have hBridge16 : (q11EdgeS001G034082F01AtanReduced - ((q11EdgeS001G034082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (26198999190000000000) (782163360277779863429) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (782163360277779863429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (26198999190000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 782163360277779863429 * 1 := rfl
  have hBridge22 : (q11EdgeS001G034082F01AtanReduced * ((q11EdgeS001G034082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G034082F01AtanReduced * ((q11EdgeS001G034082F01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (782163360277779863429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (782163360277779863429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (26198999190000000000 : Int) * 1 * (782163360277779863429 : Int) = (26198999190000000000 : Int) * 782163360277779863429 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G034082F01AtanReduced - ((q11EdgeS001G034082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G034082F01AtanReduced * ((q11EdgeS001G034082F01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (26198999190000000000) (782163360277779863429) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G034082F01AtanRatio = N3.frac (26198999190000000000) (782163360277779863429) := rfl
  have hInt35 : (782163360277779863429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (782163360277779863429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (26198999190000000000 : Int) * 782163360277779863429 = (26198999190000000000 : Int) * 782163360277779863429 := rfl
  have hBridge38 : ((q11EdgeS001G034082F01AtanReduced - ((q11EdgeS001G034082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G034082F01AtanReduced * ((q11EdgeS001G034082F01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G034082F01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G034082F01AtanDown_exact : rdn q11EdgeS001G034082F01AtanRatio = q11EdgeS001G034082F01AtanDown := by
  have hBridge1 : q11EdgeS001G034082F01AtanRatio = N3.frac (26198999190000000000) (782163360277779863429) := rfl
  have hInt2 : 0 < (782163360277779863429 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (36828756891 : Int) * 782163360277779863429 ≤ (26198999190000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 781004681998177360761 rfl
  have hInt4 : (26198999190000000000 : Int) * 1099511627776 < ((36828756891 : Int)+1) * 782163360277779863429 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1158678279602502667 rfl
  have hBridge5 : (rdn q11EdgeS001G034082F01AtanRatio) = N3.frac (36828756891) 1099511627776 := root129_rdn_cert (36828756891 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G034082F01AtanDown = N3.frac (36828756891) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (36828756891 : Int) * 1099511627776 = (36828756891 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G034082F01AtanRatio) = q11EdgeS001G034082F01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G034082F01AtanUp_exact : rup q11EdgeS001G034082F01AtanRatio = q11EdgeS001G034082F01AtanUp := by
  have hBridge1 : q11EdgeS001G034082F01AtanRatio = N3.frac (26198999190000000000) (782163360277779863429) := rfl
  have hInt2 : 0 < (782163360277779863429 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((36828756892 : Int)-1) * 782163360277779863429 < (26198999190000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 781004681998177360760 rfl
  have hInt4 : (26198999190000000000 : Int) * 1099511627776 ≤ (36828756892 : Int) * 782163360277779863429 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1158678279602502668 rfl
  have hBridge5 : (rup q11EdgeS001G034082F01AtanRatio) = N3.frac (36828756892) 1099511627776 := root129_rup_cert (36828756892 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G034082F01AtanUp = N3.frac (9207189223) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (36828756892 : Int) * 274877906944 = (9207189223 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G034082F01AtanRatio) = q11EdgeS001G034082F01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G034082F01AtanH0 : Rat := ((993794650734014118505325855986116640775717958873707108017362463609888830348608438999385659491664795203112321624856411814837 : Rat) / (385 * 2 ^ 400))
def q11EdgeS001G034082F01AtanH1 : Rat := ((821801866133447846796408176992132167286688009760994757502236147136756219326657282862818290331928649 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS001G034082F01AtanH2 : Rat := ((135938291525694447231925750317250452839519575114555891148380106895235702277 : Rat) / (385 * 2 ^ 240))
def q11EdgeS001G034082F01AtanH3 : Rat := ((16062502041249422990204672719269615253603054553495 : Rat) / (77 * 2 ^ 160))
def q11EdgeS001G034082F01AtanH4 : Rat := ((13285976799753693501895007 : Rat) / (99 * 2 ^ 80))
def q11EdgeS001G034082F01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G034082F01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G034082F01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G034082F01AtanP1 : Rat := ((1356357334136379985881 : Rat) / (1 * 2 ^ 80))
def q11EdgeS001G034082F01AtanP2 : Rat := ((1839705217865547544139621103056901759346161 : Rat) / (1 * 2 ^ 160))
def q11EdgeS001G034082F01AtanP3 : Rat := ((2495297664900902209057169206138494270934258424974007496971552841 : Rat) / (1 * 2 ^ 240))
def q11EdgeS001G034082F01AtanP4 : Rat := ((3384515288641721754779569990560282970753660273765397380565508925487854420714225437921 : Rat) / (1 * 2 ^ 320))
def q11EdgeS001G034082F01AtanP5 : Rat := ((4590612134245906347761605962647118876076897314496893456619612587995789362513674257787499561773517021993401 : Rat) / (1 * 2 ^ 400))
def q11EdgeS001G034082F01AtanP6 : Rat := ((6226510436459895252317212715344325838676436306187461804523995528198953313703162378184146530079788204287554684732107194855171281 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS001G034082F01AtanH6_exact : hsum (-q11EdgeS001G034082F01AtanDown ^ 2) 6 0 = q11EdgeS001G034082F01AtanH6 := by
  have hBridge1 : q11EdgeS001G034082F01AtanDown = N3.frac (36828756891) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (36828756891 : Int) * (36828756891 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1356357334136379985881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G034082F01AtanDown * q11EdgeS001G034082F01AtanDown) = N3.frac (1356357334136379985881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G034082F01AtanDown ^ 2) = (q11EdgeS001G034082F01AtanDown * q11EdgeS001G034082F01AtanDown) := pow_two q11EdgeS001G034082F01AtanDown
  have hBridge8 : (q11EdgeS001G034082F01AtanDown ^ 2) = N3.frac (1356357334136379985881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G034082F01AtanDown ^ 2)) = N3.frac (-1356357334136379985881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1356357334136379985881) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G034082F01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G034082F01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G034082F01AtanH5_exact : hsum (-q11EdgeS001G034082F01AtanDown ^ 2) 5 1 = q11EdgeS001G034082F01AtanH5 := by
  have hBridge1 : q11EdgeS001G034082F01AtanDown = N3.frac (36828756891) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (36828756891 : Int) * (36828756891 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1356357334136379985881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G034082F01AtanDown * q11EdgeS001G034082F01AtanDown) = N3.frac (1356357334136379985881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G034082F01AtanDown ^ 2) = (q11EdgeS001G034082F01AtanDown * q11EdgeS001G034082F01AtanDown) := pow_two q11EdgeS001G034082F01AtanDown
  have hBridge8 : (q11EdgeS001G034082F01AtanDown ^ 2) = N3.frac (1356357334136379985881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G034082F01AtanDown ^ 2)) = N3.frac (-1356357334136379985881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1356357334136379985881) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G034082F01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G034082F01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1356357334136379985881 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G034082F01AtanDown ^ 2)) * q11EdgeS001G034082F01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G034082F01AtanDown ^ 2)) * q11EdgeS001G034082F01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G034082F01AtanDown ^ 2)) * q11EdgeS001G034082F01AtanH6)) = q11EdgeS001G034082F01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G034082F01AtanDown ^ 2) 5 0 q11EdgeS001G034082F01AtanH6 q11EdgeS001G034082F01AtanH5 q11EdgeS001G034082F01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_f19bb9e0d027d897 : q11EdgeS001G034082F01AtanH4 = N3.frac (13285976799753693501895007) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G034082F01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G034082F01AtanH4_exact : hsum (-q11EdgeS001G034082F01AtanDown ^ 2) 4 2 = q11EdgeS001G034082F01AtanH4 := by
  have hBridge1 : q11EdgeS001G034082F01AtanDown = N3.frac (36828756891) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (36828756891 : Int) * (36828756891 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1356357334136379985881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G034082F01AtanDown * q11EdgeS001G034082F01AtanDown) = N3.frac (1356357334136379985881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G034082F01AtanDown ^ 2) = (q11EdgeS001G034082F01AtanDown * q11EdgeS001G034082F01AtanDown) := pow_two q11EdgeS001G034082F01AtanDown
  have hBridge8 : (q11EdgeS001G034082F01AtanDown ^ 2) = N3.frac (1356357334136379985881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G034082F01AtanDown ^ 2)) = N3.frac (-1356357334136379985881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1356357334136379985881) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G034082F01AtanH4 = N3.frac (13285976799753693501895007) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_f19bb9e0d027d897
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G034082F01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1356357334136379985881 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-1356357334136379985881 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G034082F01AtanDown ^ 2)) * q11EdgeS001G034082F01AtanH5) = N3.frac (-1356357334136379985881) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-1356357334136379985881 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13285976799753693501895007 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G034082F01AtanDown ^ 2)) * q11EdgeS001G034082F01AtanH5)) = N3.frac (13285976799753693501895007) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13285976799753693501895007 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13285976799753693501895007 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G034082F01AtanDown ^ 2)) * q11EdgeS001G034082F01AtanH5)) = q11EdgeS001G034082F01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G034082F01AtanDown ^ 2) 4 1 q11EdgeS001G034082F01AtanH5 q11EdgeS001G034082F01AtanH4 q11EdgeS001G034082F01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_8c062b55f50a49b5 : q11EdgeS001G034082F01AtanH3 = N3.frac (16062502041249422990204672719269615253603054553495) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G034082F01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G034082F01AtanH3_exact : hsum (-q11EdgeS001G034082F01AtanDown ^ 2) 3 3 = q11EdgeS001G034082F01AtanH3 := by
  have hBridge1 : q11EdgeS001G034082F01AtanDown = N3.frac (36828756891) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (36828756891 : Int) * (36828756891 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1356357334136379985881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G034082F01AtanDown * q11EdgeS001G034082F01AtanDown) = N3.frac (1356357334136379985881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G034082F01AtanDown ^ 2) = (q11EdgeS001G034082F01AtanDown * q11EdgeS001G034082F01AtanDown) := pow_two q11EdgeS001G034082F01AtanDown
  have hBridge8 : (q11EdgeS001G034082F01AtanDown ^ 2) = N3.frac (1356357334136379985881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G034082F01AtanDown ^ 2)) = N3.frac (-1356357334136379985881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1356357334136379985881) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G034082F01AtanH3 = N3.frac (16062502041249422990204672719269615253603054553495) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_8c062b55f50a49b5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G034082F01AtanH4 = N3.frac (13285976799753693501895007) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_f19bb9e0d027d897
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1356357334136379985881 : Int) * (13285976799753693501895007 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-2002281341501301433694348658499708944600488463 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G034082F01AtanDown ^ 2)) * q11EdgeS001G034082F01AtanH4) = N3.frac (-2002281341501301433694348658499708944600488463) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-2002281341501301433694348658499708944600488463 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16062502041249422990204672719269615253603054553495 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G034082F01AtanDown ^ 2)) * q11EdgeS001G034082F01AtanH4)) = N3.frac (16062502041249422990204672719269615253603054553495) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16062502041249422990204672719269615253603054553495 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16062502041249422990204672719269615253603054553495 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G034082F01AtanDown ^ 2)) * q11EdgeS001G034082F01AtanH4)) = q11EdgeS001G034082F01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G034082F01AtanDown ^ 2) 3 2 q11EdgeS001G034082F01AtanH4 q11EdgeS001G034082F01AtanH3 q11EdgeS001G034082F01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_8208005de07d2aca : q11EdgeS001G034082F01AtanH2 = N3.frac (135938291525694447231925750317250452839519575114555891148380106895235702277) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G034082F01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G034082F01AtanH2_exact : hsum (-q11EdgeS001G034082F01AtanDown ^ 2) 2 4 = q11EdgeS001G034082F01AtanH2 := by
  have hBridge1 : q11EdgeS001G034082F01AtanDown = N3.frac (36828756891) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (36828756891 : Int) * (36828756891 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1356357334136379985881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G034082F01AtanDown * q11EdgeS001G034082F01AtanDown) = N3.frac (1356357334136379985881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G034082F01AtanDown ^ 2) = (q11EdgeS001G034082F01AtanDown * q11EdgeS001G034082F01AtanDown) := pow_two q11EdgeS001G034082F01AtanDown
  have hBridge8 : (q11EdgeS001G034082F01AtanDown ^ 2) = N3.frac (1356357334136379985881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G034082F01AtanDown ^ 2)) = N3.frac (-1356357334136379985881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1356357334136379985881) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G034082F01AtanH2 = N3.frac (135938291525694447231925750317250452839519575114555891148380106895235702277) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_8208005de07d2aca
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G034082F01AtanH3 = N3.frac (16062502041249422990204672719269615253603054553495) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_8c062b55f50a49b5
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-1356357334136379985881 : Int) * (16062502041249422990204672719269615253603054553495 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-21786492448229229197631447990854575839336988973353725396714120859204095 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G034082F01AtanDown ^ 2)) * q11EdgeS001G034082F01AtanH3) = N3.frac (-21786492448229229197631447990854575839336988973353725396714120859204095) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-21786492448229229197631447990854575839336988973353725396714120859204095 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (135938291525694447231925750317250452839519575114555891148380106895235702277 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G034082F01AtanDown ^ 2)) * q11EdgeS001G034082F01AtanH3)) = N3.frac (135938291525694447231925750317250452839519575114555891148380106895235702277) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (135938291525694447231925750317250452839519575114555891148380106895235702277 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (135938291525694447231925750317250452839519575114555891148380106895235702277 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G034082F01AtanDown ^ 2)) * q11EdgeS001G034082F01AtanH3)) = q11EdgeS001G034082F01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G034082F01AtanDown ^ 2) 2 3 q11EdgeS001G034082F01AtanH3 q11EdgeS001G034082F01AtanH2 q11EdgeS001G034082F01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_81da8ea23168f9ad : q11EdgeS001G034082F01AtanH1 = N3.frac (821801866133447846796408176992132167286688009760994757502236147136756219326657282862818290331928649) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G034082F01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G034082F01AtanH1_exact : hsum (-q11EdgeS001G034082F01AtanDown ^ 2) 1 5 = q11EdgeS001G034082F01AtanH1 := by
  have hBridge1 : q11EdgeS001G034082F01AtanDown = N3.frac (36828756891) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (36828756891 : Int) * (36828756891 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1356357334136379985881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G034082F01AtanDown * q11EdgeS001G034082F01AtanDown) = N3.frac (1356357334136379985881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G034082F01AtanDown ^ 2) = (q11EdgeS001G034082F01AtanDown * q11EdgeS001G034082F01AtanDown) := pow_two q11EdgeS001G034082F01AtanDown
  have hBridge8 : (q11EdgeS001G034082F01AtanDown ^ 2) = N3.frac (1356357334136379985881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G034082F01AtanDown ^ 2)) = N3.frac (-1356357334136379985881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1356357334136379985881) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G034082F01AtanH1 = N3.frac (821801866133447846796408176992132167286688009760994757502236147136756219326657282862818290331928649) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_81da8ea23168f9ad
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G034082F01AtanH2 = N3.frac (135938291525694447231925750317250452839519575114555891148380106895235702277) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_8208005de07d2aca
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-1356357334136379985881 : Int) * (135938291525694447231925750317250452839519575114555891148380106895235702277 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-184380898700844975225059961048465611784410448772186309124957291599458366296442965340704379551037 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G034082F01AtanDown ^ 2)) * q11EdgeS001G034082F01AtanH2) = N3.frac (-184380898700844975225059961048465611784410448772186309124957291599458366296442965340704379551037) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-184380898700844975225059961048465611784410448772186309124957291599458366296442965340704379551037 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (821801866133447846796408176992132167286688009760994757502236147136756219326657282862818290331928649 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G034082F01AtanDown ^ 2)) * q11EdgeS001G034082F01AtanH2)) = N3.frac (821801866133447846796408176992132167286688009760994757502236147136756219326657282862818290331928649) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (821801866133447846796408176992132167286688009760994757502236147136756219326657282862818290331928649 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (821801866133447846796408176992132167286688009760994757502236147136756219326657282862818290331928649 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G034082F01AtanDown ^ 2)) * q11EdgeS001G034082F01AtanH2)) = q11EdgeS001G034082F01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G034082F01AtanDown ^ 2) 1 4 q11EdgeS001G034082F01AtanH2 q11EdgeS001G034082F01AtanH1 q11EdgeS001G034082F01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_bb7604c39e088e04 : q11EdgeS001G034082F01AtanH0 = N3.frac (993794650734014118505325855986116640775717958873707108017362463609888830348608438999385659491664795203112321624856411814837) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G034082F01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G034082F01AtanH0_exact : hsum (-q11EdgeS001G034082F01AtanDown ^ 2) 0 6 = q11EdgeS001G034082F01AtanH0 := by
  have hBridge1 : q11EdgeS001G034082F01AtanDown = N3.frac (36828756891) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (36828756891 : Int) * (36828756891 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1356357334136379985881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G034082F01AtanDown * q11EdgeS001G034082F01AtanDown) = N3.frac (1356357334136379985881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G034082F01AtanDown ^ 2) = (q11EdgeS001G034082F01AtanDown * q11EdgeS001G034082F01AtanDown) := pow_two q11EdgeS001G034082F01AtanDown
  have hBridge8 : (q11EdgeS001G034082F01AtanDown ^ 2) = N3.frac (1356357334136379985881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G034082F01AtanDown ^ 2)) = N3.frac (-1356357334136379985881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1356357334136379985881) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G034082F01AtanH0 = N3.frac (993794650734014118505325855986116640775717958873707108017362463609888830348608438999385659491664795203112321624856411814837) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_bb7604c39e088e04
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G034082F01AtanH1 = N3.frac (821801866133447846796408176992132167286688009760994757502236147136756219326657282862818290331928649) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_81da8ea23168f9ad
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-1356357334136379985881 : Int) * (821801866133447846796408176992132167286688009760994757502236147136756219326657282862818290331928649 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-371552329445688512203025235042930841218771365543944422441388658260504127875420933027801521188269899710399584651373134923 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G034082F01AtanDown ^ 2)) * q11EdgeS001G034082F01AtanH1) = N3.frac (-371552329445688512203025235042930841218771365543944422441388658260504127875420933027801521188269899710399584651373134923) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-371552329445688512203025235042930841218771365543944422441388658260504127875420933027801521188269899710399584651373134923 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (993794650734014118505325855986116640775717958873707108017362463609888830348608438999385659491664795203112321624856411814837 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G034082F01AtanDown ^ 2)) * q11EdgeS001G034082F01AtanH1)) = N3.frac (993794650734014118505325855986116640775717958873707108017362463609888830348608438999385659491664795203112321624856411814837) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (993794650734014118505325855986116640775717958873707108017362463609888830348608438999385659491664795203112321624856411814837 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (993794650734014118505325855986116640775717958873707108017362463609888830348608438999385659491664795203112321624856411814837 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G034082F01AtanDown ^ 2)) * q11EdgeS001G034082F01AtanH1)) = q11EdgeS001G034082F01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G034082F01AtanDown ^ 2) 0 5 q11EdgeS001G034082F01AtanH1 q11EdgeS001G034082F01AtanH0 q11EdgeS001G034082F01AtanH1_exact hBridge33
theorem q11EdgeS001G034082F01AtanP0_exact : (q11EdgeS001G034082F01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G034082F01AtanP0 := by
  have hBridge1 : q11EdgeS001G034082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G034082F01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_cb6138ce9b8b71fc : q11EdgeS001G034082F01AtanP1 = N3.frac (1356357334136379985881) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G034082F01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G034082F01AtanP1_exact : (q11EdgeS001G034082F01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G034082F01AtanP1 := by
  have hBridge1 : q11EdgeS001G034082F01AtanP1 = N3.frac (1356357334136379985881) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_cb6138ce9b8b71fc
  have hBridge2 : q11EdgeS001G034082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G034082F01AtanDown = N3.frac (36828756891) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (36828756891 : Int) * (36828756891 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1356357334136379985881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G034082F01AtanDown * q11EdgeS001G034082F01AtanDown) = N3.frac (1356357334136379985881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G034082F01AtanDown ^ 2) = (q11EdgeS001G034082F01AtanDown * q11EdgeS001G034082F01AtanDown) := pow_two q11EdgeS001G034082F01AtanDown
  have hBridge10 : (q11EdgeS001G034082F01AtanDown ^ 2) = N3.frac (1356357334136379985881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1356357334136379985881 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1356357334136379985881 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G034082F01AtanP0 * (q11EdgeS001G034082F01AtanDown ^ 2)) = N3.frac (1356357334136379985881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1356357334136379985881 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (1356357334136379985881 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G034082F01AtanP0 * (q11EdgeS001G034082F01AtanDown ^ 2)) = q11EdgeS001G034082F01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G034082F01AtanDown ^ 2) 0 q11EdgeS001G034082F01AtanP0 q11EdgeS001G034082F01AtanP1 q11EdgeS001G034082F01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_06b266ef4abd608d : q11EdgeS001G034082F01AtanP2 = N3.frac (1839705217865547544139621103056901759346161) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G034082F01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G034082F01AtanP2_exact : (q11EdgeS001G034082F01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G034082F01AtanP2 := by
  have hBridge1 : q11EdgeS001G034082F01AtanP2 = N3.frac (1839705217865547544139621103056901759346161) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_06b266ef4abd608d
  have hBridge2 : q11EdgeS001G034082F01AtanP1 = N3.frac (1356357334136379985881) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_cb6138ce9b8b71fc
  have hBridge3 : q11EdgeS001G034082F01AtanDown = N3.frac (36828756891) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (36828756891 : Int) * (36828756891 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1356357334136379985881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G034082F01AtanDown * q11EdgeS001G034082F01AtanDown) = N3.frac (1356357334136379985881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G034082F01AtanDown ^ 2) = (q11EdgeS001G034082F01AtanDown * q11EdgeS001G034082F01AtanDown) := pow_two q11EdgeS001G034082F01AtanDown
  have hBridge10 : (q11EdgeS001G034082F01AtanDown ^ 2) = N3.frac (1356357334136379985881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1356357334136379985881 : Int) * (1356357334136379985881 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (1839705217865547544139621103056901759346161 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G034082F01AtanP1 * (q11EdgeS001G034082F01AtanDown ^ 2)) = N3.frac (1839705217865547544139621103056901759346161) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1839705217865547544139621103056901759346161 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (1839705217865547544139621103056901759346161 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G034082F01AtanP1 * (q11EdgeS001G034082F01AtanDown ^ 2)) = q11EdgeS001G034082F01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G034082F01AtanDown ^ 2) 1 q11EdgeS001G034082F01AtanP1 q11EdgeS001G034082F01AtanP2 q11EdgeS001G034082F01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_a6615eb7f4bcdd33 : q11EdgeS001G034082F01AtanP3 = N3.frac (2495297664900902209057169206138494270934258424974007496971552841) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G034082F01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G034082F01AtanP3_exact : (q11EdgeS001G034082F01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G034082F01AtanP3 := by
  have hBridge1 : q11EdgeS001G034082F01AtanP3 = N3.frac (2495297664900902209057169206138494270934258424974007496971552841) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_a6615eb7f4bcdd33
  have hBridge2 : q11EdgeS001G034082F01AtanP2 = N3.frac (1839705217865547544139621103056901759346161) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_06b266ef4abd608d
  have hBridge3 : q11EdgeS001G034082F01AtanDown = N3.frac (36828756891) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (36828756891 : Int) * (36828756891 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1356357334136379985881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G034082F01AtanDown * q11EdgeS001G034082F01AtanDown) = N3.frac (1356357334136379985881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G034082F01AtanDown ^ 2) = (q11EdgeS001G034082F01AtanDown * q11EdgeS001G034082F01AtanDown) := pow_two q11EdgeS001G034082F01AtanDown
  have hBridge10 : (q11EdgeS001G034082F01AtanDown ^ 2) = N3.frac (1356357334136379985881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1839705217865547544139621103056901759346161 : Int) * (1356357334136379985881 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (2495297664900902209057169206138494270934258424974007496971552841 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G034082F01AtanP2 * (q11EdgeS001G034082F01AtanDown ^ 2)) = N3.frac (2495297664900902209057169206138494270934258424974007496971552841) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2495297664900902209057169206138494270934258424974007496971552841 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (2495297664900902209057169206138494270934258424974007496971552841 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G034082F01AtanP2 * (q11EdgeS001G034082F01AtanDown ^ 2)) = q11EdgeS001G034082F01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G034082F01AtanDown ^ 2) 2 q11EdgeS001G034082F01AtanP2 q11EdgeS001G034082F01AtanP3 q11EdgeS001G034082F01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_ff168eb61d1c03e0 : q11EdgeS001G034082F01AtanP4 = N3.frac (3384515288641721754779569990560282970753660273765397380565508925487854420714225437921) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G034082F01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G034082F01AtanP4_exact : (q11EdgeS001G034082F01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G034082F01AtanP4 := by
  have hBridge1 : q11EdgeS001G034082F01AtanP4 = N3.frac (3384515288641721754779569990560282970753660273765397380565508925487854420714225437921) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_ff168eb61d1c03e0
  have hBridge2 : q11EdgeS001G034082F01AtanP3 = N3.frac (2495297664900902209057169206138494270934258424974007496971552841) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_a6615eb7f4bcdd33
  have hBridge3 : q11EdgeS001G034082F01AtanDown = N3.frac (36828756891) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (36828756891 : Int) * (36828756891 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1356357334136379985881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G034082F01AtanDown * q11EdgeS001G034082F01AtanDown) = N3.frac (1356357334136379985881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G034082F01AtanDown ^ 2) = (q11EdgeS001G034082F01AtanDown * q11EdgeS001G034082F01AtanDown) := pow_two q11EdgeS001G034082F01AtanDown
  have hBridge10 : (q11EdgeS001G034082F01AtanDown ^ 2) = N3.frac (1356357334136379985881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2495297664900902209057169206138494270934258424974007496971552841 : Int) * (1356357334136379985881 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (3384515288641721754779569990560282970753660273765397380565508925487854420714225437921 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G034082F01AtanP3 * (q11EdgeS001G034082F01AtanDown ^ 2)) = N3.frac (3384515288641721754779569990560282970753660273765397380565508925487854420714225437921) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3384515288641721754779569990560282970753660273765397380565508925487854420714225437921 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (3384515288641721754779569990560282970753660273765397380565508925487854420714225437921 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G034082F01AtanP3 * (q11EdgeS001G034082F01AtanDown ^ 2)) = q11EdgeS001G034082F01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G034082F01AtanDown ^ 2) 3 q11EdgeS001G034082F01AtanP3 q11EdgeS001G034082F01AtanP4 q11EdgeS001G034082F01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_9a023d1c1c37746f : q11EdgeS001G034082F01AtanP5 = N3.frac (4590612134245906347761605962647118876076897314496893456619612587995789362513674257787499561773517021993401) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G034082F01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G034082F01AtanP5_exact : (q11EdgeS001G034082F01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G034082F01AtanP5 := by
  have hBridge1 : q11EdgeS001G034082F01AtanP5 = N3.frac (4590612134245906347761605962647118876076897314496893456619612587995789362513674257787499561773517021993401) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_9a023d1c1c37746f
  have hBridge2 : q11EdgeS001G034082F01AtanP4 = N3.frac (3384515288641721754779569990560282970753660273765397380565508925487854420714225437921) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_ff168eb61d1c03e0
  have hBridge3 : q11EdgeS001G034082F01AtanDown = N3.frac (36828756891) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (36828756891 : Int) * (36828756891 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1356357334136379985881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G034082F01AtanDown * q11EdgeS001G034082F01AtanDown) = N3.frac (1356357334136379985881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G034082F01AtanDown ^ 2) = (q11EdgeS001G034082F01AtanDown * q11EdgeS001G034082F01AtanDown) := pow_two q11EdgeS001G034082F01AtanDown
  have hBridge10 : (q11EdgeS001G034082F01AtanDown ^ 2) = N3.frac (1356357334136379985881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3384515288641721754779569990560282970753660273765397380565508925487854420714225437921 : Int) * (1356357334136379985881 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (4590612134245906347761605962647118876076897314496893456619612587995789362513674257787499561773517021993401 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G034082F01AtanP4 * (q11EdgeS001G034082F01AtanDown ^ 2)) = N3.frac (4590612134245906347761605962647118876076897314496893456619612587995789362513674257787499561773517021993401) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4590612134245906347761605962647118876076897314496893456619612587995789362513674257787499561773517021993401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (4590612134245906347761605962647118876076897314496893456619612587995789362513674257787499561773517021993401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G034082F01AtanP4 * (q11EdgeS001G034082F01AtanDown ^ 2)) = q11EdgeS001G034082F01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G034082F01AtanDown ^ 2) 4 q11EdgeS001G034082F01AtanP4 q11EdgeS001G034082F01AtanP5 q11EdgeS001G034082F01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_513aace29c9f2317 : q11EdgeS001G034082F01AtanP6 = N3.frac (6226510436459895252317212715344325838676436306187461804523995528198953313703162378184146530079788204287554684732107194855171281) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS001G034082F01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G034082F01AtanP6_exact : (q11EdgeS001G034082F01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G034082F01AtanP6 := by
  have hBridge1 : q11EdgeS001G034082F01AtanP6 = N3.frac (6226510436459895252317212715344325838676436306187461804523995528198953313703162378184146530079788204287554684732107194855171281) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_513aace29c9f2317
  have hBridge2 : q11EdgeS001G034082F01AtanP5 = N3.frac (4590612134245906347761605962647118876076897314496893456619612587995789362513674257787499561773517021993401) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_9a023d1c1c37746f
  have hBridge3 : q11EdgeS001G034082F01AtanDown = N3.frac (36828756891) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (36828756891 : Int) * (36828756891 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1356357334136379985881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G034082F01AtanDown * q11EdgeS001G034082F01AtanDown) = N3.frac (1356357334136379985881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G034082F01AtanDown ^ 2) = (q11EdgeS001G034082F01AtanDown * q11EdgeS001G034082F01AtanDown) := pow_two q11EdgeS001G034082F01AtanDown
  have hBridge10 : (q11EdgeS001G034082F01AtanDown ^ 2) = N3.frac (1356357334136379985881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4590612134245906347761605962647118876076897314496893456619612587995789362513674257787499561773517021993401 : Int) * (1356357334136379985881 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (6226510436459895252317212715344325838676436306187461804523995528198953313703162378184146530079788204287554684732107194855171281 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G034082F01AtanP5 * (q11EdgeS001G034082F01AtanDown ^ 2)) = N3.frac (6226510436459895252317212715344325838676436306187461804523995528198953313703162378184146530079788204287554684732107194855171281) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6226510436459895252317212715344325838676436306187461804523995528198953313703162378184146530079788204287554684732107194855171281 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (6226510436459895252317212715344325838676436306187461804523995528198953313703162378184146530079788204287554684732107194855171281 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G034082F01AtanP5 * (q11EdgeS001G034082F01AtanDown ^ 2)) = q11EdgeS001G034082F01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G034082F01AtanDown ^ 2) 5 q11EdgeS001G034082F01AtanP5 q11EdgeS001G034082F01AtanP6 q11EdgeS001G034082F01AtanP5_exact hBridge19
def q11EdgeS001G034082F01AtanSeries : QI := ⟨((575210387511915143308872721202229125932271768961455573303990374631798512383277378027036857020139907697447319852479062599052088659652459190903514376360646851061 : Rat) / (5005 * 2 ^ 520)), ((575210387527539494979776534460908974454951679583002931493084756848583126766997407948517781685537161889591924799838895117841091219711708822112615422146445657611 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS001G034082F01AtanShifted : QI := ⟨((575210387511915143308872721202229125932271768961455573303990374631798512383277378027036857020139907697447319852479062599052088659652459190903514376360646851061 : Rat) / (5005 * 2 ^ 520)), ((575210387527539494979776534460908974454951679583002931493084756848583126766997407948517781685537161889591924799838895117841091219711708822112615422146445657611 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS001G034082F01AtanPositive : QI := ⟨((503725909836820146419981568038045458801349649019808900282541125823324868752714370153894542836048839013245071987102716249216790257181877639213093459369158057707658199586968673 : Rat) / (95462799072265625 * 2 ^ 520)), ((503725909837118157279600700918848836002075031717296794165677459125056507152196491696911740135007816246069934132548278280732720865098617176784019933380240770114862494344670111 : Rat) / (95462799072265625 * 2 ^ 520))⟩
def q11EdgeS001G034082F01AtanValue : QI := ⟨((845146916697 : Rat) / 549755813888), ((422573458349 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_f9e5dccc5b5f1e6d : q11EdgeS001G034082F01AtanSeries.lo = N3.frac (575210387511915143308872721202229125932271768961455573303990374631798512383277378027036857020139907697447319852479062599052088659652459190903514376360646851061) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G034082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_bc441d73b15db85c : q11EdgeS001G034082F01AtanSeries.hi = N3.frac (575210387527539494979776534460908974454951679583002931493084756848583126766997407948517781685537161889591924799838895117841091219711708822112615422146445657611) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G034082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G034082F01AtanSeries_exact : atser q11EdgeS001G034082F01AtanRatio = q11EdgeS001G034082F01AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G034082F01AtanRatio q11EdgeS001G034082F01AtanDown q11EdgeS001G034082F01AtanUp q11EdgeS001G034082F01AtanH0 q11EdgeS001G034082F01AtanP6 q11EdgeS001G034082F01AtanSeries
    q11EdgeS001G034082F01AtanDown_exact q11EdgeS001G034082F01AtanUp_exact q11EdgeS001G034082F01AtanH0_exact q11EdgeS001G034082F01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G034082F01AtanDown = N3.frac (36828756891) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G034082F01AtanUp = N3.frac (9207189223) (274877906944) := rfl
  have hBridge6 : q11EdgeS001G034082F01AtanH0 = N3.frac (993794650734014118505325855986116640775717958873707108017362463609888830348608438999385659491664795203112321624856411814837) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_bb7604c39e088e04
  have hBridge7 : q11EdgeS001G034082F01AtanP6 = N3.frac (6226510436459895252317212715344325838676436306187461804523995528198953313703162378184146530079788204287554684732107194855171281) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_513aace29c9f2317
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (36828756891 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 36828756891 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G034082F01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (36828756891 : Int) * (993794650734014118505325855986116640775717958873707108017362463609888830348608438999385659491664795203112321624856411814837 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (36600221591459260674994310238849166834298494363342495253110119179317429996445242980059377751770229383398726659688438893511211979791767 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G034082F01AtanDown * q11EdgeS001G034082F01AtanH0) = N3.frac (36600221591459260674994310238849166834298494363342495253110119179317429996445242980059377751770229383398726659688438893511211979791767) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (36828756891 : Int) * (6226510436459895252317212715344325838676436306187461804523995528198953313703162378184146530079788204287554684732107194855171281 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (229314639143655784918915731508150161668904157930824069871162395284010386671032626164041334586629738608475795340866925341473069062114047371 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G034082F01AtanDown * q11EdgeS001G034082F01AtanP6) = N3.frac (229314639143655784918915731508150161668904157930824069871162395284010386671032626164041334586629738608475795340866925341473069062114047371) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (229314639143655784918915731508150161668904157930824069871162395284010386671032626164041334586629738608475795340866925341473069062114047371 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (229314639143655784918915731508150161668904157930824069871162395284010386671032626164041334586629738608475795340866925341473069062114047371 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G034082F01AtanDown * q11EdgeS001G034082F01AtanP6) / (13 : Rat)) = N3.frac (229314639143655784918915731508150161668904157930824069871162395284010386671032626164041334586629738608475795340866925341473069062114047371) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((36600221591459260674994310238849166834298494363342495253110119179317429996445242980059377751770229383398726659688438893511211979791767 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (229314639143655784918915731508150161668904157930824069871162395284010386671032626164041334586629738608475795340866925341473069062114047371 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (575210387511915143308872721202229125932271768961455573303990374631798512383277378027036857020139907697447319852479062599052088659652459190903514376360646851061 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G034082F01AtanDown * q11EdgeS001G034082F01AtanH0) - ((q11EdgeS001G034082F01AtanDown * q11EdgeS001G034082F01AtanP6) / (13 : Rat))) = N3.frac (575210387511915143308872721202229125932271768961455573303990374631798512383277378027036857020139907697447319852479062599052088659652459190903514376360646851061) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((36600221591459260674994310238849166834298494363342495253110119179317429996445242980059377751770229383398726659688438893511211979791767 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (229314639143655784918915731508150161668904157930824069871162395284010386671032626164041334586629738608475795340866925341473069062114047371 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (575210387511915143485444993342844080319836882222731197789046576238533046184072422395724854756835029843759147484183961327578451072119991703837777554188463326731 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G034082F01AtanDown * q11EdgeS001G034082F01AtanH0) + ((q11EdgeS001G034082F01AtanDown * q11EdgeS001G034082F01AtanP6) / (13 : Rat))) = N3.frac (575210387511915143485444993342844080319836882222731197789046576238533046184072422395724854756835029843759147484183961327578451072119991703837777554188463326731) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((9207189223 : Int) * 1099511627776 - (36828756891 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS001G034082F01AtanUp - q11EdgeS001G034082F01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((575210387511915143485444993342844080319836882222731197789046576238533046184072422395724854756835029843759147484183961327578451072119991703837777554188463326731 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (575210387527539494979776534460908974454951679583002931493084756848583126766997407948517781685537161889591924799838895117841091219711708822112615422146445657611 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G034082F01AtanDown * q11EdgeS001G034082F01AtanH0) + ((q11EdgeS001G034082F01AtanDown * q11EdgeS001G034082F01AtanP6) / (13 : Rat))) + (q11EdgeS001G034082F01AtanUp - q11EdgeS001G034082F01AtanDown)) = N3.frac (575210387527539494979776534460908974454951679583002931493084756848583126766997407948517781685537161889591924799838895117841091219711708822112615422146445657611) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G034082F01AtanSeries.lo = N3.frac (575210387511915143308872721202229125932271768961455573303990374631798512383277378027036857020139907697447319852479062599052088659652459190903514376360646851061) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f9e5dccc5b5f1e6d
  have hBridge52 : q11EdgeS001G034082F01AtanSeries.hi = N3.frac (575210387527539494979776534460908974454951679583002931493084756848583126766997407948517781685537161889591924799838895117841091219711708822112615422146445657611) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bc441d73b15db85c
  have hInt53 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (575210387511915143308872721202229125932271768961455573303990374631798512383277378027036857020139907697447319852479062599052088659652459190903514376360646851061 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (575210387511915143308872721202229125932271768961455573303990374631798512383277378027036857020139907697447319852479062599052088659652459190903514376360646851061 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G034082F01AtanDown * q11EdgeS001G034082F01AtanH0) - ((q11EdgeS001G034082F01AtanDown * q11EdgeS001G034082F01AtanP6) / (13 : Rat))) = q11EdgeS001G034082F01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (575210387527539494979776534460908974454951679583002931493084756848583126766997407948517781685537161889591924799838895117841091219711708822112615422146445657611 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (575210387527539494979776534460908974454951679583002931493084756848583126766997407948517781685537161889591924799838895117841091219711708822112615422146445657611 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G034082F01AtanDown * q11EdgeS001G034082F01AtanH0) + ((q11EdgeS001G034082F01AtanDown * q11EdgeS001G034082F01AtanP6) / (13 : Rat))) + (q11EdgeS001G034082F01AtanUp - q11EdgeS001G034082F01AtanDown)) = q11EdgeS001G034082F01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_e9d4d9a09a1daf09 : q11EdgeS001G034082F01AtanShifted.lo = N3.frac (575210387511915143308872721202229125932271768961455573303990374631798512383277378027036857020139907697447319852479062599052088659652459190903514376360646851061) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G034082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_21d52c9acfd9dd0e : q11EdgeS001G034082F01AtanShifted.hi = N3.frac (575210387527539494979776534460908974454951679583002931493084756848583126766997407948517781685537161889591924799838895117841091219711708822112615422146445657611) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G034082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G034082F01AtanShifted_exact : atanS q11EdgeS001G034082F01AtanReduced = q11EdgeS001G034082F01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G034082F01AtanReduced q11EdgeS001G034082F01AtanRatio q11EdgeS001G034082F01AtanIndex q11EdgeS001G034082F01AtanSeries q11EdgeS001G034082F01AtanShifted
    q11EdgeS001G034082F01AtanIndex_exact q11EdgeS001G034082F01AtanRatio_exact q11EdgeS001G034082F01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G034082F01AtanSeries.lo = N3.frac (575210387511915143308872721202229125932271768961455573303990374631798512383277378027036857020139907697447319852479062599052088659652459190903514376360646851061) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f9e5dccc5b5f1e6d
  have hBridge5 : q11EdgeS001G034082F01AtanSeries.hi = N3.frac (575210387527539494979776534460908974454951679583002931493084756848583126766997407948517781685537161889591924799838895117841091219711708822112615422146445657611) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bc441d73b15db85c
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (575210387511915143308872721202229125932271768961455573303990374631798512383277378027036857020139907697447319852479062599052088659652459190903514376360646851061 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (575210387511915143308872721202229125932271768961455573303990374631798512383277378027036857020139907697447319852479062599052088659652459190903514376360646851061 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G034082F01AtanSeries.lo) = N3.frac (575210387511915143308872721202229125932271768961455573303990374631798512383277378027036857020139907697447319852479062599052088659652459190903514376360646851061) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (575210387527539494979776534460908974454951679583002931493084756848583126766997407948517781685537161889591924799838895117841091219711708822112615422146445657611 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (575210387527539494979776534460908974454951679583002931493084756848583126766997407948517781685537161889591924799838895117841091219711708822112615422146445657611 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G034082F01AtanSeries.hi) = N3.frac (575210387527539494979776534460908974454951679583002931493084756848583126766997407948517781685537161889591924799838895117841091219711708822112615422146445657611) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G034082F01AtanShifted.lo = N3.frac (575210387511915143308872721202229125932271768961455573303990374631798512383277378027036857020139907697447319852479062599052088659652459190903514376360646851061) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e9d4d9a09a1daf09
  have hBridge17 : q11EdgeS001G034082F01AtanShifted.hi = N3.frac (575210387527539494979776534460908974454951679583002931493084756848583126766997407948517781685537161889591924799838895117841091219711708822112615422146445657611) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_21d52c9acfd9dd0e
  have hInt18 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (575210387511915143308872721202229125932271768961455573303990374631798512383277378027036857020139907697447319852479062599052088659652459190903514376360646851061 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (575210387511915143308872721202229125932271768961455573303990374631798512383277378027036857020139907697447319852479062599052088659652459190903514376360646851061 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G034082F01AtanSeries.lo) = q11EdgeS001G034082F01AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (575210387527539494979776534460908974454951679583002931493084756848583126766997407948517781685537161889591924799838895117841091219711708822112615422146445657611 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (575210387527539494979776534460908974454951679583002931493084756848583126766997407948517781685537161889591924799838895117841091219711708822112615422146445657611 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G034082F01AtanSeries.hi) = q11EdgeS001G034082F01AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G034082F01AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_5f91d449806c3503 : q11EdgeS001G034082F01AtanPositive.lo = N3.frac (503725909836820146419981568038045458801349649019808900282541125823324868752714370153894542836048839013245071987102716249216790257181877639213093459369158057707658199586968673) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G034082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_56dad7a19906ebf5 : q11EdgeS001G034082F01AtanPositive.hi = N3.frac (503725909837118157279600700918848836002075031717296794165677459125056507152196491696911740135007816246069934132548278280732720865098617176784019933380240770114862494344670111) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G034082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G034082F01AtanPositive_exact : atanP q11EdgeS001G034082F01AtanMagnitude = q11EdgeS001G034082F01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G034082F01AtanMagnitude q11EdgeS001G034082F01AtanReduced q11EdgeS001G034082F01AtanShifted q11EdgeS001G034082F01AtanPositive
    q11EdgeS001G034082F01AtanReduced_exact q11EdgeS001G034082F01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G034082F01AtanMagnitude = N3.frac (782163360277779863429) (26198999190000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (26198999190000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26198999189999999999 rfl
  have hInt7 : (1 : Int) * 26198999190000000000 < (782163360277779863429 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 755964361087779863428 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G034082F01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G034082F01AtanShifted.lo = N3.frac (575210387511915143308872721202229125932271768961455573303990374631798512383277378027036857020139907697447319852479062599052088659652459190903514376360646851061) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e9d4d9a09a1daf09
  have hBridge24 : q11EdgeS001G034082F01AtanShifted.hi = N3.frac (575210387527539494979776534460908974454951679583002931493084756848583126766997407948517781685537161889591924799838895117841091219711708822112615422146445657611) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_21d52c9acfd9dd0e
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (575210387527539494979776534460908974454951679583002931493084756848583126766997407948517781685537161889591924799838895117841091219711708822112615422146445657611 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (503725909836820146419981568038045458801349649019808900282541125823324868752714370153894542836048839013245071987102716249216790257181877639213093459369158057707658199586968673 : Int) * 100000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G034082F01AtanShifted.hi) = N3.frac (503725909836820146419981568038045458801349649019808900282541125823324868752714370153894542836048839013245071987102716249216790257181877639213093459369158057707658199586968673) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (575210387511915143308872721202229125932271768961455573303990374631798512383277378027036857020139907697447319852479062599052088659652459190903514376360646851061 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (503725909837118157279600700918848836002075031717296794165677459125056507152196491696911740135007816246069934132548278280732720865098617176784019933380240770114862494344670111 : Int) * 200000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G034082F01AtanShifted.lo) = N3.frac (503725909837118157279600700918848836002075031717296794165677459125056507152196491696911740135007816246069934132548278280732720865098617176784019933380240770114862494344670111) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G034082F01AtanPositive.lo = N3.frac (503725909836820146419981568038045458801349649019808900282541125823324868752714370153894542836048839013245071987102716249216790257181877639213093459369158057707658199586968673) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5f91d449806c3503
  have hBridge46 : q11EdgeS001G034082F01AtanPositive.hi = N3.frac (503725909837118157279600700918848836002075031717296794165677459125056507152196491696911740135007816246069934132548278280732720865098617176784019933380240770114862494344670111) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_56dad7a19906ebf5
  have hInt47 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (503725909836820146419981568038045458801349649019808900282541125823324868752714370153894542836048839013245071987102716249216790257181877639213093459369158057707658199586968673 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (503725909836820146419981568038045458801349649019808900282541125823324868752714370153894542836048839013245071987102716249216790257181877639213093459369158057707658199586968673 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G034082F01AtanShifted.hi) = q11EdgeS001G034082F01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (503725909837118157279600700918848836002075031717296794165677459125056507152196491696911740135007816246069934132548278280732720865098617176784019933380240770114862494344670111 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (503725909837118157279600700918848836002075031717296794165677459125056507152196491696911740135007816246069934132548278280732720865098617176784019933380240770114862494344670111 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G034082F01AtanShifted.lo) = q11EdgeS001G034082F01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G034082F01AtanValue_exact : atanI q11EdgeS001G034082F01AtanArgument = q11EdgeS001G034082F01AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G034082F01AtanArgument q11EdgeS001G034082F01AtanMagnitude q11EdgeS001G034082F01AtanPositive q11EdgeS001G034082F01AtanValue
    q11EdgeS001G034082F01AtanMagnitude_exact q11EdgeS001G034082F01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G034082F01AtanArgument = N3.frac (782163360277779863429) (26198999190000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (26198999190000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26198999189999999999 rfl
  have hInt7 : (0 : Int) * 26198999190000000000 ≤ (782163360277779863429 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 782163360277779863429 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G034082F01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G034082F01AtanPositive.lo = N3.frac (503725909836820146419981568038045458801349649019808900282541125823324868752714370153894542836048839013245071987102716249216790257181877639213093459369158057707658199586968673) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5f91d449806c3503
  have hBridge10 : q11EdgeS001G034082F01AtanPositive.hi = N3.frac (503725909837118157279600700918848836002075031717296794165677459125056507152196491696911740135007816246069934132548278280732720865098617176784019933380240770114862494344670111) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_56dad7a19906ebf5
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1690293833394 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) ≤ (503725909836820146419981568038045458801349649019808900282541125823324868752714370153894542836048839013245071987102716249216790257181877639213093459369158057707658199586968673 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 78500480549639599226329205193669543014378452485039440213939536577409550002390439269352055991016381483285417578311985064535853340944810695966590379717195768901416527748661248 rfl
  have hInt13 : (503725909836820146419981568038045458801349649019808900282541125823324868752714370153894542836048839013245071987102716249216790257181877639213093459369158057707658199586968673 : Int) * 1099511627776 < ((1690293833394 : Int)+1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 249165919300764201961991083458773132122507416323871345213337929369013443017717483674463280250806624647518339502856778043486794039298317148671595231979341831098583472251338751 rfl
  have hBridge14 : (rdn q11EdgeS001G034082F01AtanPositive.lo) = N3.frac (1690293833394) 1099511627776 := root129_rdn_cert (1690293833394 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1690293833396 : Int)-1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) < (503725909837118157279600700918848836002075031717296794165677459125056507152196491696911740135007816246069934132548278280732720865098617176784019933380240770114862494344670111 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 78500486053993619203774365108918685552952573177311999501692366765001370154997924865272287260581691614135234564405497542508727193928559343666117751039123647319828135344603135 rfl
  have hInt17 : (503725909837118157279600700918848836002075031717296794165677459125056507152196491696911740135007816246069934132548278280732720865098617176784019933380240770114862494344670111 : Int) * 1099511627776 ≤ (1690293833396 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 249165913796410181984545923543523989583933295631598785925585099181421622865109998078543048981241314516668522516763265565513920186314568500972067860657413952680171864655396864 rfl
  have hBridge18 : (rup q11EdgeS001G034082F01AtanPositive.hi) = N3.frac (1690293833396) 1099511627776 := root129_rup_cert (1690293833396 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G034082F01AtanValue.lo = N3.frac (845146916697) (549755813888) := rfl
  have hBridge20 : q11EdgeS001G034082F01AtanValue.hi = N3.frac (422573458349) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1690293833394 : Int) * 549755813888 = (845146916697 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G034082F01AtanPositive.lo) = q11EdgeS001G034082F01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1690293833396 : Int) * 274877906944 = (422573458349 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G034082F01AtanPositive.hi) = q11EdgeS001G034082F01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G034082F01 : EV := ⟨⟨((442025655095 : Rat) / 274877906944), ((442025655097 : Rat) / 274877906944)⟩, ⟨((1496479379577 : Rat) / 1099511627776), ((2992958759157 : Rat) / 2199023255552)⟩, ⟨((845146916697 : Rat) / 549755813888), ((422573458349 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS001G034082F01AtU_exact : edge q11EdgeS001G034082F01U q11EdgeS001G034082Y = q11EdgeS001G034082F01 := by
  refine q11Edge082_exact q11EdgeS001G034082F01U q11EdgeS001G034082Y q11EdgeS001G034082F01LogArgument q11EdgeS001G034082F01AtanArgument q11EdgeS001G034082F01LogValue q11EdgeS001G034082F01AtanValue q11EdgeS001G034082F01
    q11EdgeS001G034082F01LogArgument_exact q11EdgeS001G034082F01AtanArgument_exact q11EdgeS001G034082F01LogValue_exact q11EdgeS001G034082F01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G034082F01U = N3.frac (782163360277779863429) (200654437900266605000) := rfl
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
  have hInt18 : (0 : Int) * 200654437900266605000 ≤ (782163360277779863429 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 782163360277779863429 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G034082F01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (40130887580053321 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40130887580053320 rfl
  have hInt22 : (0 : Int) * 40130887580053321 ≤ (5239799838000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5239799838000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G034082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G034082F01LogValue.lo = N3.frac (1496479379577) (549755813888) := rfl
  have hBridge25 : q11EdgeS001G034082F01LogValue.hi = N3.frac (2992958759157) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1496479379577 : Int) * (1099511627776 : Int) = (1496479379577 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G034082F01LogValue.lo) = N3.frac (1496479379577) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (2992958759157 : Int) * (2199023255552 : Int) = (2992958759157 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G034082F01LogValue.hi) = N3.frac (2992958759157) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G034082F01AtanValue.lo = N3.frac (845146916697) (549755813888) := rfl
  have hBridge37 : q11EdgeS001G034082F01AtanValue.hi = N3.frac (422573458349) (274877906944) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1496479379577 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (396967751801 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G034082F01LogValue.lo) - (1 : Rat)) = N3.frac (396967751801) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (200654437900266605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (220621887636200442407923220480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (782163360277779863429 : Int) * (396967751801 : Int) * (220621887636200442407923220480000 : Int) = (310493630670585859240998948785629 : Int) * 200654437900266605000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS001G034082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G034082F01LogValue.lo) - (1 : Rat))) = N3.frac (310493630670585859240998948785629) (220621887636200442407923220480000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (40130887580053321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (172360849715781595631190016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (5239799838000000 : Int) * (845146916697 : Int) * (172360849715781595631190016 : Int) = (34596880290587031992859375 : Int) * 40130887580053321 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS001G034082Y * q11EdgeS001G034082F01AtanValue.lo) = N3.frac (34596880290587031992859375) (172360849715781595631190016) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (220621887636200442407923220480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (172360849715781595631190016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (220621887636200442407923220480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((310493630670585859240998948785629 : Int) * 172360849715781595631190016 + (34596880290587031992859375 : Int) * 220621887636200442407923220480000) * (220621887636200442407923220480000 : Int) = (354777637442537260191858948785629 : Int) * 220621887636200442407923220480000 * 172360849715781595631190016 := rfl
  have hBridge57 : ((q11EdgeS001G034082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G034082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS001G034082Y * q11EdgeS001G034082F01AtanValue.lo)) = N3.frac (354777637442537260191858948785629) (220621887636200442407923220480000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((2992958759157 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (793935503605 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G034082F01LogValue.hi) - (1 : Rat)) = N3.frac (793935503605) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (200654437900266605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (88248755054480176963169288192000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (782163360277779863429 : Int) * (793935503605 : Int) * (88248755054480176963169288192000 : Int) = (124197452268703641712566247432309 : Int) * 200654437900266605000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS001G034082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G034082F01LogValue.hi) - (1 : Rat))) = N3.frac (124197452268703641712566247432309) (88248755054480176963169288192000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (40130887580053321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (86180424857890797815595008 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (5239799838000000 : Int) * (422573458349 : Int) * (86180424857890797815595008 : Int) = (17298440145313983964546875 : Int) * 40130887580053321 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS001G034082Y * q11EdgeS001G034082F01AtanValue.hi) = N3.frac (17298440145313983964546875) (86180424857890797815595008) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (88248755054480176963169288192000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (86180424857890797815595008 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (88248755054480176963169288192000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((124197452268703641712566247432309 : Int) * 86180424857890797815595008 + (17298440145313983964546875 : Int) * 88248755054480176963169288192000) * (88248755054480176963169288192000 : Int) = (141911054977505161292262247432309 : Int) * 88248755054480176963169288192000 * 86180424857890797815595008 := rfl
  have hBridge77 : ((q11EdgeS001G034082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G034082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS001G034082Y * q11EdgeS001G034082F01AtanValue.hi)) = N3.frac (141911054977505161292262247432309) (88248755054480176963169288192000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (220621887636200442407923220480000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (1768102620380 : Int) * 220621887636200442407923220480000 ≤ (354777637442537260191858948785629 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 219782248717755838142678883631104 rfl
  have hInt80 : (354777637442537260191858948785629 : Int) * 1099511627776 < ((1768102620380 : Int)+1) * 220621887636200442407923220480000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 839638918444604265244336848895 rfl
  have hBridge81 : (rdn ((q11EdgeS001G034082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G034082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS001G034082Y * q11EdgeS001G034082F01AtanValue.lo))) = N3.frac (1768102620380) 1099511627776 := root129_rdn_cert (1768102620380 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (88248755054480176963169288192000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((1768102620388 : Int)-1) * 88248755054480176963169288192000 < (141911054977505161292262247432309 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9215123169600907213367393910783 rfl
  have hInt84 : (141911054977505161292262247432309 : Int) * 1099511627776 ≤ (1768102620388 : Int) * 88248755054480176963169288192000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 79033631884879269749801894281216 rfl
  have hBridge85 : (rup ((q11EdgeS001G034082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G034082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS001G034082Y * q11EdgeS001G034082F01AtanValue.hi))) = N3.frac (1768102620388) 1099511627776 := root129_rup_cert (1768102620388 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G034082F01.g.lo = N3.frac (442025655095) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1768102620380 : Int) * 274877906944 = (442025655095 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G034082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G034082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS001G034082Y * q11EdgeS001G034082F01AtanValue.lo))) = q11EdgeS001G034082F01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G034082F01.g.hi = N3.frac (442025655097) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1768102620388 : Int) * 274877906944 = (442025655097 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G034082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G034082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS001G034082Y * q11EdgeS001G034082F01AtanValue.hi))) = q11EdgeS001G034082F01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G034082F01.l.lo = N3.frac (1496479379577) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1496479379577 : Int) * 1099511627776 = (1496479379577 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G034082F01LogValue.lo) = q11EdgeS001G034082F01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G034082F01.l.hi = N3.frac (2992958759157) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (2992958759157 : Int) * 2199023255552 = (2992958759157 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G034082F01LogValue.hi) = q11EdgeS001G034082F01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G034082F01.a.lo = N3.frac (845146916697) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (845146916697 : Int) * 549755813888 = (845146916697 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS001G034082F01AtanValue.lo = q11EdgeS001G034082F01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G034082F01.a.hi = N3.frac (422573458349) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (422573458349 : Int) * 274877906944 = (422573458349 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS001G034082F01AtanValue.hi = q11EdgeS001G034082F01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G034082F01_exact : edge (q11EdgeS001G034082X + frequencyEdge 1) q11EdgeS001G034082Y = q11EdgeS001G034082F01 := by
  rw [q11EdgeS001G034082F01U_exact]
  exact q11EdgeS001G034082F01AtU_exact

end Li2Lean.P0.Q11Data
end
