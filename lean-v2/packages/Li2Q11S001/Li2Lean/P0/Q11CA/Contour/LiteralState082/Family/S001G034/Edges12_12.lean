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
def q11EdgeS001G034082F03U : Rat := ((1183472236078313073429 : Rat) / 200654437900266605000)
def q11EdgeS001G034082F03LogArgument : Rat := ((1401292921126760012900334571957895945818041 : Rat) / 40262203449071947362832730078226025000000)
def q11EdgeS001G034082F03AtanArgument : Rat := ((394490745359437691143 : Rat) / 8732999730000000000)
theorem q11EdgeS001G034082F03U_exact : q11EdgeS001G034082X + frequencyEdge 3 = q11EdgeS001G034082F03U := by
  have hBridge1 : q11EdgeS001G034082X = N3.frac (481181703427379955929) (200654437900266605000) := rfl
  have hBridge2 : frequencyEdge 3 = N3.frac (7) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200654437900266605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (200654437900266605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((481181703427379955929 : Int) * 2 + (7 : Int) * 200654437900266605000) * (200654437900266605000 : Int) = (1183472236078313073429 : Int) * 200654437900266605000 * 2 := rfl
  have hBridge7 : (q11EdgeS001G034082X + frequencyEdge 3) = N3.frac (1183472236078313073429) (200654437900266605000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G034082F03U = N3.frac (1183472236078313073429) (200654437900266605000) := rfl
  have hInt9 : (200654437900266605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (200654437900266605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1183472236078313073429 : Int) * 200654437900266605000 = (1183472236078313073429 : Int) * 200654437900266605000 := rfl
  have hBridge12 : (q11EdgeS001G034082X + frequencyEdge 3) = q11EdgeS001G034082F03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G034082F03LogArgument_exact : q11EdgeS001G034082F03U ^ 2 + q11EdgeS001G034082Y ^ 2 = q11EdgeS001G034082F03LogArgument := by
  have hBridge1 : q11EdgeS001G034082F03U = N3.frac (1183472236078313073429) (200654437900266605000) := rfl
  have hInt2 : (200654437900266605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (200654437900266605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (40262203449071947362832730078226025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1183472236078313073429 : Int) * (1183472236078313073429 : Int) * (40262203449071947362832730078226025000000 : Int) = (1400606533568202392244234571957895945818041 : Int) * 200654437900266605000 * 200654437900266605000 := rfl
  have hBridge6 : (q11EdgeS001G034082F03U * q11EdgeS001G034082F03U) = N3.frac (1400606533568202392244234571957895945818041) (40262203449071947362832730078226025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G034082F03U ^ 2) = (q11EdgeS001G034082F03U * q11EdgeS001G034082F03U) := pow_two q11EdgeS001G034082F03U
  have hBridge8 : (q11EdgeS001G034082F03U ^ 2) = N3.frac (1400606533568202392244234571957895945818041) (40262203449071947362832730078226025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((1400606533568202392244234571957895945818041 : Int) * 1610488137962877894513309203129041 + (27455502342304826244000000000000 : Int) * 40262203449071947362832730078226025000000) * (40262203449071947362832730078226025000000 : Int) = (1401292921126760012900334571957895945818041 : Int) * 40262203449071947362832730078226025000000 * 1610488137962877894513309203129041 := rfl
  have hBridge21 : ((q11EdgeS001G034082F03U ^ 2) + (q11EdgeS001G034082Y ^ 2)) = N3.frac (1401292921126760012900334571957895945818041) (40262203449071947362832730078226025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G034082F03LogArgument = N3.frac (1401292921126760012900334571957895945818041) (40262203449071947362832730078226025000000) := rfl
  have hInt23 : (40262203449071947362832730078226025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (40262203449071947362832730078226025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1401292921126760012900334571957895945818041 : Int) * 40262203449071947362832730078226025000000 = (1401292921126760012900334571957895945818041 : Int) * 40262203449071947362832730078226025000000 := rfl
  have hBridge26 : ((q11EdgeS001G034082F03U ^ 2) + (q11EdgeS001G034082Y ^ 2)) = q11EdgeS001G034082F03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G034082F03AtanArgument_exact : q11EdgeS001G034082F03U / q11EdgeS001G034082Y = q11EdgeS001G034082F03AtanArgument := by
  have hBridge1 : q11EdgeS001G034082F03U = N3.frac (1183472236078313073429) (200654437900266605000) := rfl
  have hBridge2 : q11EdgeS001G034082Y = N3.frac (5239799838000000) (40130887580053321) := rfl
  have hInt3 : (200654437900266605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (40130887580053321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8732999730000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5239799838000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1183472236078313073429 : Int) * 40130887580053321 * (8732999730000000000 : Int) = (394490745359437691143 : Int) * 200654437900266605000 * (5239799838000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G034082F03U / q11EdgeS001G034082Y) = N3.frac (394490745359437691143) (8732999730000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G034082F03AtanArgument = N3.frac (394490745359437691143) (8732999730000000000) := rfl
  have hInt10 : (8732999730000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (8732999730000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (394490745359437691143 : Int) * 8732999730000000000 = (394490745359437691143 : Int) * 8732999730000000000 := rfl
  have hBridge13 : (q11EdgeS001G034082F03U / q11EdgeS001G034082Y) = q11EdgeS001G034082F03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G034082F03LogK : Int := 5
def q11EdgeS001G034082F03LogDown : Rat := ((1195862472051 : Rat) / 1099511627776)
def q11EdgeS001G034082F03LogUp : Rat := ((298965618013 : Rat) / 274877906944)
def q11EdgeS001G034082F03LogY : Rat := ((96350844275 : Rat) / 2295374099827)
theorem q11EdgeS001G034082F03LogK_exact : logRed q11EdgeS001G034082F03LogArgument = q11EdgeS001G034082F03LogK := by
  have hBridge1 : q11EdgeS001G034082F03LogArgument = N3.frac (1401292921126760012900334571957895945818041) (40262203449071947362832730078226025000000) := rfl
  have hInt2 : (40262203449071947362832730078226025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (3938089703492590893698119715401726319561 : Int) * 1401292921126760012900334571957895945818041 + (-137061977525563112880340734739455832570493 : Int) * 40262203449071947362832730078226025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G034082F03LogArgument.num = (1401292921126760012900334571957895945818041 : Int) ∧ q11EdgeS001G034082F03LogArgument.den = (40262203449071947362832730078226025000000 : Nat) := N3.canonical hInt2 (3938089703492590893698119715401726319561) (-137061977525563112880340734739455832570493) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 140 ≤ 1401292921126760012900334571957895945818041 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (1401292921126760012900334571957895945818041 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 1401292921126760012900334571957895945818041 = 140 := N3.log2 hInt5 hInt6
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
  have hInt21 : (1401292921126760012900334571957895945818041 : Int) * 1 * (2576781020740604631221294725006465600000000 : Int) = (1401292921126760012900334571957895945818041 : Int) * 40262203449071947362832730078226025000000 * (64 : Int) := rfl
  have hBridge22 : (q11EdgeS001G034082F03LogArgument / pow2z (6 : Int)) = N3.frac (1401292921126760012900334571957895945818041) (2576781020740604631221294725006465600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt41 : (1401292921126760012900334571957895945818041 : Int) * 3 ≤ (4 : Int) * 2576781020740604631221294725006465600000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6103245319582138486184175184152174562545877 rfl
  have hBridge42 : (q11EdgeS001G034082F03LogArgument / pow2z (6 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (2576781020740604631221294725006465600000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2576781020740604631221294725006465599999999 rfl
  have hInt44 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt45 : (1401292921126760012900334571957895945818041 : Int) * 3 < (2 : Int) * 2576781020740604631221294725006465600000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 949683278100929223741585734139243362545876 rfl
  have hBridge46 : (q11EdgeS001G034082F03LogArgument / pow2z (6 : Int)) < ((2 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge38] using N3.lt hInt43 hInt44 hInt45
  have hInt47 : (140 : Int) - 134 = 6 := rfl
  have he : (Nat.log2 q11EdgeS001G034082F03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G034082F03LogArgument.den : Int) = 6 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1401292921126760012900334571957895945818041 : Int) - (Nat.log2 40262203449071947362832730078226025000000 : Int)) = 6
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_lower q11EdgeS001G034082F03LogArgument 6 he hBridge42 hBridge46
theorem q11EdgeS001G034082F03LogDown_exact : rdn (q11EdgeS001G034082F03LogArgument / pow2z q11EdgeS001G034082F03LogK) = q11EdgeS001G034082F03LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G034082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS001G034082F03LogK]
  have hBridge8 : pow2z q11EdgeS001G034082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G034082F03LogArgument = N3.frac (1401292921126760012900334571957895945818041) (40262203449071947362832730078226025000000) := rfl
  have hInt10 : (40262203449071947362832730078226025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1288390510370302315610647362503232800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1401292921126760012900334571957895945818041 : Int) * 1 * (1288390510370302315610647362503232800000000 : Int) = (1401292921126760012900334571957895945818041 : Int) * 40262203449071947362832730078226025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS001G034082F03LogArgument / pow2z q11EdgeS001G034082F03LogK) = N3.frac (1401292921126760012900334571957895945818041) (1288390510370302315610647362503232800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1288390510370302315610647362503232800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1195862472051 : Int) * 1288390510370302315610647362503232800000000 ≤ (1401292921126760012900334571957895945818041 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 590603254595261528895275035278887017506816 rfl
  have hInt18 : (1401292921126760012900334571957895945818041 : Int) * 1099511627776 < ((1195862472051 : Int)+1) * 1288390510370302315610647362503232800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 697787255775040786715372327224345782493183 rfl
  have hBridge19 : (rdn (q11EdgeS001G034082F03LogArgument / pow2z q11EdgeS001G034082F03LogK)) = N3.frac (1195862472051) 1099511627776 := root129_rdn_cert (1195862472051 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G034082F03LogDown = N3.frac (1195862472051) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1195862472051 : Int) * 1099511627776 = (1195862472051 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G034082F03LogArgument / pow2z q11EdgeS001G034082F03LogK)) = q11EdgeS001G034082F03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G034082F03LogUp_exact : rup (q11EdgeS001G034082F03LogArgument / pow2z q11EdgeS001G034082F03LogK) = q11EdgeS001G034082F03LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G034082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS001G034082F03LogK]
  have hBridge8 : pow2z q11EdgeS001G034082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G034082F03LogArgument = N3.frac (1401292921126760012900334571957895945818041) (40262203449071947362832730078226025000000) := rfl
  have hInt10 : (40262203449071947362832730078226025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1288390510370302315610647362503232800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1401292921126760012900334571957895945818041 : Int) * 1 * (1288390510370302315610647362503232800000000 : Int) = (1401292921126760012900334571957895945818041 : Int) * 40262203449071947362832730078226025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS001G034082F03LogArgument / pow2z q11EdgeS001G034082F03LogK) = N3.frac (1401292921126760012900334571957895945818041) (1288390510370302315610647362503232800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1288390510370302315610647362503232800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1195862472052 : Int)-1) * 1288390510370302315610647362503232800000000 < (1401292921126760012900334571957895945818041 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 590603254595261528895275035278887017506815 rfl
  have hInt18 : (1401292921126760012900334571957895945818041 : Int) * 1099511627776 ≤ (1195862472052 : Int) * 1288390510370302315610647362503232800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 697787255775040786715372327224345782493184 rfl
  have hBridge19 : (rup (q11EdgeS001G034082F03LogArgument / pow2z q11EdgeS001G034082F03LogK)) = N3.frac (1195862472052) 1099511627776 := root129_rup_cert (1195862472052 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G034082F03LogUp = N3.frac (298965618013) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1195862472052 : Int) * 274877906944 = (298965618013 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G034082F03LogArgument / pow2z q11EdgeS001G034082F03LogK)) = q11EdgeS001G034082F03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G034082F03LogY_exact : logCoordinate q11EdgeS001G034082F03LogDown = q11EdgeS001G034082F03LogY := by
  have hBridge1 : q11EdgeS001G034082F03LogDown = N3.frac (1195862472051) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1195862472051 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (96350844275 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS001G034082F03LogDown - (1 : Rat)) = N3.frac (96350844275) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1195862472051 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2295374099827 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS001G034082F03LogDown + (1 : Rat)) = N3.frac (2295374099827) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2295374099827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2295374099827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (96350844275 : Int) * 1099511627776 * (2295374099827 : Int) = (96350844275 : Int) * 1099511627776 * (2295374099827 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G034082F03LogDown - (1 : Rat)) / (q11EdgeS001G034082F03LogDown + (1 : Rat))) = N3.frac (96350844275) (2295374099827) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G034082F03LogDown = ((q11EdgeS001G034082F03LogDown - (1 : Rat)) / (q11EdgeS001G034082F03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G034082F03LogDown = N3.frac (96350844275) (2295374099827) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G034082F03LogY = N3.frac (96350844275) (2295374099827) := rfl
  have hInt23 : (2295374099827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2295374099827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (96350844275 : Int) * 2295374099827 = (96350844275 : Int) * 2295374099827 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G034082F03LogDown = q11EdgeS001G034082F03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G034082F03LogH0 : Rat := ((402184411239405532230895867677954483892797962264277591144504240012772745040570664280402043120353166258229592740195248305639876 : Rat) / 401948084820590385140132394279340068963308217563672222760193157582034131391854722562010110971786147763572853351827541977144251)
def q11EdgeS001G034082F03LogH1 : Rat := ((25456648436940151182372760636201034605881468342639040546171122886059732488363082649418472385192197473 : Rat) / 76289191068006631668475279383336797549958307195187762914078087073813639500968590020702818715914676419)
def q11EdgeS001G034082F03LogH2 : Rat := ((14497831568510501350529616166668866884328896427332185451168392354059163979936 : Rat) / 72397915223412486804717286994247500528950553319152746837385023817618738384055)
def q11EdgeS001G034082F03LogH3 : Rat := ((2751976529227495634474653507336037046049806035326559 : Rat) / 19237433973139457411583188073430517764507007622913413)
def q11EdgeS001G034082F03LogH4 : Rat := ((58039716206455263878209844 : Rat) / 521605483557504445581562971)
def q11EdgeS001G034082F03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G034082F03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G034082F03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G034082F03LogP1 : Rat := ((9283485192505300275625 : Rat) / 5268742258156610561429929)
def q11EdgeS001G034082F03LogP2 : Rat := ((86183097319465172116811740458546700969140625 : Rat) / 27759644982885219930134470524430761564945176945041)
def q11EdgeS001G034082F03LogP3 : Rat := ((800079507809498161535895036946878625437408653039766212431884765625 : Rat) / 146258414592752498595388458574237374805960713776066155227040452156805532089)
def q11EdgeS001G034082F03LogP4 : Rat := ((7427526263576404935387759312979659145369825081264279148820082391557471798608551025390625 : Rat) / 770597889575824562307831104882189874242003102981694574889677647210238782838066565865685037534491681)
def q11EdgeS001G034082F03LogP5 : Rat := ((68953330084855775246465064172204804170347928911721056672746477431609463285329289321655348527736759185791015625 : Rat) / 4060081664854448334748812063427677464275840581451234573335284420020546781735906288505152636078647957207806599513409514920649)
def q11EdgeS001G034082F03LogP6 : Rat := ((640127218816688829653377801458404886739833243551057062787275269436363685608362232146906360897961022067681692735352575778961181640625 : Rat) / 21391523839185477029553011921021315952271604812188105359548504932226658420191315016604455839458824164083783982724058571645397377762103349714408703921)
theorem q11EdgeS001G034082F03LogH6_exact : hsum (q11EdgeS001G034082F03LogY ^ 2) 6 0 = q11EdgeS001G034082F03LogH6 := by
  have hBridge1 : q11EdgeS001G034082F03LogY = N3.frac (96350844275) (2295374099827) := rfl
  have hInt2 : (2295374099827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2295374099827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5268742258156610561429929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (96350844275 : Int) * (96350844275 : Int) * (5268742258156610561429929 : Int) = (9283485192505300275625 : Int) * 2295374099827 * 2295374099827 := rfl
  have hBridge6 : (q11EdgeS001G034082F03LogY * q11EdgeS001G034082F03LogY) = N3.frac (9283485192505300275625) (5268742258156610561429929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G034082F03LogY ^ 2) = (q11EdgeS001G034082F03LogY * q11EdgeS001G034082F03LogY) := pow_two q11EdgeS001G034082F03LogY
  have hBridge8 : (q11EdgeS001G034082F03LogY ^ 2) = N3.frac (9283485192505300275625) (5268742258156610561429929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G034082F03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G034082F03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G034082F03LogH5_exact : hsum (q11EdgeS001G034082F03LogY ^ 2) 5 1 = q11EdgeS001G034082F03LogH5 := by
  have hBridge1 : q11EdgeS001G034082F03LogY = N3.frac (96350844275) (2295374099827) := rfl
  have hInt2 : (2295374099827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2295374099827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5268742258156610561429929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (96350844275 : Int) * (96350844275 : Int) * (5268742258156610561429929 : Int) = (9283485192505300275625 : Int) * 2295374099827 * 2295374099827 := rfl
  have hBridge6 : (q11EdgeS001G034082F03LogY * q11EdgeS001G034082F03LogY) = N3.frac (9283485192505300275625) (5268742258156610561429929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G034082F03LogY ^ 2) = (q11EdgeS001G034082F03LogY * q11EdgeS001G034082F03LogY) := pow_two q11EdgeS001G034082F03LogY
  have hBridge8 : (q11EdgeS001G034082F03LogY ^ 2) = N3.frac (9283485192505300275625) (5268742258156610561429929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G034082F03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G034082F03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5268742258156610561429929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9283485192505300275625 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5268742258156610561429929 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G034082F03LogY ^ 2) * q11EdgeS001G034082F03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G034082F03LogY ^ 2) * q11EdgeS001G034082F03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G034082F03LogY ^ 2) * q11EdgeS001G034082F03LogH6)) = q11EdgeS001G034082F03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G034082F03LogY ^ 2) 5 0 q11EdgeS001G034082F03LogH6 q11EdgeS001G034082F03LogH5 q11EdgeS001G034082F03LogH6_exact hBridge32
theorem q11EdgeS001G034082F03LogH4_exact : hsum (q11EdgeS001G034082F03LogY ^ 2) 4 2 = q11EdgeS001G034082F03LogH4 := by
  have hBridge1 : q11EdgeS001G034082F03LogY = N3.frac (96350844275) (2295374099827) := rfl
  have hInt2 : (2295374099827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2295374099827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5268742258156610561429929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (96350844275 : Int) * (96350844275 : Int) * (5268742258156610561429929 : Int) = (9283485192505300275625 : Int) * 2295374099827 * 2295374099827 := rfl
  have hBridge6 : (q11EdgeS001G034082F03LogY * q11EdgeS001G034082F03LogY) = N3.frac (9283485192505300275625) (5268742258156610561429929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G034082F03LogY ^ 2) = (q11EdgeS001G034082F03LogY * q11EdgeS001G034082F03LogY) := pow_two q11EdgeS001G034082F03LogY
  have hBridge8 : (q11EdgeS001G034082F03LogY ^ 2) = N3.frac (9283485192505300275625) (5268742258156610561429929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G034082F03LogH4 = N3.frac (58039716206455263878209844) (521605483557504445581562971) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G034082F03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5268742258156610561429929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (57956164839722716175729219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9283485192505300275625 : Int) * (1 : Int) * (57956164839722716175729219 : Int) = (9283485192505300275625 : Int) * 5268742258156610561429929 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G034082F03LogY ^ 2) * q11EdgeS001G034082F03LogH5) = N3.frac (9283485192505300275625) (57956164839722716175729219) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (57956164839722716175729219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (521605483557504445581562971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 57956164839722716175729219 + (9283485192505300275625 : Int) * 9) * (521605483557504445581562971 : Int) = (58039716206455263878209844 : Int) * 9 * 57956164839722716175729219 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G034082F03LogY ^ 2) * q11EdgeS001G034082F03LogH5)) = N3.frac (58039716206455263878209844) (521605483557504445581562971) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (521605483557504445581562971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (521605483557504445581562971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (58039716206455263878209844 : Int) * 521605483557504445581562971 = (58039716206455263878209844 : Int) * 521605483557504445581562971 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G034082F03LogY ^ 2) * q11EdgeS001G034082F03LogH5)) = q11EdgeS001G034082F03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G034082F03LogY ^ 2) 4 1 q11EdgeS001G034082F03LogH5 q11EdgeS001G034082F03LogH4 q11EdgeS001G034082F03LogH5_exact hBridge32
theorem q11EdgeS001G034082F03LogH3_exact : hsum (q11EdgeS001G034082F03LogY ^ 2) 3 3 = q11EdgeS001G034082F03LogH3 := by
  have hBridge1 : q11EdgeS001G034082F03LogY = N3.frac (96350844275) (2295374099827) := rfl
  have hInt2 : (2295374099827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2295374099827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5268742258156610561429929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (96350844275 : Int) * (96350844275 : Int) * (5268742258156610561429929 : Int) = (9283485192505300275625 : Int) * 2295374099827 * 2295374099827 := rfl
  have hBridge6 : (q11EdgeS001G034082F03LogY * q11EdgeS001G034082F03LogY) = N3.frac (9283485192505300275625) (5268742258156610561429929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G034082F03LogY ^ 2) = (q11EdgeS001G034082F03LogY * q11EdgeS001G034082F03LogY) := pow_two q11EdgeS001G034082F03LogY
  have hBridge8 : (q11EdgeS001G034082F03LogY ^ 2) = N3.frac (9283485192505300275625) (5268742258156610561429929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G034082F03LogH3 = N3.frac (2751976529227495634474653507336037046049806035326559) (19237433973139457411583188073430517764507007622913413) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G034082F03LogH4 = N3.frac (58039716206455263878209844) (521605483557504445581562971) := rfl
  have hInt19 : (5268742258156610561429929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (521605483557504445581562971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2748204853305636773083312581918645394929572517559059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9283485192505300275625 : Int) * (58039716206455263878209844 : Int) * (2748204853305636773083312581918645394929572517559059 : Int) = (538810845979837341620132202484521588604788252500 : Int) * 5268742258156610561429929 * 521605483557504445581562971 := rfl
  have hBridge23 : ((q11EdgeS001G034082F03LogY ^ 2) * q11EdgeS001G034082F03LogH4) = N3.frac (538810845979837341620132202484521588604788252500) (2748204853305636773083312581918645394929572517559059) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2748204853305636773083312581918645394929572517559059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (19237433973139457411583188073430517764507007622913413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2748204853305636773083312581918645394929572517559059 + (538810845979837341620132202484521588604788252500 : Int) * 7) * (19237433973139457411583188073430517764507007622913413 : Int) = (2751976529227495634474653507336037046049806035326559 : Int) * 7 * 2748204853305636773083312581918645394929572517559059 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G034082F03LogY ^ 2) * q11EdgeS001G034082F03LogH4)) = N3.frac (2751976529227495634474653507336037046049806035326559) (19237433973139457411583188073430517764507007622913413) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (19237433973139457411583188073430517764507007622913413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (19237433973139457411583188073430517764507007622913413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2751976529227495634474653507336037046049806035326559 : Int) * 19237433973139457411583188073430517764507007622913413 = (2751976529227495634474653507336037046049806035326559 : Int) * 19237433973139457411583188073430517764507007622913413 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G034082F03LogY ^ 2) * q11EdgeS001G034082F03LogH4)) = q11EdgeS001G034082F03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G034082F03LogY ^ 2) 3 2 q11EdgeS001G034082F03LogH4 q11EdgeS001G034082F03LogH3 q11EdgeS001G034082F03LogH4_exact hBridge32
theorem q11EdgeS001G034082F03LogH2_exact : hsum (q11EdgeS001G034082F03LogY ^ 2) 2 4 = q11EdgeS001G034082F03LogH2 := by
  have hBridge1 : q11EdgeS001G034082F03LogY = N3.frac (96350844275) (2295374099827) := rfl
  have hInt2 : (2295374099827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2295374099827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5268742258156610561429929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (96350844275 : Int) * (96350844275 : Int) * (5268742258156610561429929 : Int) = (9283485192505300275625 : Int) * 2295374099827 * 2295374099827 := rfl
  have hBridge6 : (q11EdgeS001G034082F03LogY * q11EdgeS001G034082F03LogY) = N3.frac (9283485192505300275625) (5268742258156610561429929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G034082F03LogY ^ 2) = (q11EdgeS001G034082F03LogY * q11EdgeS001G034082F03LogY) := pow_two q11EdgeS001G034082F03LogY
  have hBridge8 : (q11EdgeS001G034082F03LogY ^ 2) = N3.frac (9283485192505300275625) (5268742258156610561429929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G034082F03LogH2 = N3.frac (14497831568510501350529616166668866884328896427332185451168392354059163979936) (72397915223412486804717286994247500528950553319152746837385023817618738384055) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G034082F03LogH3 = N3.frac (2751976529227495634474653507336037046049806035326559) (19237433973139457411583188073430517764507007622913413) := rfl
  have hInt19 : (5268742258156610561429929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (19237433973139457411583188073430517764507007622913413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (14479583044682497360943457398849500105790110663830549367477004763523747676811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9283485192505300275625 : Int) * (2751976529227495634474653507336037046049806035326559 : Int) * (14479583044682497360943457398849500105790110663830549367477004763523747676811 : Int) = (3649704765600797917231753563873355707757152700327216738277518107083260625 : Int) * 5268742258156610561429929 * 19237433973139457411583188073430517764507007622913413 := rfl
  have hBridge23 : ((q11EdgeS001G034082F03LogY ^ 2) * q11EdgeS001G034082F03LogH3) = N3.frac (3649704765600797917231753563873355707757152700327216738277518107083260625) (14479583044682497360943457398849500105790110663830549367477004763523747676811) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (14479583044682497360943457398849500105790110663830549367477004763523747676811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (72397915223412486804717286994247500528950553319152746837385023817618738384055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 14479583044682497360943457398849500105790110663830549367477004763523747676811 + (3649704765600797917231753563873355707757152700327216738277518107083260625 : Int) * 5) * (72397915223412486804717286994247500528950553319152746837385023817618738384055 : Int) = (14497831568510501350529616166668866884328896427332185451168392354059163979936 : Int) * 5 * 14479583044682497360943457398849500105790110663830549367477004763523747676811 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G034082F03LogY ^ 2) * q11EdgeS001G034082F03LogH3)) = N3.frac (14497831568510501350529616166668866884328896427332185451168392354059163979936) (72397915223412486804717286994247500528950553319152746837385023817618738384055) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (72397915223412486804717286994247500528950553319152746837385023817618738384055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (72397915223412486804717286994247500528950553319152746837385023817618738384055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (14497831568510501350529616166668866884328896427332185451168392354059163979936 : Int) * 72397915223412486804717286994247500528950553319152746837385023817618738384055 = (14497831568510501350529616166668866884328896427332185451168392354059163979936 : Int) * 72397915223412486804717286994247500528950553319152746837385023817618738384055 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G034082F03LogY ^ 2) * q11EdgeS001G034082F03LogH3)) = q11EdgeS001G034082F03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G034082F03LogY ^ 2) 2 3 q11EdgeS001G034082F03LogH3 q11EdgeS001G034082F03LogH2 q11EdgeS001G034082F03LogH3_exact hBridge32
theorem q11EdgeS001G034082F03LogH1_exact : hsum (q11EdgeS001G034082F03LogY ^ 2) 1 5 = q11EdgeS001G034082F03LogH1 := by
  have hBridge1 : q11EdgeS001G034082F03LogY = N3.frac (96350844275) (2295374099827) := rfl
  have hInt2 : (2295374099827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2295374099827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5268742258156610561429929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (96350844275 : Int) * (96350844275 : Int) * (5268742258156610561429929 : Int) = (9283485192505300275625 : Int) * 2295374099827 * 2295374099827 := rfl
  have hBridge6 : (q11EdgeS001G034082F03LogY * q11EdgeS001G034082F03LogY) = N3.frac (9283485192505300275625) (5268742258156610561429929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G034082F03LogY ^ 2) = (q11EdgeS001G034082F03LogY * q11EdgeS001G034082F03LogY) := pow_two q11EdgeS001G034082F03LogY
  have hBridge8 : (q11EdgeS001G034082F03LogY ^ 2) = N3.frac (9283485192505300275625) (5268742258156610561429929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G034082F03LogH1 = N3.frac (25456648436940151182372760636201034605881468342639040546171122886059732488363082649418472385192197473) (76289191068006631668475279383336797549958307195187762914078087073813639500968590020702818715914676419) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G034082F03LogH2 = N3.frac (14497831568510501350529616166668866884328896427332185451168392354059163979936) (72397915223412486804717286994247500528950553319152746837385023817618738384055) := rfl
  have hInt19 : (5268742258156610561429929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (72397915223412486804717286994247500528950553319152746837385023817618738384055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (76289191068006631668475279383336797549958307195187762914078087073813639500968590020702818715914676419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9283485192505300275625 : Int) * (14497831568510501350529616166668866884328896427332185451168392354059163979936 : Int) * (76289191068006631668475279383336797549958307195187762914078087073813639500968590020702818715914676419 : Int) = (26918080937940626214334175088768755895365944243119574811760528121852654706885975850866146553972000 : Int) * 5268742258156610561429929 * 72397915223412486804717286994247500528950553319152746837385023817618738384055 := rfl
  have hBridge23 : ((q11EdgeS001G034082F03LogY ^ 2) * q11EdgeS001G034082F03LogH2) = N3.frac (26918080937940626214334175088768755895365944243119574811760528121852654706885975850866146553972000) (76289191068006631668475279383336797549958307195187762914078087073813639500968590020702818715914676419) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (76289191068006631668475279383336797549958307195187762914078087073813639500968590020702818715914676419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (76289191068006631668475279383336797549958307195187762914078087073813639500968590020702818715914676419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 76289191068006631668475279383336797549958307195187762914078087073813639500968590020702818715914676419 + (26918080937940626214334175088768755895365944243119574811760528121852654706885975850866146553972000 : Int) * 3) * (76289191068006631668475279383336797549958307195187762914078087073813639500968590020702818715914676419 : Int) = (25456648436940151182372760636201034605881468342639040546171122886059732488363082649418472385192197473 : Int) * 3 * 76289191068006631668475279383336797549958307195187762914078087073813639500968590020702818715914676419 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G034082F03LogY ^ 2) * q11EdgeS001G034082F03LogH2)) = N3.frac (25456648436940151182372760636201034605881468342639040546171122886059732488363082649418472385192197473) (76289191068006631668475279383336797549958307195187762914078087073813639500968590020702818715914676419) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (76289191068006631668475279383336797549958307195187762914078087073813639500968590020702818715914676419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (76289191068006631668475279383336797549958307195187762914078087073813639500968590020702818715914676419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (25456648436940151182372760636201034605881468342639040546171122886059732488363082649418472385192197473 : Int) * 76289191068006631668475279383336797549958307195187762914078087073813639500968590020702818715914676419 = (25456648436940151182372760636201034605881468342639040546171122886059732488363082649418472385192197473 : Int) * 76289191068006631668475279383336797549958307195187762914078087073813639500968590020702818715914676419 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G034082F03LogY ^ 2) * q11EdgeS001G034082F03LogH2)) = q11EdgeS001G034082F03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G034082F03LogY ^ 2) 1 4 q11EdgeS001G034082F03LogH2 q11EdgeS001G034082F03LogH1 q11EdgeS001G034082F03LogH2_exact hBridge32
theorem q11EdgeS001G034082F03LogH0_exact : hsum (q11EdgeS001G034082F03LogY ^ 2) 0 6 = q11EdgeS001G034082F03LogH0 := by
  have hBridge1 : q11EdgeS001G034082F03LogY = N3.frac (96350844275) (2295374099827) := rfl
  have hInt2 : (2295374099827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2295374099827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5268742258156610561429929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (96350844275 : Int) * (96350844275 : Int) * (5268742258156610561429929 : Int) = (9283485192505300275625 : Int) * 2295374099827 * 2295374099827 := rfl
  have hBridge6 : (q11EdgeS001G034082F03LogY * q11EdgeS001G034082F03LogY) = N3.frac (9283485192505300275625) (5268742258156610561429929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G034082F03LogY ^ 2) = (q11EdgeS001G034082F03LogY * q11EdgeS001G034082F03LogY) := pow_two q11EdgeS001G034082F03LogY
  have hBridge8 : (q11EdgeS001G034082F03LogY ^ 2) = N3.frac (9283485192505300275625) (5268742258156610561429929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G034082F03LogH0 = N3.frac (402184411239405532230895867677954483892797962264277591144504240012772745040570664280402043120353166258229592740195248305639876) (401948084820590385140132394279340068963308217563672222760193157582034131391854722562010110971786147763572853351827541977144251) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G034082F03LogH1 = N3.frac (25456648436940151182372760636201034605881468342639040546171122886059732488363082649418472385192197473) (76289191068006631668475279383336797549958307195187762914078087073813639500968590020702818715914676419) := rfl
  have hInt19 : (5268742258156610561429929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (76289191068006631668475279383336797549958307195187762914078087073813639500968590020702818715914676419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (401948084820590385140132394279340068963308217563672222760193157582034131391854722562010110971786147763572853351827541977144251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9283485192505300275625 : Int) * (25456648436940151182372760636201034605881468342639040546171122886059732488363082649418472385192197473 : Int) * (401948084820590385140132394279340068963308217563672222760193157582034131391854722562010110971786147763572853351827541977144251 : Int) = (236326418815147090763473398614414929489744700605368384311082430738613648715941718391932148567018494656739388367706328495625 : Int) * 5268742258156610561429929 * 76289191068006631668475279383336797549958307195187762914078087073813639500968590020702818715914676419 := rfl
  have hBridge23 : ((q11EdgeS001G034082F03LogY ^ 2) * q11EdgeS001G034082F03LogH1) = N3.frac (236326418815147090763473398614414929489744700605368384311082430738613648715941718391932148567018494656739388367706328495625) (401948084820590385140132394279340068963308217563672222760193157582034131391854722562010110971786147763572853351827541977144251) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (401948084820590385140132394279340068963308217563672222760193157582034131391854722562010110971786147763572853351827541977144251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (401948084820590385140132394279340068963308217563672222760193157582034131391854722562010110971786147763572853351827541977144251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 401948084820590385140132394279340068963308217563672222760193157582034131391854722562010110971786147763572853351827541977144251 + (236326418815147090763473398614414929489744700605368384311082430738613648715941718391932148567018494656739388367706328495625 : Int) * 1) * (401948084820590385140132394279340068963308217563672222760193157582034131391854722562010110971786147763572853351827541977144251 : Int) = (402184411239405532230895867677954483892797962264277591144504240012772745040570664280402043120353166258229592740195248305639876 : Int) * 1 * 401948084820590385140132394279340068963308217563672222760193157582034131391854722562010110971786147763572853351827541977144251 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G034082F03LogY ^ 2) * q11EdgeS001G034082F03LogH1)) = N3.frac (402184411239405532230895867677954483892797962264277591144504240012772745040570664280402043120353166258229592740195248305639876) (401948084820590385140132394279340068963308217563672222760193157582034131391854722562010110971786147763572853351827541977144251) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (401948084820590385140132394279340068963308217563672222760193157582034131391854722562010110971786147763572853351827541977144251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (401948084820590385140132394279340068963308217563672222760193157582034131391854722562010110971786147763572853351827541977144251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (402184411239405532230895867677954483892797962264277591144504240012772745040570664280402043120353166258229592740195248305639876 : Int) * 401948084820590385140132394279340068963308217563672222760193157582034131391854722562010110971786147763572853351827541977144251 = (402184411239405532230895867677954483892797962264277591144504240012772745040570664280402043120353166258229592740195248305639876 : Int) * 401948084820590385140132394279340068963308217563672222760193157582034131391854722562010110971786147763572853351827541977144251 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G034082F03LogY ^ 2) * q11EdgeS001G034082F03LogH1)) = q11EdgeS001G034082F03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G034082F03LogY ^ 2) 0 5 q11EdgeS001G034082F03LogH1 q11EdgeS001G034082F03LogH0 q11EdgeS001G034082F03LogH1_exact hBridge32
theorem q11EdgeS001G034082F03LogP0_exact : (q11EdgeS001G034082F03LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G034082F03LogP0 := by
  have hBridge1 : q11EdgeS001G034082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G034082F03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G034082F03LogP1_exact : (q11EdgeS001G034082F03LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G034082F03LogP1 := by
  have hBridge1 : q11EdgeS001G034082F03LogP1 = N3.frac (9283485192505300275625) (5268742258156610561429929) := rfl
  have hBridge2 : q11EdgeS001G034082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G034082F03LogY = N3.frac (96350844275) (2295374099827) := rfl
  have hInt4 : (2295374099827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2295374099827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5268742258156610561429929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (96350844275 : Int) * (96350844275 : Int) * (5268742258156610561429929 : Int) = (9283485192505300275625 : Int) * 2295374099827 * 2295374099827 := rfl
  have hBridge8 : (q11EdgeS001G034082F03LogY * q11EdgeS001G034082F03LogY) = N3.frac (9283485192505300275625) (5268742258156610561429929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G034082F03LogY ^ 2) = (q11EdgeS001G034082F03LogY * q11EdgeS001G034082F03LogY) := pow_two q11EdgeS001G034082F03LogY
  have hBridge10 : (q11EdgeS001G034082F03LogY ^ 2) = N3.frac (9283485192505300275625) (5268742258156610561429929) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5268742258156610561429929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5268742258156610561429929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (9283485192505300275625 : Int) * (5268742258156610561429929 : Int) = (9283485192505300275625 : Int) * 1 * 5268742258156610561429929 := rfl
  have hBridge15 : (q11EdgeS001G034082F03LogP0 * (q11EdgeS001G034082F03LogY ^ 2)) = N3.frac (9283485192505300275625) (5268742258156610561429929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5268742258156610561429929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5268742258156610561429929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (9283485192505300275625 : Int) * 5268742258156610561429929 = (9283485192505300275625 : Int) * 5268742258156610561429929 := rfl
  have hBridge19 : (q11EdgeS001G034082F03LogP0 * (q11EdgeS001G034082F03LogY ^ 2)) = q11EdgeS001G034082F03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G034082F03LogY ^ 2) 0 q11EdgeS001G034082F03LogP0 q11EdgeS001G034082F03LogP1 q11EdgeS001G034082F03LogP0_exact hBridge19
theorem q11EdgeS001G034082F03LogP2_exact : (q11EdgeS001G034082F03LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G034082F03LogP2 := by
  have hBridge1 : q11EdgeS001G034082F03LogP2 = N3.frac (86183097319465172116811740458546700969140625) (27759644982885219930134470524430761564945176945041) := rfl
  have hBridge2 : q11EdgeS001G034082F03LogP1 = N3.frac (9283485192505300275625) (5268742258156610561429929) := rfl
  have hBridge3 : q11EdgeS001G034082F03LogY = N3.frac (96350844275) (2295374099827) := rfl
  have hInt4 : (2295374099827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2295374099827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5268742258156610561429929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (96350844275 : Int) * (96350844275 : Int) * (5268742258156610561429929 : Int) = (9283485192505300275625 : Int) * 2295374099827 * 2295374099827 := rfl
  have hBridge8 : (q11EdgeS001G034082F03LogY * q11EdgeS001G034082F03LogY) = N3.frac (9283485192505300275625) (5268742258156610561429929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G034082F03LogY ^ 2) = (q11EdgeS001G034082F03LogY * q11EdgeS001G034082F03LogY) := pow_two q11EdgeS001G034082F03LogY
  have hBridge10 : (q11EdgeS001G034082F03LogY ^ 2) = N3.frac (9283485192505300275625) (5268742258156610561429929) := hBridge9.trans hBridge8
  have hInt11 : (5268742258156610561429929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5268742258156610561429929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (27759644982885219930134470524430761564945176945041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9283485192505300275625 : Int) * (9283485192505300275625 : Int) * (27759644982885219930134470524430761564945176945041 : Int) = (86183097319465172116811740458546700969140625 : Int) * 5268742258156610561429929 * 5268742258156610561429929 := rfl
  have hBridge15 : (q11EdgeS001G034082F03LogP1 * (q11EdgeS001G034082F03LogY ^ 2)) = N3.frac (86183097319465172116811740458546700969140625) (27759644982885219930134470524430761564945176945041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (27759644982885219930134470524430761564945176945041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (27759644982885219930134470524430761564945176945041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (86183097319465172116811740458546700969140625 : Int) * 27759644982885219930134470524430761564945176945041 = (86183097319465172116811740458546700969140625 : Int) * 27759644982885219930134470524430761564945176945041 := rfl
  have hBridge19 : (q11EdgeS001G034082F03LogP1 * (q11EdgeS001G034082F03LogY ^ 2)) = q11EdgeS001G034082F03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G034082F03LogY ^ 2) 1 q11EdgeS001G034082F03LogP1 q11EdgeS001G034082F03LogP2 q11EdgeS001G034082F03LogP1_exact hBridge19
theorem q11EdgeS001G034082F03LogP3_exact : (q11EdgeS001G034082F03LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G034082F03LogP3 := by
  have hBridge1 : q11EdgeS001G034082F03LogP3 = N3.frac (800079507809498161535895036946878625437408653039766212431884765625) (146258414592752498595388458574237374805960713776066155227040452156805532089) := rfl
  have hBridge2 : q11EdgeS001G034082F03LogP2 = N3.frac (86183097319465172116811740458546700969140625) (27759644982885219930134470524430761564945176945041) := rfl
  have hBridge3 : q11EdgeS001G034082F03LogY = N3.frac (96350844275) (2295374099827) := rfl
  have hInt4 : (2295374099827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2295374099827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5268742258156610561429929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (96350844275 : Int) * (96350844275 : Int) * (5268742258156610561429929 : Int) = (9283485192505300275625 : Int) * 2295374099827 * 2295374099827 := rfl
  have hBridge8 : (q11EdgeS001G034082F03LogY * q11EdgeS001G034082F03LogY) = N3.frac (9283485192505300275625) (5268742258156610561429929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G034082F03LogY ^ 2) = (q11EdgeS001G034082F03LogY * q11EdgeS001G034082F03LogY) := pow_two q11EdgeS001G034082F03LogY
  have hBridge10 : (q11EdgeS001G034082F03LogY ^ 2) = N3.frac (9283485192505300275625) (5268742258156610561429929) := hBridge9.trans hBridge8
  have hInt11 : (27759644982885219930134470524430761564945176945041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5268742258156610561429929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (146258414592752498595388458574237374805960713776066155227040452156805532089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (86183097319465172116811740458546700969140625 : Int) * (9283485192505300275625 : Int) * (146258414592752498595388458574237374805960713776066155227040452156805532089 : Int) = (800079507809498161535895036946878625437408653039766212431884765625 : Int) * 27759644982885219930134470524430761564945176945041 * 5268742258156610561429929 := rfl
  have hBridge15 : (q11EdgeS001G034082F03LogP2 * (q11EdgeS001G034082F03LogY ^ 2)) = N3.frac (800079507809498161535895036946878625437408653039766212431884765625) (146258414592752498595388458574237374805960713776066155227040452156805532089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (146258414592752498595388458574237374805960713776066155227040452156805532089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (146258414592752498595388458574237374805960713776066155227040452156805532089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (800079507809498161535895036946878625437408653039766212431884765625 : Int) * 146258414592752498595388458574237374805960713776066155227040452156805532089 = (800079507809498161535895036946878625437408653039766212431884765625 : Int) * 146258414592752498595388458574237374805960713776066155227040452156805532089 := rfl
  have hBridge19 : (q11EdgeS001G034082F03LogP2 * (q11EdgeS001G034082F03LogY ^ 2)) = q11EdgeS001G034082F03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G034082F03LogY ^ 2) 2 q11EdgeS001G034082F03LogP2 q11EdgeS001G034082F03LogP3 q11EdgeS001G034082F03LogP2_exact hBridge19
theorem q11EdgeS001G034082F03LogP4_exact : (q11EdgeS001G034082F03LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G034082F03LogP4 := by
  have hBridge1 : q11EdgeS001G034082F03LogP4 = N3.frac (7427526263576404935387759312979659145369825081264279148820082391557471798608551025390625) (770597889575824562307831104882189874242003102981694574889677647210238782838066565865685037534491681) := rfl
  have hBridge2 : q11EdgeS001G034082F03LogP3 = N3.frac (800079507809498161535895036946878625437408653039766212431884765625) (146258414592752498595388458574237374805960713776066155227040452156805532089) := rfl
  have hBridge3 : q11EdgeS001G034082F03LogY = N3.frac (96350844275) (2295374099827) := rfl
  have hInt4 : (2295374099827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2295374099827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5268742258156610561429929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (96350844275 : Int) * (96350844275 : Int) * (5268742258156610561429929 : Int) = (9283485192505300275625 : Int) * 2295374099827 * 2295374099827 := rfl
  have hBridge8 : (q11EdgeS001G034082F03LogY * q11EdgeS001G034082F03LogY) = N3.frac (9283485192505300275625) (5268742258156610561429929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G034082F03LogY ^ 2) = (q11EdgeS001G034082F03LogY * q11EdgeS001G034082F03LogY) := pow_two q11EdgeS001G034082F03LogY
  have hBridge10 : (q11EdgeS001G034082F03LogY ^ 2) = N3.frac (9283485192505300275625) (5268742258156610561429929) := hBridge9.trans hBridge8
  have hInt11 : (146258414592752498595388458574237374805960713776066155227040452156805532089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5268742258156610561429929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (770597889575824562307831104882189874242003102981694574889677647210238782838066565865685037534491681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (800079507809498161535895036946878625437408653039766212431884765625 : Int) * (9283485192505300275625 : Int) * (770597889575824562307831104882189874242003102981694574889677647210238782838066565865685037534491681 : Int) = (7427526263576404935387759312979659145369825081264279148820082391557471798608551025390625 : Int) * 146258414592752498595388458574237374805960713776066155227040452156805532089 * 5268742258156610561429929 := rfl
  have hBridge15 : (q11EdgeS001G034082F03LogP3 * (q11EdgeS001G034082F03LogY ^ 2)) = N3.frac (7427526263576404935387759312979659145369825081264279148820082391557471798608551025390625) (770597889575824562307831104882189874242003102981694574889677647210238782838066565865685037534491681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (770597889575824562307831104882189874242003102981694574889677647210238782838066565865685037534491681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (770597889575824562307831104882189874242003102981694574889677647210238782838066565865685037534491681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7427526263576404935387759312979659145369825081264279148820082391557471798608551025390625 : Int) * 770597889575824562307831104882189874242003102981694574889677647210238782838066565865685037534491681 = (7427526263576404935387759312979659145369825081264279148820082391557471798608551025390625 : Int) * 770597889575824562307831104882189874242003102981694574889677647210238782838066565865685037534491681 := rfl
  have hBridge19 : (q11EdgeS001G034082F03LogP3 * (q11EdgeS001G034082F03LogY ^ 2)) = q11EdgeS001G034082F03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G034082F03LogY ^ 2) 3 q11EdgeS001G034082F03LogP3 q11EdgeS001G034082F03LogP4 q11EdgeS001G034082F03LogP3_exact hBridge19
theorem q11EdgeS001G034082F03LogP5_exact : (q11EdgeS001G034082F03LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G034082F03LogP5 := by
  have hBridge1 : q11EdgeS001G034082F03LogP5 = N3.frac (68953330084855775246465064172204804170347928911721056672746477431609463285329289321655348527736759185791015625) (4060081664854448334748812063427677464275840581451234573335284420020546781735906288505152636078647957207806599513409514920649) := rfl
  have hBridge2 : q11EdgeS001G034082F03LogP4 = N3.frac (7427526263576404935387759312979659145369825081264279148820082391557471798608551025390625) (770597889575824562307831104882189874242003102981694574889677647210238782838066565865685037534491681) := rfl
  have hBridge3 : q11EdgeS001G034082F03LogY = N3.frac (96350844275) (2295374099827) := rfl
  have hInt4 : (2295374099827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2295374099827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5268742258156610561429929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (96350844275 : Int) * (96350844275 : Int) * (5268742258156610561429929 : Int) = (9283485192505300275625 : Int) * 2295374099827 * 2295374099827 := rfl
  have hBridge8 : (q11EdgeS001G034082F03LogY * q11EdgeS001G034082F03LogY) = N3.frac (9283485192505300275625) (5268742258156610561429929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G034082F03LogY ^ 2) = (q11EdgeS001G034082F03LogY * q11EdgeS001G034082F03LogY) := pow_two q11EdgeS001G034082F03LogY
  have hBridge10 : (q11EdgeS001G034082F03LogY ^ 2) = N3.frac (9283485192505300275625) (5268742258156610561429929) := hBridge9.trans hBridge8
  have hInt11 : (770597889575824562307831104882189874242003102981694574889677647210238782838066565865685037534491681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5268742258156610561429929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4060081664854448334748812063427677464275840581451234573335284420020546781735906288505152636078647957207806599513409514920649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7427526263576404935387759312979659145369825081264279148820082391557471798608551025390625 : Int) * (9283485192505300275625 : Int) * (4060081664854448334748812063427677464275840581451234573335284420020546781735906288505152636078647957207806599513409514920649 : Int) = (68953330084855775246465064172204804170347928911721056672746477431609463285329289321655348527736759185791015625 : Int) * 770597889575824562307831104882189874242003102981694574889677647210238782838066565865685037534491681 * 5268742258156610561429929 := rfl
  have hBridge15 : (q11EdgeS001G034082F03LogP4 * (q11EdgeS001G034082F03LogY ^ 2)) = N3.frac (68953330084855775246465064172204804170347928911721056672746477431609463285329289321655348527736759185791015625) (4060081664854448334748812063427677464275840581451234573335284420020546781735906288505152636078647957207806599513409514920649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4060081664854448334748812063427677464275840581451234573335284420020546781735906288505152636078647957207806599513409514920649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4060081664854448334748812063427677464275840581451234573335284420020546781735906288505152636078647957207806599513409514920649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (68953330084855775246465064172204804170347928911721056672746477431609463285329289321655348527736759185791015625 : Int) * 4060081664854448334748812063427677464275840581451234573335284420020546781735906288505152636078647957207806599513409514920649 = (68953330084855775246465064172204804170347928911721056672746477431609463285329289321655348527736759185791015625 : Int) * 4060081664854448334748812063427677464275840581451234573335284420020546781735906288505152636078647957207806599513409514920649 := rfl
  have hBridge19 : (q11EdgeS001G034082F03LogP4 * (q11EdgeS001G034082F03LogY ^ 2)) = q11EdgeS001G034082F03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G034082F03LogY ^ 2) 4 q11EdgeS001G034082F03LogP4 q11EdgeS001G034082F03LogP5 q11EdgeS001G034082F03LogP4_exact hBridge19
theorem q11EdgeS001G034082F03LogP6_exact : (q11EdgeS001G034082F03LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G034082F03LogP6 := by
  have hBridge1 : q11EdgeS001G034082F03LogP6 = N3.frac (640127218816688829653377801458404886739833243551057062787275269436363685608362232146906360897961022067681692735352575778961181640625) (21391523839185477029553011921021315952271604812188105359548504932226658420191315016604455839458824164083783982724058571645397377762103349714408703921) := rfl
  have hBridge2 : q11EdgeS001G034082F03LogP5 = N3.frac (68953330084855775246465064172204804170347928911721056672746477431609463285329289321655348527736759185791015625) (4060081664854448334748812063427677464275840581451234573335284420020546781735906288505152636078647957207806599513409514920649) := rfl
  have hBridge3 : q11EdgeS001G034082F03LogY = N3.frac (96350844275) (2295374099827) := rfl
  have hInt4 : (2295374099827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2295374099827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5268742258156610561429929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (96350844275 : Int) * (96350844275 : Int) * (5268742258156610561429929 : Int) = (9283485192505300275625 : Int) * 2295374099827 * 2295374099827 := rfl
  have hBridge8 : (q11EdgeS001G034082F03LogY * q11EdgeS001G034082F03LogY) = N3.frac (9283485192505300275625) (5268742258156610561429929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G034082F03LogY ^ 2) = (q11EdgeS001G034082F03LogY * q11EdgeS001G034082F03LogY) := pow_two q11EdgeS001G034082F03LogY
  have hBridge10 : (q11EdgeS001G034082F03LogY ^ 2) = N3.frac (9283485192505300275625) (5268742258156610561429929) := hBridge9.trans hBridge8
  have hInt11 : (4060081664854448334748812063427677464275840581451234573335284420020546781735906288505152636078647957207806599513409514920649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5268742258156610561429929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (21391523839185477029553011921021315952271604812188105359548504932226658420191315016604455839458824164083783982724058571645397377762103349714408703921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (68953330084855775246465064172204804170347928911721056672746477431609463285329289321655348527736759185791015625 : Int) * (9283485192505300275625 : Int) * (21391523839185477029553011921021315952271604812188105359548504932226658420191315016604455839458824164083783982724058571645397377762103349714408703921 : Int) = (640127218816688829653377801458404886739833243551057062787275269436363685608362232146906360897961022067681692735352575778961181640625 : Int) * 4060081664854448334748812063427677464275840581451234573335284420020546781735906288505152636078647957207806599513409514920649 * 5268742258156610561429929 := rfl
  have hBridge15 : (q11EdgeS001G034082F03LogP5 * (q11EdgeS001G034082F03LogY ^ 2)) = N3.frac (640127218816688829653377801458404886739833243551057062787275269436363685608362232146906360897961022067681692735352575778961181640625) (21391523839185477029553011921021315952271604812188105359548504932226658420191315016604455839458824164083783982724058571645397377762103349714408703921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (21391523839185477029553011921021315952271604812188105359548504932226658420191315016604455839458824164083783982724058571645397377762103349714408703921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (21391523839185477029553011921021315952271604812188105359548504932226658420191315016604455839458824164083783982724058571645397377762103349714408703921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (640127218816688829653377801458404886739833243551057062787275269436363685608362232146906360897961022067681692735352575778961181640625 : Int) * 21391523839185477029553011921021315952271604812188105359548504932226658420191315016604455839458824164083783982724058571645397377762103349714408703921 = (640127218816688829653377801458404886739833243551057062787275269436363685608362232146906360897961022067681692735352575778961181640625 : Int) * 21391523839185477029553011921021315952271604812188105359548504932226658420191315016604455839458824164083783982724058571645397377762103349714408703921 := rfl
  have hBridge19 : (q11EdgeS001G034082F03LogP5 * (q11EdgeS001G034082F03LogY ^ 2)) = q11EdgeS001G034082F03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G034082F03LogY ^ 2) 5 q11EdgeS001G034082F03LogP5 q11EdgeS001G034082F03LogP6 q11EdgeS001G034082F03LogP5_exact hBridge19
def q11EdgeS001G034082F03LogPositive : QI := ⟨((3902977607679 : Rat) / 1099511627776), ((3902977607681 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G034082F03LogPositive_exact : logPos q11EdgeS001G034082F03LogArgument q11EdgeS001G034082F03LogK = q11EdgeS001G034082F03LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G034082F03LogArgument q11EdgeS001G034082F03LogK q11EdgeS001G034082F03LogDown q11EdgeS001G034082F03LogUp q11EdgeS001G034082F03LogY q11EdgeS001G034082F03LogH0 q11EdgeS001G034082F03LogP6 q11EdgeS001G034082F03LogPositive
    q11EdgeS001G034082F03LogDown_exact q11EdgeS001G034082F03LogUp_exact q11EdgeS001G034082F03LogY_exact q11EdgeS001G034082F03LogH0_exact q11EdgeS001G034082F03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G034082F03LogDown = N3.frac (1195862472051) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G034082F03LogUp = N3.frac (298965618013) (274877906944) := rfl
  have hBridge6 : q11EdgeS001G034082F03LogY = N3.frac (96350844275) (2295374099827) := rfl
  have hBridge7 : q11EdgeS001G034082F03LogH0 = N3.frac (402184411239405532230895867677954483892797962264277591144504240012772745040570664280402043120353166258229592740195248305639876) (401948084820590385140132394279340068963308217563672222760193157582034131391854722562010110971786147763572853351827541977144251) := rfl
  have hBridge8 : q11EdgeS001G034082F03LogP6 = N3.frac (640127218816688829653377801458404886739833243551057062787275269436363685608362232146906360897961022067681692735352575778961181640625) (21391523839185477029553011921021315952271604812188105359548504932226658420191315016604455839458824164083783982724058571645397377762103349714408703921) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1195862472051 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1195862472050 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G034082F03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2295374099827 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2295374099826 rfl
  have hInt15 : (0 : Int) * 2295374099827 ≤ (96350844275 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 96350844275 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS001G034082F03LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2295374099827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (401948084820590385140132394279340068963308217563672222760193157582034131391854722562010110971786147763572853351827541977144251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (922621223372249298085722631770542455180265700982165999374662590373506354251168376400732785659536005117159047483785023891133540947253144577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (96350844275 : Int) * (402184411239405532230895867677954483892797962264277591144504240012772745040570664280402043120353166258229592740195248305639876 : Int) * (922621223372249298085722631770542455180265700982165999374662590373506354251168376400732785659536005117159047483785023891133540947253144577 : Int) = (38750807577160522179552541090379598328092972256162736579736247051547890768368302631214322191080983005149863927307222902591665296706309900 : Int) * 2295374099827 * 401948084820590385140132394279340068963308217563672222760193157582034131391854722562010110971786147763572853351827541977144251 := rfl
  have hBridge21 : (q11EdgeS001G034082F03LogY * q11EdgeS001G034082F03LogH0) = N3.frac (38750807577160522179552541090379598328092972256162736579736247051547890768368302631214322191080983005149863927307222902591665296706309900) (922621223372249298085722631770542455180265700982165999374662590373506354251168376400732785659536005117159047483785023891133540947253144577) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (922621223372249298085722631770542455180265700982165999374662590373506354251168376400732785659536005117159047483785023891133540947253144577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (922621223372249298085722631770542455180265700982165999374662590373506354251168376400732785659536005117159047483785023891133540947253144577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (38750807577160522179552541090379598328092972256162736579736247051547890768368302631214322191080983005149863927307222902591665296706309900 : Int) * (922621223372249298085722631770542455180265700982165999374662590373506354251168376400732785659536005117159047483785023891133540947253144577 : Int) = (77501615154321044359105082180759196656185944512325473159472494103095781536736605262428644382161966010299727854614445805183330593412619800 : Int) * 1 * 922621223372249298085722631770542455180265700982165999374662590373506354251168376400732785659536005117159047483785023891133540947253144577 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS001G034082F03LogY * q11EdgeS001G034082F03LogH0)) = N3.frac (77501615154321044359105082180759196656185944512325473159472494103095781536736605262428644382161966010299727854614445805183330593412619800) (922621223372249298085722631770542455180265700982165999374662590373506354251168376400732785659536005117159047483785023891133540947253144577) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2295374099827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (21391523839185477029553011921021315952271604812188105359548504932226658420191315016604455839458824164083783982724058571645397377762103349714408703921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (49101549776298175445601830614390903122424390191588953737870283687953435713978849627361840380614972142465691403553156863226577392228394244104852256294239140321667 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (96350844275 : Int) * (640127218816688829653377801458404886739833243551057062787275269436363685608362232146906360897961022067681692735352575778961181640625 : Int) * (49101549776298175445601830614390903122424390191588953737870283687953435713978849627361840380614972142465691403553156863226577392228394244104852256294239140321667 : Int) = (61676797976395635197064606776060637132168685288856047068255656937021744494316368067377973701886391602263037287012354816098825633525848388671875 : Int) * 2295374099827 * 21391523839185477029553011921021315952271604812188105359548504932226658420191315016604455839458824164083783982724058571645397377762103349714408703921 := rfl
  have hBridge31 : (q11EdgeS001G034082F03LogY * q11EdgeS001G034082F03LogP6) = N3.frac (61676797976395635197064606776060637132168685288856047068255656937021744494316368067377973701886391602263037287012354816098825633525848388671875) (49101549776298175445601830614390903122424390191588953737870283687953435713978849627361840380614972142465691403553156863226577392228394244104852256294239140321667) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2295374099827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2295374099827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5268742258156610561429929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (96350844275 : Int) * (96350844275 : Int) * (5268742258156610561429929 : Int) = (9283485192505300275625 : Int) * 2295374099827 * 2295374099827 := rfl
  have hBridge36 : (q11EdgeS001G034082F03LogY * q11EdgeS001G034082F03LogY) = N3.frac (9283485192505300275625) (5268742258156610561429929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS001G034082F03LogY ^ 2) = (q11EdgeS001G034082F03LogY * q11EdgeS001G034082F03LogY) := pow_two q11EdgeS001G034082F03LogY
  have hBridge38 : (q11EdgeS001G034082F03LogY ^ 2) = N3.frac (9283485192505300275625) (5268742258156610561429929) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5268742258156610561429929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5268742258156610561429929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5268742258156610561429929 - (9283485192505300275625 : Int) * 1) * (5268742258156610561429929 : Int) = (5259458772964105261154304 : Int) * 1 * 5268742258156610561429929 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS001G034082F03LogY ^ 2)) = N3.frac (5259458772964105261154304) (5268742258156610561429929) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (49101549776298175445601830614390903122424390191588953737870283687953435713978849627361840380614972142465691403553156863226577392228394244104852256294239140321667 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5268742258156610561429929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (49015033205939918865591945035997367485503336900578329592627378801787553607177175515205116245820095511363249789076188630837534730786285282397879086179841099169792 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5259458772964105261154304 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (61676797976395635197064606776060637132168685288856047068255656937021744494316368067377973701886391602263037287012354816098825633525848388671875 : Int) * 5268742258156610561429929 * (49015033205939918865591945035997367485503336900578329592627378801787553607177175515205116245820095511363249789076188630837534730786285282397879086179841099169792 : Int) = (61676797976395635197064606776060637132168685288856047068255656937021744494316368067377973701886391602263037287012354816098825633525848388671875 : Int) * 49101549776298175445601830614390903122424390191588953737870283687953435713978849627361840380614972142465691403553156863226577392228394244104852256294239140321667 * (5259458772964105261154304 : Int) := rfl
  have hBridge49 : ((q11EdgeS001G034082F03LogY * q11EdgeS001G034082F03LogP6) / ((1 : Rat) - (q11EdgeS001G034082F03LogY ^ 2))) = N3.frac (61676797976395635197064606776060637132168685288856047068255656937021744494316368067377973701886391602263037287012354816098825633525848388671875) (49015033205939918865591945035997367485503336900578329592627378801787553607177175515205116245820095511363249789076188630837534730786285282397879086179841099169792) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (49015033205939918865591945035997367485503336900578329592627378801787553607177175515205116245820095511363249789076188630837534730786285282397879086179841099169792 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (24507516602969959432795972517998683742751668450289164796313689400893776803588587757602558122910047755681624894538094315418767365393142641198939543089920549584896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (61676797976395635197064606776060637132168685288856047068255656937021744494316368067377973701886391602263037287012354816098825633525848388671875 : Int) * (24507516602969959432795972517998683742751668450289164796313689400893776803588587757602558122910047755681624894538094315418767365393142641198939543089920549584896 : Int) = (61676797976395635197064606776060637132168685288856047068255656937021744494316368067377973701886391602263037287012354816098825633525848388671875 : Int) * 1 * 49015033205939918865591945035997367485503336900578329592627378801787553607177175515205116245820095511363249789076188630837534730786285282397879086179841099169792 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS001G034082F03LogY * q11EdgeS001G034082F03LogP6) / ((1 : Rat) - (q11EdgeS001G034082F03LogY ^ 2)))) = N3.frac (61676797976395635197064606776060637132168685288856047068255656937021744494316368067377973701886391602263037287012354816098825633525848388671875) (24507516602969959432795972517998683742751668450289164796313689400893776803588587757602558122910047755681624894538094315418767365393142641198939543089920549584896) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge60 : (q11EdgeS001G034082F03LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS001G034082F03LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS001G034082F03LogK : Rat) = N3.frac (5) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS001G034082F03LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((298965618013 : Int) * 1099511627776 - (1195862472051 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS001G034082F03LogUp - q11EdgeS001G034082F03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1195862472051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1195862472051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1195862472051 : Int) = (1 : Int) * 1099511627776 * (1195862472051 : Int) := rfl
  have hBridge76 : ((q11EdgeS001G034082F03LogUp - q11EdgeS001G034082F03LogDown) / q11EdgeS001G034082F03LogDown) = N3.frac (1) (1195862472051) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (922621223372249298085722631770542455180265700982165999374662590373506354251168376400732785659536005117159047483785023891133540947253144577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (24507516602969959432795972517998683742751668450289164796313689400893776803588587757602558122910047755681624894538094315418767365393142641198939543089920549584896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (808748047898008661282267093093956563510805058859542438278351750229494634518423396000884418056031575937493621519757112408819323057973707159565004921967378136301568 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((77501615154321044359105082180759196656185944512325473159472494103095781536736605262428644382161966010299727854614445805183330593412619800 : Int) * 24507516602969959432795972517998683742751668450289164796313689400893776803588587757602558122910047755681624894538094315418767365393142641198939543089920549584896 - (61676797976395635197064606776060637132168685288856047068255656937021744494316368067377973701886391602263037287012354816098825633525848388671875 : Int) * 922621223372249298085722631770542455180265700982165999374662590373506354251168376400732785659536005117159047483785023891133540947253144577) * (808748047898008661282267093093956563510805058859542438278351750229494634518423396000884418056031575937493621519757112408819323057973707159565004921967378136301568 : Int) = (67936091623713608860821233032239835810892122889938610689610276801523275734158378061205800537370290323525364761339569705777334643918128762529629583123454621431325 : Int) * 922621223372249298085722631770542455180265700982165999374662590373506354251168376400732785659536005117159047483785023891133540947253144577 * 24507516602969959432795972517998683742751668450289164796313689400893776803588587757602558122910047755681624894538094315418767365393142641198939543089920549584896 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS001G034082F03LogY * q11EdgeS001G034082F03LogH0)) - ((2 : Rat) * ((q11EdgeS001G034082F03LogY * q11EdgeS001G034082F03LogP6) / ((1 : Rat) - (q11EdgeS001G034082F03LogY ^ 2))))) = N3.frac (67936091623713608860821233032239835810892122889938610689610276801523275734158378061205800537370290323525364761339569705777334643918128762529629583123454621431325) (808748047898008661282267093093956563510805058859542438278351750229494634518423396000884418056031575937493621519757112408819323057973707159565004921967378136301568) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS001G034082F03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (808748047898008661282267093093956563510805058859542438278351750229494634518423396000884418056031575937493621519757112408819323057973707159565004921967378136301568 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (77128224172402254226900777158160835600929742704347843005976843855809653713075961685265008741000325769185411598182402840501720720097895351368427746006715596800000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((67936091623713608860821233032239835810892122889938610689610276801523275734158378061205800537370290323525364761339569705777334643918128762529629583123454621431325 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 808748047898008661282267093093956563510805058859542438278351750229494634518423396000884418056031575937493621519757112408819323057973707159565004921967378136301568) * (77128224172402254226900777158160835600929742704347843005976843855809653713075961685265008741000325769185411598182402840501720720097895351368427746006715596800000000000000000000 : Int) = (273784946207335962713331252332289900598486186248793282426243311798456911775314991226786322235908781428705795005854067061241089783844882695031065554373585702711822500080996653453 : Int) * 808748047898008661282267093093956563510805058859542438278351750229494634518423396000884418056031575937493621519757112408819323057973707159565004921967378136301568 * 200000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS001G034082F03LogY * q11EdgeS001G034082F03LogH0)) - ((2 : Rat) * ((q11EdgeS001G034082F03LogY * q11EdgeS001G034082F03LogP6) / ((1 : Rat) - (q11EdgeS001G034082F03LogY ^ 2))))) + ((q11EdgeS001G034082F03LogK : Rat) * L2.lo)) = N3.frac (273784946207335962713331252332289900598486186248793282426243311798456911775314991226786322235908781428705795005854067061241089783844882695031065554373585702711822500080996653453) (77128224172402254226900777158160835600929742704347843005976843855809653713075961685265008741000325769185411598182402840501720720097895351368427746006715596800000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (922621223372249298085722631770542455180265700982165999374662590373506354251168376400732785659536005117159047483785023891133540947253144577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (24507516602969959432795972517998683742751668450289164796313689400893776803588587757602558122910047755681624894538094315418767365393142641198939543089920549584896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (808748047898008661282267093093956563510805058859542438278351750229494634518423396000884418056031575937493621519757112408819323057973707159565004921967378136301568 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((77501615154321044359105082180759196656185944512325473159472494103095781536736605262428644382161966010299727854614445805183330593412619800 : Int) * 24507516602969959432795972517998683742751668450289164796313689400893776803588587757602558122910047755681624894538094315418767365393142641198939543089920549584896 + (61676797976395635197064606776060637132168685288856047068255656937021744494316368067377973701886391602263037287012354816098825633525848388671875 : Int) * 922621223372249298085722631770542455180265700982165999374662590373506354251168376400732785659536005117159047483785023891133540947253144577) * (808748047898008661282267093093956563510805058859542438278351750229494634518423396000884418056031575937493621519757112408819323057973707159565004921967378136301568 : Int) = (67936091623713612931489899474351758817156170109940661412743505866022382239031735904640937162250582770471629085841415455137795586733546625052121395829448273775075 : Int) * 922621223372249298085722631770542455180265700982165999374662590373506354251168376400732785659536005117159047483785023891133540947253144577 * 24507516602969959432795972517998683742751668450289164796313689400893776803588587757602558122910047755681624894538094315418767365393142641198939543089920549584896 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS001G034082F03LogY * q11EdgeS001G034082F03LogH0)) + ((2 : Rat) * ((q11EdgeS001G034082F03LogY * q11EdgeS001G034082F03LogP6) / ((1 : Rat) - (q11EdgeS001G034082F03LogY ^ 2))))) = N3.frac (67936091623713612931489899474351758817156170109940661412743505866022382239031735904640937162250582770471629085841415455137795586733546625052121395829448273775075) (808748047898008661282267093093956563510805058859542438278351750229494634518423396000884418056031575937493621519757112408819323057973707159565004921967378136301568) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (808748047898008661282267093093956563510805058859542438278351750229494634518423396000884418056031575937493621519757112408819323057973707159565004921967378136301568 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1195862472051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (808748047898008661282267093093956563510805058859542438278351750229494634518423396000884418056031575937493621519757112408819323057973707159565004921967378136301568 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((67936091623713612931489899474351758817156170109940661412743505866022382239031735904640937162250582770471629085841415455137795586733546625052121395829448273775075 : Int) * 1195862472051 + (1 : Int) * 808748047898008661282267093093956563510805058859542438278351750229494634518423396000884418056031575937493621519757112408819323057973707159565004921967378136301568) * (808748047898008661282267093093956563510805058859542438278351750229494634518423396000884418056031575937493621519757112408819323057973707159565004921967378136301568 : Int) = (67936091624389901440243703688834896371585017968488507722342894545968166947586633690899191454974732616631447314323580661729517019123007484399258098462642898422243 : Int) * 808748047898008661282267093093956563510805058859542438278351750229494634518423396000884418056031575937493621519757112408819323057973707159565004921967378136301568 * 1195862472051 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS001G034082F03LogY * q11EdgeS001G034082F03LogH0)) + ((2 : Rat) * ((q11EdgeS001G034082F03LogY * q11EdgeS001G034082F03LogP6) / ((1 : Rat) - (q11EdgeS001G034082F03LogY ^ 2))))) + ((q11EdgeS001G034082F03LogUp - q11EdgeS001G034082F03LogDown) / q11EdgeS001G034082F03LogDown)) = N3.frac (67936091624389901440243703688834896371585017968488507722342894545968166947586633690899191454974732616631447314323580661729517019123007484399258098462642898422243) (808748047898008661282267093093956563510805058859542438278351750229494634518423396000884418056031575937493621519757112408819323057973707159565004921967378136301568) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS001G034082F03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (808748047898008661282267093093956563510805058859542438278351750229494634518423396000884418056031575937493621519757112408819323057973707159565004921967378136301568 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (77128224172402254226900777158160835600929742704347843005976843855809653713075961685265008741000325769185411598182402840501720720097895351368427746006715596800000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((67936091624389901440243703688834896371585017968488507722342894545968166947586633690899191454974732616631447314323580661729517019123007484399258098462642898422243 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 808748047898008661282267093093956563510805058859542438278351750229494634518423396000884418056031575937493621519757112408819323057973707159565004921967378136301568) * (77128224172402254226900777158160835600929742704347843005976843855809653713075961685265008741000325769185411598182402840501720720097895351368427746006715596800000000000000000000 : Int) = (273784946207400459000054027877036786266964601789871819399270220962765708028979009321882992776737158129403741997132159334537412652459428925720469577604048426709772388749995075187 : Int) * 808748047898008661282267093093956563510805058859542438278351750229494634518423396000884418056031575937493621519757112408819323057973707159565004921967378136301568 * 100000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS001G034082F03LogY * q11EdgeS001G034082F03LogH0)) + ((2 : Rat) * ((q11EdgeS001G034082F03LogY * q11EdgeS001G034082F03LogP6) / ((1 : Rat) - (q11EdgeS001G034082F03LogY ^ 2))))) + ((q11EdgeS001G034082F03LogUp - q11EdgeS001G034082F03LogDown) / q11EdgeS001G034082F03LogDown)) + ((q11EdgeS001G034082F03LogK : Rat) * L2.hi)) = N3.frac (273784946207400459000054027877036786266964601789871819399270220962765708028979009321882992776737158129403741997132159334537412652459428925720469577604048426709772388749995075187) (77128224172402254226900777158160835600929742704347843005976843855809653713075961685265008741000325769185411598182402840501720720097895351368427746006715596800000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (77128224172402254226900777158160835600929742704347843005976843855809653713075961685265008741000325769185411598182402840501720720097895351368427746006715596800000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (3902977607679 : Int) * 77128224172402254226900777158160835600929742704347843005976843855809653713075961685265008741000325769185411598182402840501720720097895351368427746006715596800000000000000000000 ≤ (273784946207335962713331252332289900598486186248793282426243311798456911775314991226786322235908781428705795005854067061241089783844882695031065554373585702711822500080996653453 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 60392098462926028104198707338401715488461188881504285335572836419971560141099373858052955353974263829882060517795162800782186734539431536207966539916026676438522282516601110528 rfl
  have hInt114 : (273784946207335962713331252332289900598486186248793282426243311798456911775314991226786322235908781428705795005854067061241089783844882695031065554373585702711822500080996653453 : Int) * 1099511627776 < ((3902977607679 : Int)+1) * 77128224172402254226900777158160835600929742704347843005976843855809653713075961685265008741000325769185411598182402840501720720097895351368427746006715596800000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16736125709476226122702069819759120112468553822843557670404007435838093571976587827212053387026061939303351080387240039719533985558463815160461206090688920361477717483398889471 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS001G034082F03LogY * q11EdgeS001G034082F03LogH0)) - ((2 : Rat) * ((q11EdgeS001G034082F03LogY * q11EdgeS001G034082F03LogP6) / ((1 : Rat) - (q11EdgeS001G034082F03LogY ^ 2))))) + ((q11EdgeS001G034082F03LogK : Rat) * L2.lo))) = N3.frac (3902977607679) 1099511627776 := root129_rdn_cert (3902977607679 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (77128224172402254226900777158160835600929742704347843005976843855809653713075961685265008741000325769185411598182402840501720720097895351368427746006715596800000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((3902977607681 : Int)-1) * 77128224172402254226900777158160835600929742704347843005976843855809653713075961685265008741000325769185411598182402840501720720097895351368427746006715596800000000000000000000 < (273784946207400459000054027877036786266964601789871819399270220962765708028979009321882992776737158129403741997132159334537412652459428925720469577604048426709772388749995075187 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 54178291490590329534631317435509444580129428046573143428852403345417046368482402596982680249085989742233559019580974425913974031353360442288926446586211656966955030841877594111 rfl
  have hInt118 : (273784946207400459000054027877036786266964601789871819399270220962765708028979009321882992776737158129403741997132159334537412652459428925720469577604048426709772388749995075187 : Int) * 1099511627776 ≤ (3902977607681 : Int) * 77128224172402254226900777158160835600929742704347843005976843855809653713075961685265008741000325769185411598182402840501720720097895351368427746006715596800000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 22949932681811924692269459722651391020800314657774699577124440510392607344593559088282328491914336026951852578601428414587746688744534909079501299420503939833044969158122405888 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS001G034082F03LogY * q11EdgeS001G034082F03LogH0)) + ((2 : Rat) * ((q11EdgeS001G034082F03LogY * q11EdgeS001G034082F03LogP6) / ((1 : Rat) - (q11EdgeS001G034082F03LogY ^ 2))))) + ((q11EdgeS001G034082F03LogUp - q11EdgeS001G034082F03LogDown) / q11EdgeS001G034082F03LogDown)) + ((q11EdgeS001G034082F03LogK : Rat) * L2.hi))) = N3.frac (3902977607681) 1099511627776 := root129_rup_cert (3902977607681 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS001G034082F03LogPositive.lo = N3.frac (3902977607679) (1099511627776) := rfl
  have hBridge121 : q11EdgeS001G034082F03LogPositive.hi = N3.frac (3902977607681) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (3902977607679 : Int) * 1099511627776 = (3902977607679 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS001G034082F03LogY * q11EdgeS001G034082F03LogH0)) - ((2 : Rat) * ((q11EdgeS001G034082F03LogY * q11EdgeS001G034082F03LogP6) / ((1 : Rat) - (q11EdgeS001G034082F03LogY ^ 2))))) + ((q11EdgeS001G034082F03LogK : Rat) * L2.lo))) = q11EdgeS001G034082F03LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (3902977607681 : Int) * 1099511627776 = (3902977607681 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS001G034082F03LogY * q11EdgeS001G034082F03LogH0)) + ((2 : Rat) * ((q11EdgeS001G034082F03LogY * q11EdgeS001G034082F03LogP6) / ((1 : Rat) - (q11EdgeS001G034082F03LogY ^ 2))))) + ((q11EdgeS001G034082F03LogUp - q11EdgeS001G034082F03LogDown) / q11EdgeS001G034082F03LogDown)) + ((q11EdgeS001G034082F03LogK : Rat) * L2.hi))) = q11EdgeS001G034082F03LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS001G034082F03LogValue : QI := ⟨((3902977607679 : Rat) / 1099511627776), ((3902977607681 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G034082F03LogValue_exact : logI q11EdgeS001G034082F03LogArgument = q11EdgeS001G034082F03LogValue := by
  refine q11LogI082_exact q11EdgeS001G034082F03LogArgument q11EdgeS001G034082F03LogK q11EdgeS001G034082F03LogPositive q11EdgeS001G034082F03LogValue q11EdgeS001G034082F03LogK_exact q11EdgeS001G034082F03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G034082F03LogArgument = N3.frac (1401292921126760012900334571957895945818041) (40262203449071947362832730078226025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (40262203449071947362832730078226025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40262203449071947362832730078226024999999 rfl
  have hInt7 : (0 : Int) * 40262203449071947362832730078226025000000 < (1401292921126760012900334571957895945818041 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1401292921126760012900334571957895945818040 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G034082F03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G034082F03LogPositive.lo = N3.frac (3902977607679) (1099511627776) := rfl
  have hBridge10 : q11EdgeS001G034082F03LogPositive.hi = N3.frac (3902977607681) (1099511627776) := rfl
  have hBridge11 : q11EdgeS001G034082F03LogValue.lo = N3.frac (3902977607679) (1099511627776) := rfl
  have hBridge12 : q11EdgeS001G034082F03LogValue.hi = N3.frac (3902977607681) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3902977607679 : Int) * 1099511627776 = (3902977607679 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS001G034082F03LogPositive.lo = q11EdgeS001G034082F03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3902977607681 : Int) * 1099511627776 = (3902977607681 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS001G034082F03LogPositive.hi = q11EdgeS001G034082F03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G034082F03AtanMagnitude : Rat := ((394490745359437691143 : Rat) / 8732999730000000000)
def q11EdgeS001G034082F03AtanReduced : Rat := ((8732999730000000000 : Rat) / 394490745359437691143)
def q11EdgeS001G034082F03AtanRatio : Rat := ((8732999730000000000 : Rat) / 394490745359437691143)
def q11EdgeS001G034082F03AtanDown : Rat := ((24340329555 : Rat) / 1099511627776)
def q11EdgeS001G034082F03AtanUp : Rat := ((6085082389 : Rat) / 274877906944)
def q11EdgeS001G034082F03AtanIndex : Nat := 0
theorem q11EdgeS001G034082F03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G034082F03AtanArgument = q11EdgeS001G034082F03AtanMagnitude := by
  have hBridge1 : q11EdgeS001G034082F03AtanArgument = N3.frac (394490745359437691143) (8732999730000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (8732999730000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8732999729999999999 rfl
  have hInt5 : (0 : Int) * 8732999730000000000 ≤ (394490745359437691143 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 394490745359437691143 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G034082F03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G034082F03AtanMagnitude = N3.frac (394490745359437691143) (8732999730000000000) := rfl
  have hInt8 : (8732999730000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (8732999730000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (394490745359437691143 : Int) * 8732999730000000000 = (394490745359437691143 : Int) * 8732999730000000000 := rfl
  have hBridge11 : q11EdgeS001G034082F03AtanArgument = q11EdgeS001G034082F03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G034082F03AtanReduced_exact : q11AtanPArg082 q11EdgeS001G034082F03AtanMagnitude = q11EdgeS001G034082F03AtanReduced := by
  have hBridge1 : q11EdgeS001G034082F03AtanMagnitude = N3.frac (394490745359437691143) (8732999730000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (8732999730000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8732999729999999999 rfl
  have hInt5 : (1 : Int) * 8732999730000000000 < (394490745359437691143 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 385757745629437691142 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G034082F03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (8732999730000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (394490745359437691143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (394490745359437691143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 8732999730000000000 * (394490745359437691143 : Int) = (8732999730000000000 : Int) * 1 * (394490745359437691143 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G034082F03AtanMagnitude) = N3.frac (8732999730000000000) (394490745359437691143) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G034082F03AtanReduced = N3.frac (8732999730000000000) (394490745359437691143) := rfl
  have hInt14 : (394490745359437691143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (394490745359437691143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (8732999730000000000 : Int) * 394490745359437691143 = (8732999730000000000 : Int) * 394490745359437691143 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G034082F03AtanMagnitude) = q11EdgeS001G034082F03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G034082F03AtanIndex_exact : atIdx q11EdgeS001G034082F03AtanReduced = q11EdgeS001G034082F03AtanIndex := by
  have hBridge1 : q11EdgeS001G034082F03AtanReduced = N3.frac (8732999730000000000) (394490745359437691143) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (394490745359437691143 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 394490745359437691142 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (8732999730000000000 : Int) * 8 < (1 : Int) * 394490745359437691143 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 324626747519437691142 rfl
  have hBridge13 : q11EdgeS001G034082F03AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G034082F03AtanIndex]
theorem q11EdgeS001G034082F03AtanRatio_exact : (q11EdgeS001G034082F03AtanReduced - (q11EdgeS001G034082F03AtanIndex : Rat) / 4) / (1 + q11EdgeS001G034082F03AtanReduced * ((q11EdgeS001G034082F03AtanIndex : Rat) / 4)) = q11EdgeS001G034082F03AtanRatio := by
  have hBridge1 : q11EdgeS001G034082F03AtanReduced = N3.frac (8732999730000000000) (394490745359437691143) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G034082F03AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G034082F03AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G034082F03AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G034082F03AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (394490745359437691143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (394490745359437691143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((8732999730000000000 : Int) * 1 - (0 : Int) * 394490745359437691143) * (394490745359437691143 : Int) = (8732999730000000000 : Int) * 394490745359437691143 * 1 := rfl
  have hBridge16 : (q11EdgeS001G034082F03AtanReduced - ((q11EdgeS001G034082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (8732999730000000000) (394490745359437691143) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (394490745359437691143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (8732999730000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 394490745359437691143 * 1 := rfl
  have hBridge22 : (q11EdgeS001G034082F03AtanReduced * ((q11EdgeS001G034082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G034082F03AtanReduced * ((q11EdgeS001G034082F03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (394490745359437691143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (394490745359437691143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (8732999730000000000 : Int) * 1 * (394490745359437691143 : Int) = (8732999730000000000 : Int) * 394490745359437691143 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G034082F03AtanReduced - ((q11EdgeS001G034082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G034082F03AtanReduced * ((q11EdgeS001G034082F03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (8732999730000000000) (394490745359437691143) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G034082F03AtanRatio = N3.frac (8732999730000000000) (394490745359437691143) := rfl
  have hInt35 : (394490745359437691143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (394490745359437691143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (8732999730000000000 : Int) * 394490745359437691143 = (8732999730000000000 : Int) * 394490745359437691143 := rfl
  have hBridge38 : ((q11EdgeS001G034082F03AtanReduced - ((q11EdgeS001G034082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G034082F03AtanReduced * ((q11EdgeS001G034082F03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G034082F03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G034082F03AtanDown_exact : rdn q11EdgeS001G034082F03AtanRatio = q11EdgeS001G034082F03AtanDown := by
  have hBridge1 : q11EdgeS001G034082F03AtanRatio = N3.frac (8732999730000000000) (394490745359437691143) := rfl
  have hInt2 : 0 < (394490745359437691143 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (24340329555 : Int) * 394490745359437691143 ≤ (8732999730000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 53368168571075368635 rfl
  have hInt4 : (8732999730000000000 : Int) * 1099511627776 < ((24340329555 : Int)+1) * 394490745359437691143 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 341122576788362322507 rfl
  have hBridge5 : (rdn q11EdgeS001G034082F03AtanRatio) = N3.frac (24340329555) 1099511627776 := root129_rdn_cert (24340329555 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G034082F03AtanDown = N3.frac (24340329555) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (24340329555 : Int) * 1099511627776 = (24340329555 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G034082F03AtanRatio) = q11EdgeS001G034082F03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G034082F03AtanUp_exact : rup q11EdgeS001G034082F03AtanRatio = q11EdgeS001G034082F03AtanUp := by
  have hBridge1 : q11EdgeS001G034082F03AtanRatio = N3.frac (8732999730000000000) (394490745359437691143) := rfl
  have hInt2 : 0 < (394490745359437691143 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((24340329556 : Int)-1) * 394490745359437691143 < (8732999730000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 53368168571075368634 rfl
  have hInt4 : (8732999730000000000 : Int) * 1099511627776 ≤ (24340329556 : Int) * 394490745359437691143 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 341122576788362322508 rfl
  have hBridge5 : (rup q11EdgeS001G034082F03AtanRatio) = N3.frac (24340329556) 1099511627776 := root129_rup_cert (24340329556 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G034082F03AtanUp = N3.frac (6085082389) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (24340329556 : Int) * 274877906944 = (6085082389 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G034082F03AtanRatio) = q11EdgeS001G034082F03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G034082F03AtanH0 : Rat := ((198800769788104407337387325461649905756738635050167397652750924991731804984144879421984271563836463984199017157289803382977 : Rat) / (77 * 2 ^ 400))
def q11EdgeS001G034082F03AtanH1 : Rat := ((164422657847169172659843805993425986815219541193987945454058538631804400779153680707169901580060597 : Rat) / (231 * 2 ^ 320))
def q11EdgeS001G034082F03AtanH2 : Rat := ((135999619335090946154154241838442137984778074898306141479011740315487093877 : Rat) / (385 * 2 ^ 240))
def q11EdgeS001G034082F03AtanH3 : Rat := ((16070392721324904495544653350837088896586710689911 : Rat) / (77 * 2 ^ 160))
def q11EdgeS001G034082F03AtanH4 : Rat := ((13292851950975306863285711 : Rat) / (99 * 2 ^ 80))
def q11EdgeS001G034082F03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G034082F03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G034082F03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G034082F03AtanP1 : Rat := ((592451642846006498025 : Rat) / (1 * 2 ^ 80))
def q11EdgeS001G034082F03AtanP2 : Rat := ((350998949110932042510889008800524328900625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS001G034082F03AtanP3 : Rat := ((207949904037993520483784800672020727382918329353281054483765625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS001G034082F03AtanP4 : Rat := ((123200262276978661675796644344909266410303249150684117837151274821796030621125390625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS001G034082F03AtanP5 : Rat := ((72990197785054889353496423742223506210082714389410325628191087434961102984720033370296613557066416015625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS001G034082F03AtanP6 : Rat := ((43243162589410713875893673311563466724680674911452091976347796970089123765796507368721393245589234962442626011966679931640625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS001G034082F03AtanH6_exact : hsum (-q11EdgeS001G034082F03AtanDown ^ 2) 6 0 = q11EdgeS001G034082F03AtanH6 := by
  have hBridge1 : q11EdgeS001G034082F03AtanDown = N3.frac (24340329555) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (24340329555 : Int) * (24340329555 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (592451642846006498025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G034082F03AtanDown * q11EdgeS001G034082F03AtanDown) = N3.frac (592451642846006498025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G034082F03AtanDown ^ 2) = (q11EdgeS001G034082F03AtanDown * q11EdgeS001G034082F03AtanDown) := pow_two q11EdgeS001G034082F03AtanDown
  have hBridge8 : (q11EdgeS001G034082F03AtanDown ^ 2) = N3.frac (592451642846006498025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G034082F03AtanDown ^ 2)) = N3.frac (-592451642846006498025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (592451642846006498025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G034082F03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G034082F03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G034082F03AtanH5_exact : hsum (-q11EdgeS001G034082F03AtanDown ^ 2) 5 1 = q11EdgeS001G034082F03AtanH5 := by
  have hBridge1 : q11EdgeS001G034082F03AtanDown = N3.frac (24340329555) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (24340329555 : Int) * (24340329555 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (592451642846006498025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G034082F03AtanDown * q11EdgeS001G034082F03AtanDown) = N3.frac (592451642846006498025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G034082F03AtanDown ^ 2) = (q11EdgeS001G034082F03AtanDown * q11EdgeS001G034082F03AtanDown) := pow_two q11EdgeS001G034082F03AtanDown
  have hBridge8 : (q11EdgeS001G034082F03AtanDown ^ 2) = N3.frac (592451642846006498025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G034082F03AtanDown ^ 2)) = N3.frac (-592451642846006498025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (592451642846006498025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G034082F03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G034082F03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-592451642846006498025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G034082F03AtanDown ^ 2)) * q11EdgeS001G034082F03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G034082F03AtanDown ^ 2)) * q11EdgeS001G034082F03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G034082F03AtanDown ^ 2)) * q11EdgeS001G034082F03AtanH6)) = q11EdgeS001G034082F03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G034082F03AtanDown ^ 2) 5 0 q11EdgeS001G034082F03AtanH6 q11EdgeS001G034082F03AtanH5 q11EdgeS001G034082F03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_07532dd69e2a5d4e : q11EdgeS001G034082F03AtanH4 = N3.frac (13292851950975306863285711) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G034082F03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G034082F03AtanH4_exact : hsum (-q11EdgeS001G034082F03AtanDown ^ 2) 4 2 = q11EdgeS001G034082F03AtanH4 := by
  have hBridge1 : q11EdgeS001G034082F03AtanDown = N3.frac (24340329555) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (24340329555 : Int) * (24340329555 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (592451642846006498025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G034082F03AtanDown * q11EdgeS001G034082F03AtanDown) = N3.frac (592451642846006498025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G034082F03AtanDown ^ 2) = (q11EdgeS001G034082F03AtanDown * q11EdgeS001G034082F03AtanDown) := pow_two q11EdgeS001G034082F03AtanDown
  have hBridge8 : (q11EdgeS001G034082F03AtanDown ^ 2) = N3.frac (592451642846006498025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G034082F03AtanDown ^ 2)) = N3.frac (-592451642846006498025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (592451642846006498025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G034082F03AtanH4 = N3.frac (13292851950975306863285711) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_07532dd69e2a5d4e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G034082F03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-592451642846006498025 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-592451642846006498025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G034082F03AtanDown ^ 2)) * q11EdgeS001G034082F03AtanH5) = N3.frac (-592451642846006498025) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-592451642846006498025 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13292851950975306863285711 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G034082F03AtanDown ^ 2)) * q11EdgeS001G034082F03AtanH5)) = N3.frac (13292851950975306863285711) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13292851950975306863285711 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13292851950975306863285711 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G034082F03AtanDown ^ 2)) * q11EdgeS001G034082F03AtanH5)) = q11EdgeS001G034082F03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G034082F03AtanDown ^ 2) 4 1 q11EdgeS001G034082F03AtanH5 q11EdgeS001G034082F03AtanH4 q11EdgeS001G034082F03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_70be2cbe6a3b5604 : q11EdgeS001G034082F03AtanH3 = N3.frac (16070392721324904495544653350837088896586710689911) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G034082F03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G034082F03AtanH3_exact : hsum (-q11EdgeS001G034082F03AtanDown ^ 2) 3 3 = q11EdgeS001G034082F03AtanH3 := by
  have hBridge1 : q11EdgeS001G034082F03AtanDown = N3.frac (24340329555) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (24340329555 : Int) * (24340329555 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (592451642846006498025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G034082F03AtanDown * q11EdgeS001G034082F03AtanDown) = N3.frac (592451642846006498025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G034082F03AtanDown ^ 2) = (q11EdgeS001G034082F03AtanDown * q11EdgeS001G034082F03AtanDown) := pow_two q11EdgeS001G034082F03AtanDown
  have hBridge8 : (q11EdgeS001G034082F03AtanDown ^ 2) = N3.frac (592451642846006498025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G034082F03AtanDown ^ 2)) = N3.frac (-592451642846006498025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (592451642846006498025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G034082F03AtanH3 = N3.frac (16070392721324904495544653350837088896586710689911) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_70be2cbe6a3b5604
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G034082F03AtanH4 = N3.frac (13292851950975306863285711) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_07532dd69e2a5d4e
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-592451642846006498025 : Int) * (13292851950975306863285711 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-875041330718229242268544148860617089792468975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G034082F03AtanDown ^ 2)) * q11EdgeS001G034082F03AtanH4) = N3.frac (-875041330718229242268544148860617089792468975) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-875041330718229242268544148860617089792468975 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16070392721324904495544653350837088896586710689911 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G034082F03AtanDown ^ 2)) * q11EdgeS001G034082F03AtanH4)) = N3.frac (16070392721324904495544653350837088896586710689911) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16070392721324904495544653350837088896586710689911 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16070392721324904495544653350837088896586710689911 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G034082F03AtanDown ^ 2)) * q11EdgeS001G034082F03AtanH4)) = q11EdgeS001G034082F03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G034082F03AtanDown ^ 2) 3 2 q11EdgeS001G034082F03AtanH4 q11EdgeS001G034082F03AtanH3 q11EdgeS001G034082F03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_f67de72f1c096455 : q11EdgeS001G034082F03AtanH2 = N3.frac (135999619335090946154154241838442137984778074898306141479011740315487093877) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G034082F03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G034082F03AtanH2_exact : hsum (-q11EdgeS001G034082F03AtanDown ^ 2) 2 4 = q11EdgeS001G034082F03AtanH2 := by
  have hBridge1 : q11EdgeS001G034082F03AtanDown = N3.frac (24340329555) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (24340329555 : Int) * (24340329555 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (592451642846006498025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G034082F03AtanDown * q11EdgeS001G034082F03AtanDown) = N3.frac (592451642846006498025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G034082F03AtanDown ^ 2) = (q11EdgeS001G034082F03AtanDown * q11EdgeS001G034082F03AtanDown) := pow_two q11EdgeS001G034082F03AtanDown
  have hBridge8 : (q11EdgeS001G034082F03AtanDown ^ 2) = N3.frac (592451642846006498025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G034082F03AtanDown ^ 2)) = N3.frac (-592451642846006498025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (592451642846006498025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G034082F03AtanH2 = N3.frac (135999619335090946154154241838442137984778074898306141479011740315487093877) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_f67de72f1c096455
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G034082F03AtanH3 = N3.frac (16070392721324904495544653350837088896586710689911) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_70be2cbe6a3b5604
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-592451642846006498025 : Int) * (16070392721324904495544653350837088896586710689911 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-9520930568929444751933143752517546787637032223303659270387436808925775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G034082F03AtanDown ^ 2)) * q11EdgeS001G034082F03AtanH3) = N3.frac (-9520930568929444751933143752517546787637032223303659270387436808925775) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-9520930568929444751933143752517546787637032223303659270387436808925775 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (135999619335090946154154241838442137984778074898306141479011740315487093877 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G034082F03AtanDown ^ 2)) * q11EdgeS001G034082F03AtanH3)) = N3.frac (135999619335090946154154241838442137984778074898306141479011740315487093877) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (135999619335090946154154241838442137984778074898306141479011740315487093877 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (135999619335090946154154241838442137984778074898306141479011740315487093877 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G034082F03AtanDown ^ 2)) * q11EdgeS001G034082F03AtanH3)) = q11EdgeS001G034082F03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G034082F03AtanDown ^ 2) 2 3 q11EdgeS001G034082F03AtanH3 q11EdgeS001G034082F03AtanH2 q11EdgeS001G034082F03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_61e60f2e565df201 : q11EdgeS001G034082F03AtanH1 = N3.frac (164422657847169172659843805993425986815219541193987945454058538631804400779153680707169901580060597) (((231 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G034082F03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G034082F03AtanH1_exact : hsum (-q11EdgeS001G034082F03AtanDown ^ 2) 1 5 = q11EdgeS001G034082F03AtanH1 := by
  have hBridge1 : q11EdgeS001G034082F03AtanDown = N3.frac (24340329555) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (24340329555 : Int) * (24340329555 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (592451642846006498025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G034082F03AtanDown * q11EdgeS001G034082F03AtanDown) = N3.frac (592451642846006498025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G034082F03AtanDown ^ 2) = (q11EdgeS001G034082F03AtanDown * q11EdgeS001G034082F03AtanDown) := pow_two q11EdgeS001G034082F03AtanDown
  have hBridge8 : (q11EdgeS001G034082F03AtanDown ^ 2) = N3.frac (592451642846006498025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G034082F03AtanDown ^ 2)) = N3.frac (-592451642846006498025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (592451642846006498025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G034082F03AtanH1 = N3.frac (164422657847169172659843805993425986815219541193987945454058538631804400779153680707169901580060597) (((231 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_61e60f2e565df201
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G034082F03AtanH2 = N3.frac (135999619335090946154154241838442137984778074898306141479011740315487093877) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_f67de72f1c096455
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((77 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-592451642846006498025 : Int) * (135999619335090946154154241838442137984778074898306141479011740315487093877 : Int) * (((77 * 2 ^ 320 : Nat) : Int) : Int) = (-16114639580301228190955127209842003062902342491439277287888390168839368651880548199393038018585 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G034082F03AtanDown ^ 2)) * q11EdgeS001G034082F03AtanH2) = N3.frac (-16114639580301228190955127209842003062902342491439277287888390168839368651880548199393038018585) (((77 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 320 : Nat) : Int) + (-16114639580301228190955127209842003062902342491439277287888390168839368651880548199393038018585 : Int) * 3) * (((231 * 2 ^ 320 : Nat) : Int) : Int) = (164422657847169172659843805993425986815219541193987945454058538631804400779153680707169901580060597 : Int) * 3 * ((77 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G034082F03AtanDown ^ 2)) * q11EdgeS001G034082F03AtanH2)) = N3.frac (164422657847169172659843805993425986815219541193987945454058538631804400779153680707169901580060597) (((231 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt31 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt32 : (164422657847169172659843805993425986815219541193987945454058538631804400779153680707169901580060597 : Int) * ((231 * 2 ^ 320 : Nat) : Int) = (164422657847169172659843805993425986815219541193987945454058538631804400779153680707169901580060597 : Int) * ((231 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G034082F03AtanDown ^ 2)) * q11EdgeS001G034082F03AtanH2)) = q11EdgeS001G034082F03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G034082F03AtanDown ^ 2) 1 4 q11EdgeS001G034082F03AtanH2 q11EdgeS001G034082F03AtanH1 q11EdgeS001G034082F03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_7917a5a9f3abc7ee : q11EdgeS001G034082F03AtanH0 = N3.frac (198800769788104407337387325461649905756738635050167397652750924991731804984144879421984271563836463984199017157289803382977) (((77 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G034082F03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G034082F03AtanH0_exact : hsum (-q11EdgeS001G034082F03AtanDown ^ 2) 0 6 = q11EdgeS001G034082F03AtanH0 := by
  have hBridge1 : q11EdgeS001G034082F03AtanDown = N3.frac (24340329555) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (24340329555 : Int) * (24340329555 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (592451642846006498025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G034082F03AtanDown * q11EdgeS001G034082F03AtanDown) = N3.frac (592451642846006498025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G034082F03AtanDown ^ 2) = (q11EdgeS001G034082F03AtanDown * q11EdgeS001G034082F03AtanDown) := pow_two q11EdgeS001G034082F03AtanDown
  have hBridge8 : (q11EdgeS001G034082F03AtanDown ^ 2) = N3.frac (592451642846006498025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G034082F03AtanDown ^ 2)) = N3.frac (-592451642846006498025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (592451642846006498025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G034082F03AtanH0 = N3.frac (198800769788104407337387325461649905756738635050167397652750924991731804984144879421984271563836463984199017157289803382977) (((77 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_7917a5a9f3abc7ee
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G034082F03AtanH1 = N3.frac (164422657847169172659843805993425986815219541193987945454058538631804400779153680707169901580060597) (((231 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_61e60f2e565df201
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt22 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-592451642846006498025 : Int) * (164422657847169172659843805993425986815219541193987945454058538631804400779153680707169901580060597 : Int) * (((77 * 2 ^ 400 : Nat) : Int) : Int) = (-32470824587554066118450782582008566648710997682812835209845461898061911151892564498420638734149036365527084611753606975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((231 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G034082F03AtanDown ^ 2)) * q11EdgeS001G034082F03AtanH1) = N3.frac (-32470824587554066118450782582008566648710997682812835209845461898061911151892564498420638734149036365527084611753606975) (((77 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 400 : Nat) : Int) + (-32470824587554066118450782582008566648710997682812835209845461898061911151892564498420638734149036365527084611753606975 : Int) * 1) * (((77 * 2 ^ 400 : Nat) : Int) : Int) = (198800769788104407337387325461649905756738635050167397652750924991731804984144879421984271563836463984199017157289803382977 : Int) * 1 * ((77 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G034082F03AtanDown ^ 2)) * q11EdgeS001G034082F03AtanH1)) = N3.frac (198800769788104407337387325461649905756738635050167397652750924991731804984144879421984271563836463984199017157289803382977) (((77 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (198800769788104407337387325461649905756738635050167397652750924991731804984144879421984271563836463984199017157289803382977 : Int) * ((77 * 2 ^ 400 : Nat) : Int) = (198800769788104407337387325461649905756738635050167397652750924991731804984144879421984271563836463984199017157289803382977 : Int) * ((77 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G034082F03AtanDown ^ 2)) * q11EdgeS001G034082F03AtanH1)) = q11EdgeS001G034082F03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G034082F03AtanDown ^ 2) 0 5 q11EdgeS001G034082F03AtanH1 q11EdgeS001G034082F03AtanH0 q11EdgeS001G034082F03AtanH1_exact hBridge33
theorem q11EdgeS001G034082F03AtanP0_exact : (q11EdgeS001G034082F03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G034082F03AtanP0 := by
  have hBridge1 : q11EdgeS001G034082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G034082F03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_3e912725d5398c93 : q11EdgeS001G034082F03AtanP1 = N3.frac (592451642846006498025) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G034082F03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G034082F03AtanP1_exact : (q11EdgeS001G034082F03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G034082F03AtanP1 := by
  have hBridge1 : q11EdgeS001G034082F03AtanP1 = N3.frac (592451642846006498025) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_3e912725d5398c93
  have hBridge2 : q11EdgeS001G034082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G034082F03AtanDown = N3.frac (24340329555) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (24340329555 : Int) * (24340329555 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (592451642846006498025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G034082F03AtanDown * q11EdgeS001G034082F03AtanDown) = N3.frac (592451642846006498025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G034082F03AtanDown ^ 2) = (q11EdgeS001G034082F03AtanDown * q11EdgeS001G034082F03AtanDown) := pow_two q11EdgeS001G034082F03AtanDown
  have hBridge10 : (q11EdgeS001G034082F03AtanDown ^ 2) = N3.frac (592451642846006498025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (592451642846006498025 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (592451642846006498025 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G034082F03AtanP0 * (q11EdgeS001G034082F03AtanDown ^ 2)) = N3.frac (592451642846006498025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (592451642846006498025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (592451642846006498025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G034082F03AtanP0 * (q11EdgeS001G034082F03AtanDown ^ 2)) = q11EdgeS001G034082F03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G034082F03AtanDown ^ 2) 0 q11EdgeS001G034082F03AtanP0 q11EdgeS001G034082F03AtanP1 q11EdgeS001G034082F03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_7c53ba37fa2b7e49 : q11EdgeS001G034082F03AtanP2 = N3.frac (350998949110932042510889008800524328900625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G034082F03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G034082F03AtanP2_exact : (q11EdgeS001G034082F03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G034082F03AtanP2 := by
  have hBridge1 : q11EdgeS001G034082F03AtanP2 = N3.frac (350998949110932042510889008800524328900625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_7c53ba37fa2b7e49
  have hBridge2 : q11EdgeS001G034082F03AtanP1 = N3.frac (592451642846006498025) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_3e912725d5398c93
  have hBridge3 : q11EdgeS001G034082F03AtanDown = N3.frac (24340329555) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (24340329555 : Int) * (24340329555 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (592451642846006498025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G034082F03AtanDown * q11EdgeS001G034082F03AtanDown) = N3.frac (592451642846006498025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G034082F03AtanDown ^ 2) = (q11EdgeS001G034082F03AtanDown * q11EdgeS001G034082F03AtanDown) := pow_two q11EdgeS001G034082F03AtanDown
  have hBridge10 : (q11EdgeS001G034082F03AtanDown ^ 2) = N3.frac (592451642846006498025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (592451642846006498025 : Int) * (592451642846006498025 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (350998949110932042510889008800524328900625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G034082F03AtanP1 * (q11EdgeS001G034082F03AtanDown ^ 2)) = N3.frac (350998949110932042510889008800524328900625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (350998949110932042510889008800524328900625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (350998949110932042510889008800524328900625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G034082F03AtanP1 * (q11EdgeS001G034082F03AtanDown ^ 2)) = q11EdgeS001G034082F03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G034082F03AtanDown ^ 2) 1 q11EdgeS001G034082F03AtanP1 q11EdgeS001G034082F03AtanP2 q11EdgeS001G034082F03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_e84a973484328b7f : q11EdgeS001G034082F03AtanP3 = N3.frac (207949904037993520483784800672020727382918329353281054483765625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G034082F03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G034082F03AtanP3_exact : (q11EdgeS001G034082F03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G034082F03AtanP3 := by
  have hBridge1 : q11EdgeS001G034082F03AtanP3 = N3.frac (207949904037993520483784800672020727382918329353281054483765625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_e84a973484328b7f
  have hBridge2 : q11EdgeS001G034082F03AtanP2 = N3.frac (350998949110932042510889008800524328900625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_7c53ba37fa2b7e49
  have hBridge3 : q11EdgeS001G034082F03AtanDown = N3.frac (24340329555) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (24340329555 : Int) * (24340329555 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (592451642846006498025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G034082F03AtanDown * q11EdgeS001G034082F03AtanDown) = N3.frac (592451642846006498025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G034082F03AtanDown ^ 2) = (q11EdgeS001G034082F03AtanDown * q11EdgeS001G034082F03AtanDown) := pow_two q11EdgeS001G034082F03AtanDown
  have hBridge10 : (q11EdgeS001G034082F03AtanDown ^ 2) = N3.frac (592451642846006498025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (350998949110932042510889008800524328900625 : Int) * (592451642846006498025 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (207949904037993520483784800672020727382918329353281054483765625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G034082F03AtanP2 * (q11EdgeS001G034082F03AtanDown ^ 2)) = N3.frac (207949904037993520483784800672020727382918329353281054483765625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (207949904037993520483784800672020727382918329353281054483765625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (207949904037993520483784800672020727382918329353281054483765625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G034082F03AtanP2 * (q11EdgeS001G034082F03AtanDown ^ 2)) = q11EdgeS001G034082F03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G034082F03AtanDown ^ 2) 2 q11EdgeS001G034082F03AtanP2 q11EdgeS001G034082F03AtanP3 q11EdgeS001G034082F03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_cfcac425d13c7bcc : q11EdgeS001G034082F03AtanP4 = N3.frac (123200262276978661675796644344909266410303249150684117837151274821796030621125390625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G034082F03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G034082F03AtanP4_exact : (q11EdgeS001G034082F03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G034082F03AtanP4 := by
  have hBridge1 : q11EdgeS001G034082F03AtanP4 = N3.frac (123200262276978661675796644344909266410303249150684117837151274821796030621125390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_cfcac425d13c7bcc
  have hBridge2 : q11EdgeS001G034082F03AtanP3 = N3.frac (207949904037993520483784800672020727382918329353281054483765625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_e84a973484328b7f
  have hBridge3 : q11EdgeS001G034082F03AtanDown = N3.frac (24340329555) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (24340329555 : Int) * (24340329555 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (592451642846006498025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G034082F03AtanDown * q11EdgeS001G034082F03AtanDown) = N3.frac (592451642846006498025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G034082F03AtanDown ^ 2) = (q11EdgeS001G034082F03AtanDown * q11EdgeS001G034082F03AtanDown) := pow_two q11EdgeS001G034082F03AtanDown
  have hBridge10 : (q11EdgeS001G034082F03AtanDown ^ 2) = N3.frac (592451642846006498025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (207949904037993520483784800672020727382918329353281054483765625 : Int) * (592451642846006498025 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (123200262276978661675796644344909266410303249150684117837151274821796030621125390625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G034082F03AtanP3 * (q11EdgeS001G034082F03AtanDown ^ 2)) = N3.frac (123200262276978661675796644344909266410303249150684117837151274821796030621125390625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (123200262276978661675796644344909266410303249150684117837151274821796030621125390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (123200262276978661675796644344909266410303249150684117837151274821796030621125390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G034082F03AtanP3 * (q11EdgeS001G034082F03AtanDown ^ 2)) = q11EdgeS001G034082F03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G034082F03AtanDown ^ 2) 3 q11EdgeS001G034082F03AtanP3 q11EdgeS001G034082F03AtanP4 q11EdgeS001G034082F03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_69e48d3457d49995 : q11EdgeS001G034082F03AtanP5 = N3.frac (72990197785054889353496423742223506210082714389410325628191087434961102984720033370296613557066416015625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G034082F03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G034082F03AtanP5_exact : (q11EdgeS001G034082F03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G034082F03AtanP5 := by
  have hBridge1 : q11EdgeS001G034082F03AtanP5 = N3.frac (72990197785054889353496423742223506210082714389410325628191087434961102984720033370296613557066416015625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_69e48d3457d49995
  have hBridge2 : q11EdgeS001G034082F03AtanP4 = N3.frac (123200262276978661675796644344909266410303249150684117837151274821796030621125390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_cfcac425d13c7bcc
  have hBridge3 : q11EdgeS001G034082F03AtanDown = N3.frac (24340329555) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (24340329555 : Int) * (24340329555 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (592451642846006498025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G034082F03AtanDown * q11EdgeS001G034082F03AtanDown) = N3.frac (592451642846006498025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G034082F03AtanDown ^ 2) = (q11EdgeS001G034082F03AtanDown * q11EdgeS001G034082F03AtanDown) := pow_two q11EdgeS001G034082F03AtanDown
  have hBridge10 : (q11EdgeS001G034082F03AtanDown ^ 2) = N3.frac (592451642846006498025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (123200262276978661675796644344909266410303249150684117837151274821796030621125390625 : Int) * (592451642846006498025 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (72990197785054889353496423742223506210082714389410325628191087434961102984720033370296613557066416015625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G034082F03AtanP4 * (q11EdgeS001G034082F03AtanDown ^ 2)) = N3.frac (72990197785054889353496423742223506210082714389410325628191087434961102984720033370296613557066416015625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (72990197785054889353496423742223506210082714389410325628191087434961102984720033370296613557066416015625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (72990197785054889353496423742223506210082714389410325628191087434961102984720033370296613557066416015625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G034082F03AtanP4 * (q11EdgeS001G034082F03AtanDown ^ 2)) = q11EdgeS001G034082F03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G034082F03AtanDown ^ 2) 4 q11EdgeS001G034082F03AtanP4 q11EdgeS001G034082F03AtanP5 q11EdgeS001G034082F03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_acc0a33cf43a63d2 : q11EdgeS001G034082F03AtanP6 = N3.frac (43243162589410713875893673311563466724680674911452091976347796970089123765796507368721393245589234962442626011966679931640625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS001G034082F03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G034082F03AtanP6_exact : (q11EdgeS001G034082F03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G034082F03AtanP6 := by
  have hBridge1 : q11EdgeS001G034082F03AtanP6 = N3.frac (43243162589410713875893673311563466724680674911452091976347796970089123765796507368721393245589234962442626011966679931640625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_acc0a33cf43a63d2
  have hBridge2 : q11EdgeS001G034082F03AtanP5 = N3.frac (72990197785054889353496423742223506210082714389410325628191087434961102984720033370296613557066416015625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_69e48d3457d49995
  have hBridge3 : q11EdgeS001G034082F03AtanDown = N3.frac (24340329555) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (24340329555 : Int) * (24340329555 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (592451642846006498025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G034082F03AtanDown * q11EdgeS001G034082F03AtanDown) = N3.frac (592451642846006498025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G034082F03AtanDown ^ 2) = (q11EdgeS001G034082F03AtanDown * q11EdgeS001G034082F03AtanDown) := pow_two q11EdgeS001G034082F03AtanDown
  have hBridge10 : (q11EdgeS001G034082F03AtanDown ^ 2) = N3.frac (592451642846006498025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (72990197785054889353496423742223506210082714389410325628191087434961102984720033370296613557066416015625 : Int) * (592451642846006498025 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (43243162589410713875893673311563466724680674911452091976347796970089123765796507368721393245589234962442626011966679931640625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G034082F03AtanP5 * (q11EdgeS001G034082F03AtanDown ^ 2)) = N3.frac (43243162589410713875893673311563466724680674911452091976347796970089123765796507368721393245589234962442626011966679931640625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (43243162589410713875893673311563466724680674911452091976347796970089123765796507368721393245589234962442626011966679931640625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (43243162589410713875893673311563466724680674911452091976347796970089123765796507368721393245589234962442626011966679931640625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G034082F03AtanP5 * (q11EdgeS001G034082F03AtanDown ^ 2)) = q11EdgeS001G034082F03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G034082F03AtanDown ^ 2) 5 q11EdgeS001G034082F03AtanP5 q11EdgeS001G034082F03AtanP6 q11EdgeS001G034082F03AtanP5_exact hBridge19
def q11EdgeS001G034082F03AtanSeries : QI := ⟨((76047951713277477541537849607355372236556750975596399338526250397770630671116794798416107264026987112758713148431409896281984728864073614900683029076323813305 : Rat) / (1001 * 2 ^ 520)), ((76047951716402347840566250966546063468643718207946362377079945148021269699495757312081423411295236644394358961591161180823024719378693230490812606054150748231 : Rat) / (1001 * 2 ^ 520))⟩
def q11EdgeS001G034082F03AtanShifted : QI := ⟨((76047951713277477541537849607355372236556750975596399338526250397770630671116794798416107264026987112758713148431409896281984728864073614900683029076323813305 : Rat) / (1001 * 2 ^ 520)), ((76047951716402347840566250966546063468643718207946362377079945148021269699495757312081423411295236644394358961591161180823024719378693230490812606054150748231 : Rat) / (1001 * 2 ^ 520))⟩
def q11EdgeS001G034082F03AtanPositive : QI := ⟨((507444679462398602455155847816109779501265212384663162054843467877853615896832080675365769807275740614418856815133933618558182156725987797554664359177578084800706295290093673 : Rat) / (95462799072265625 * 2 ^ 520)), ((507444679462696613311422590284339792589856709232011484881683912117361220573592621382026721227460914011680700621774085720873295606754578997699243994029712583021814398641545111 : Rat) / (95462799072265625 * 2 ^ 520))⟩
def q11EdgeS001G034082F03AtanValue : QI := ⟨((425693117891 : Rat) / 274877906944), ((851386235783 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_fc6f9c3cf9c4a832 : q11EdgeS001G034082F03AtanSeries.lo = N3.frac (76047951713277477541537849607355372236556750975596399338526250397770630671116794798416107264026987112758713148431409896281984728864073614900683029076323813305) (((1001 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G034082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_5c840211ec7d193e : q11EdgeS001G034082F03AtanSeries.hi = N3.frac (76047951716402347840566250966546063468643718207946362377079945148021269699495757312081423411295236644394358961591161180823024719378693230490812606054150748231) (((1001 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G034082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G034082F03AtanSeries_exact : atser q11EdgeS001G034082F03AtanRatio = q11EdgeS001G034082F03AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G034082F03AtanRatio q11EdgeS001G034082F03AtanDown q11EdgeS001G034082F03AtanUp q11EdgeS001G034082F03AtanH0 q11EdgeS001G034082F03AtanP6 q11EdgeS001G034082F03AtanSeries
    q11EdgeS001G034082F03AtanDown_exact q11EdgeS001G034082F03AtanUp_exact q11EdgeS001G034082F03AtanH0_exact q11EdgeS001G034082F03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G034082F03AtanDown = N3.frac (24340329555) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G034082F03AtanUp = N3.frac (6085082389) (274877906944) := rfl
  have hBridge6 : q11EdgeS001G034082F03AtanH0 = N3.frac (198800769788104407337387325461649905756738635050167397652750924991731804984144879421984271563836463984199017157289803382977) (((77 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_7917a5a9f3abc7ee
  have hBridge7 : q11EdgeS001G034082F03AtanP6 = N3.frac (43243162589410713875893673311563466724680674911452091976347796970089123765796507368721393245589234962442626011966679931640625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_acc0a33cf43a63d2
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (24340329555 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24340329555 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G034082F03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt14 : (((77 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt15 : (24340329555 : Int) * (198800769788104407337387325461649905756738635050167397652750924991731804984144879421984271563836463984199017157289803382977 : Int) * (((77 * 2 ^ 440 : Nat) : Int) : Int) = (4838876252430148793339967574416601220153710039121948416784690966629837783489077914996835081890394753501292390315533084982814056985235 : Int) * 1099511627776 * ((77 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G034082F03AtanDown * q11EdgeS001G034082F03AtanH0) = N3.frac (4838876252430148793339967574416601220153710039121948416784690966629837783489077914996835081890394753501292390315533084982814056985235) (((77 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (24340329555 : Int) * (43243162589410713875893673311563466724680674911452091976347796970089123765796507368721393245589234962442626011966679931640625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (1052552828426703928987063378542962972377004079484564362298476643550199750180669626422664610576393029146181564910884363215337684326171875 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G034082F03AtanDown * q11EdgeS001G034082F03AtanP6) = N3.frac (1052552828426703928987063378542962972377004079484564362298476643550199750180669626422664610576393029146181564910884363215337684326171875) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1052552828426703928987063378542962972377004079484564362298476643550199750180669626422664610576393029146181564910884363215337684326171875 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (1052552828426703928987063378542962972377004079484564362298476643550199750180669626422664610576393029146181564910884363215337684326171875 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G034082F03AtanDown * q11EdgeS001G034082F03AtanP6) / (13 : Rat)) = N3.frac (1052552828426703928987063378542962972377004079484564362298476643550199750180669626422664610576393029146181564910884363215337684326171875) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((77 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt32 : ((4838876252430148793339967574416601220153710039121948416784690966629837783489077914996835081890394753501292390315533084982814056985235 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (1052552828426703928987063378542962972377004079484564362298476643550199750180669626422664610576393029146181564910884363215337684326171875 : Int) * ((77 * 2 ^ 440 : Nat) : Int)) * (((1001 * 2 ^ 520 : Nat) : Int) : Int) = (76047951713277477541537849607355372236556750975596399338526250397770630671116794798416107264026987112758713148431409896281984728864073614900683029076323813305 : Int) * ((77 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G034082F03AtanDown * q11EdgeS001G034082F03AtanH0) - ((q11EdgeS001G034082F03AtanDown * q11EdgeS001G034082F03AtanP6) / (13 : Rat))) = N3.frac (76047951713277477541537849607355372236556750975596399338526250397770630671116794798416107264026987112758713148431409896281984728864073614900683029076323813305) (((1001 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((77 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt37 : ((4838876252430148793339967574416601220153710039121948416784690966629837783489077914996835081890394753501292390315533084982814056985235 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (1052552828426703928987063378542962972377004079484564362298476643550199750180669626422664610576393029146181564910884363215337684326171875 : Int) * ((77 * 2 ^ 440 : Nat) : Int)) * (((1001 * 2 ^ 520 : Nat) : Int) : Int) = (76047951713277477541699942742933084641620758735892015636272309026011253582910760201522838025554810235227803498460174422770496689860349806835845032462554282055 : Int) * ((77 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G034082F03AtanDown * q11EdgeS001G034082F03AtanH0) + ((q11EdgeS001G034082F03AtanDown * q11EdgeS001G034082F03AtanP6) / (13 : Rat))) = N3.frac (76047951713277477541699942742933084641620758735892015636272309026011253582910760201522838025554810235227803498460174422770496689860349806835845032462554282055) (((1001 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((6085082389 : Int) * 1099511627776 - (24340329555 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS001G034082F03AtanUp - q11EdgeS001G034082F03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt47 : ((76047951713277477541699942742933084641620758735892015636272309026011253582910760201522838025554810235227803498460174422770496689860349806835845032462554282055 : Int) * 1099511627776 + (1 : Int) * ((1001 * 2 ^ 520 : Nat) : Int)) * (((1001 * 2 ^ 520 : Nat) : Int) : Int) = (76047951716402347840566250966546063468643718207946362377079945148021269699495757312081423411295236644394358961591161180823024719378693230490812606054150748231 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G034082F03AtanDown * q11EdgeS001G034082F03AtanH0) + ((q11EdgeS001G034082F03AtanDown * q11EdgeS001G034082F03AtanP6) / (13 : Rat))) + (q11EdgeS001G034082F03AtanUp - q11EdgeS001G034082F03AtanDown)) = N3.frac (76047951716402347840566250966546063468643718207946362377079945148021269699495757312081423411295236644394358961591161180823024719378693230490812606054150748231) (((1001 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G034082F03AtanSeries.lo = N3.frac (76047951713277477541537849607355372236556750975596399338526250397770630671116794798416107264026987112758713148431409896281984728864073614900683029076323813305) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fc6f9c3cf9c4a832
  have hBridge52 : q11EdgeS001G034082F03AtanSeries.hi = N3.frac (76047951716402347840566250966546063468643718207946362377079945148021269699495757312081423411295236644394358961591161180823024719378693230490812606054150748231) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5c840211ec7d193e
  have hInt53 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt54 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt55 : (76047951713277477541537849607355372236556750975596399338526250397770630671116794798416107264026987112758713148431409896281984728864073614900683029076323813305 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) = (76047951713277477541537849607355372236556750975596399338526250397770630671116794798416107264026987112758713148431409896281984728864073614900683029076323813305 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G034082F03AtanDown * q11EdgeS001G034082F03AtanH0) - ((q11EdgeS001G034082F03AtanDown * q11EdgeS001G034082F03AtanP6) / (13 : Rat))) = q11EdgeS001G034082F03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt58 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt59 : (76047951716402347840566250966546063468643718207946362377079945148021269699495757312081423411295236644394358961591161180823024719378693230490812606054150748231 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) = (76047951716402347840566250966546063468643718207946362377079945148021269699495757312081423411295236644394358961591161180823024719378693230490812606054150748231 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G034082F03AtanDown * q11EdgeS001G034082F03AtanH0) + ((q11EdgeS001G034082F03AtanDown * q11EdgeS001G034082F03AtanP6) / (13 : Rat))) + (q11EdgeS001G034082F03AtanUp - q11EdgeS001G034082F03AtanDown)) = q11EdgeS001G034082F03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_861ae280dc26d320 : q11EdgeS001G034082F03AtanShifted.lo = N3.frac (76047951713277477541537849607355372236556750975596399338526250397770630671116794798416107264026987112758713148431409896281984728864073614900683029076323813305) (((1001 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G034082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_73df3c885e1b8a2b : q11EdgeS001G034082F03AtanShifted.hi = N3.frac (76047951716402347840566250966546063468643718207946362377079945148021269699495757312081423411295236644394358961591161180823024719378693230490812606054150748231) (((1001 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G034082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G034082F03AtanShifted_exact : atanS q11EdgeS001G034082F03AtanReduced = q11EdgeS001G034082F03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G034082F03AtanReduced q11EdgeS001G034082F03AtanRatio q11EdgeS001G034082F03AtanIndex q11EdgeS001G034082F03AtanSeries q11EdgeS001G034082F03AtanShifted
    q11EdgeS001G034082F03AtanIndex_exact q11EdgeS001G034082F03AtanRatio_exact q11EdgeS001G034082F03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G034082F03AtanSeries.lo = N3.frac (76047951713277477541537849607355372236556750975596399338526250397770630671116794798416107264026987112758713148431409896281984728864073614900683029076323813305) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fc6f9c3cf9c4a832
  have hBridge5 : q11EdgeS001G034082F03AtanSeries.hi = N3.frac (76047951716402347840566250966546063468643718207946362377079945148021269699495757312081423411295236644394358961591161180823024719378693230490812606054150748231) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5c840211ec7d193e
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt8 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt9 : ((0 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) + (76047951713277477541537849607355372236556750975596399338526250397770630671116794798416107264026987112758713148431409896281984728864073614900683029076323813305 : Int) * 1) * (((1001 * 2 ^ 520 : Nat) : Int) : Int) = (76047951713277477541537849607355372236556750975596399338526250397770630671116794798416107264026987112758713148431409896281984728864073614900683029076323813305 : Int) * 1 * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G034082F03AtanSeries.lo) = N3.frac (76047951713277477541537849607355372236556750975596399338526250397770630671116794798416107264026987112758713148431409896281984728864073614900683029076323813305) (((1001 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt13 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt14 : ((0 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) + (76047951716402347840566250966546063468643718207946362377079945148021269699495757312081423411295236644394358961591161180823024719378693230490812606054150748231 : Int) * 1) * (((1001 * 2 ^ 520 : Nat) : Int) : Int) = (76047951716402347840566250966546063468643718207946362377079945148021269699495757312081423411295236644394358961591161180823024719378693230490812606054150748231 : Int) * 1 * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G034082F03AtanSeries.hi) = N3.frac (76047951716402347840566250966546063468643718207946362377079945148021269699495757312081423411295236644394358961591161180823024719378693230490812606054150748231) (((1001 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G034082F03AtanShifted.lo = N3.frac (76047951713277477541537849607355372236556750975596399338526250397770630671116794798416107264026987112758713148431409896281984728864073614900683029076323813305) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_861ae280dc26d320
  have hBridge17 : q11EdgeS001G034082F03AtanShifted.hi = N3.frac (76047951716402347840566250966546063468643718207946362377079945148021269699495757312081423411295236644394358961591161180823024719378693230490812606054150748231) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_73df3c885e1b8a2b
  have hInt18 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt19 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt20 : (76047951713277477541537849607355372236556750975596399338526250397770630671116794798416107264026987112758713148431409896281984728864073614900683029076323813305 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) = (76047951713277477541537849607355372236556750975596399338526250397770630671116794798416107264026987112758713148431409896281984728864073614900683029076323813305 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G034082F03AtanSeries.lo) = q11EdgeS001G034082F03AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt23 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt24 : (76047951716402347840566250966546063468643718207946362377079945148021269699495757312081423411295236644394358961591161180823024719378693230490812606054150748231 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) = (76047951716402347840566250966546063468643718207946362377079945148021269699495757312081423411295236644394358961591161180823024719378693230490812606054150748231 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G034082F03AtanSeries.hi) = q11EdgeS001G034082F03AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G034082F03AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_f06714d410247505 : q11EdgeS001G034082F03AtanPositive.lo = N3.frac (507444679462398602455155847816109779501265212384663162054843467877853615896832080675365769807275740614418856815133933618558182156725987797554664359177578084800706295290093673) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G034082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_406cbb8720856340 : q11EdgeS001G034082F03AtanPositive.hi = N3.frac (507444679462696613311422590284339792589856709232011484881683912117361220573592621382026721227460914011680700621774085720873295606754578997699243994029712583021814398641545111) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G034082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G034082F03AtanPositive_exact : atanP q11EdgeS001G034082F03AtanMagnitude = q11EdgeS001G034082F03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G034082F03AtanMagnitude q11EdgeS001G034082F03AtanReduced q11EdgeS001G034082F03AtanShifted q11EdgeS001G034082F03AtanPositive
    q11EdgeS001G034082F03AtanReduced_exact q11EdgeS001G034082F03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G034082F03AtanMagnitude = N3.frac (394490745359437691143) (8732999730000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (8732999730000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8732999729999999999 rfl
  have hInt7 : (1 : Int) * 8732999730000000000 < (394490745359437691143 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 385757745629437691142 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G034082F03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G034082F03AtanShifted.lo = N3.frac (76047951713277477541537849607355372236556750975596399338526250397770630671116794798416107264026987112758713148431409896281984728864073614900683029076323813305) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_861ae280dc26d320
  have hBridge24 : q11EdgeS001G034082F03AtanShifted.hi = N3.frac (76047951716402347840566250966546063468643718207946362377079945148021269699495757312081423411295236644394358961591161180823024719378693230490812606054150748231) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_73df3c885e1b8a2b
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt32 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) - (76047951716402347840566250966546063468643718207946362377079945148021269699495757312081423411295236644394358961591161180823024719378693230490812606054150748231 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (507444679462398602455155847816109779501265212384663162054843467877853615896832080675365769807275740614418856815133933618558182156725987797554664359177578084800706295290093673 : Int) * 100000000000000000000 * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G034082F03AtanShifted.hi) = N3.frac (507444679462398602455155847816109779501265212384663162054843467877853615896832080675365769807275740614418856815133933618558182156725987797554664359177578084800706295290093673) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt42 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) - (76047951713277477541537849607355372236556750975596399338526250397770630671116794798416107264026987112758713148431409896281984728864073614900683029076323813305 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (507444679462696613311422590284339792589856709232011484881683912117361220573592621382026721227460914011680700621774085720873295606754578997699243994029712583021814398641545111 : Int) * 200000000000000000000 * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G034082F03AtanShifted.lo) = N3.frac (507444679462696613311422590284339792589856709232011484881683912117361220573592621382026721227460914011680700621774085720873295606754578997699243994029712583021814398641545111) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G034082F03AtanPositive.lo = N3.frac (507444679462398602455155847816109779501265212384663162054843467877853615896832080675365769807275740614418856815133933618558182156725987797554664359177578084800706295290093673) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f06714d410247505
  have hBridge46 : q11EdgeS001G034082F03AtanPositive.hi = N3.frac (507444679462696613311422590284339792589856709232011484881683912117361220573592621382026721227460914011680700621774085720873295606754578997699243994029712583021814398641545111) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_406cbb8720856340
  have hInt47 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (507444679462398602455155847816109779501265212384663162054843467877853615896832080675365769807275740614418856815133933618558182156725987797554664359177578084800706295290093673 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (507444679462398602455155847816109779501265212384663162054843467877853615896832080675365769807275740614418856815133933618558182156725987797554664359177578084800706295290093673 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G034082F03AtanShifted.hi) = q11EdgeS001G034082F03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (507444679462696613311422590284339792589856709232011484881683912117361220573592621382026721227460914011680700621774085720873295606754578997699243994029712583021814398641545111 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (507444679462696613311422590284339792589856709232011484881683912117361220573592621382026721227460914011680700621774085720873295606754578997699243994029712583021814398641545111 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G034082F03AtanShifted.lo) = q11EdgeS001G034082F03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G034082F03AtanValue_exact : atanI q11EdgeS001G034082F03AtanArgument = q11EdgeS001G034082F03AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G034082F03AtanArgument q11EdgeS001G034082F03AtanMagnitude q11EdgeS001G034082F03AtanPositive q11EdgeS001G034082F03AtanValue
    q11EdgeS001G034082F03AtanMagnitude_exact q11EdgeS001G034082F03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G034082F03AtanArgument = N3.frac (394490745359437691143) (8732999730000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (8732999730000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8732999729999999999 rfl
  have hInt7 : (0 : Int) * 8732999730000000000 ≤ (394490745359437691143 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 394490745359437691143 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G034082F03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G034082F03AtanPositive.lo = N3.frac (507444679462398602455155847816109779501265212384663162054843467877853615896832080675365769807275740614418856815133933618558182156725987797554664359177578084800706295290093673) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f06714d410247505
  have hBridge10 : q11EdgeS001G034082F03AtanPositive.hi = N3.frac (507444679462696613311422590284339792589856709232011484881683912117361220573592621382026721227460914011680700621774085720873295606754578997699243994029712583021814398641545111) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_406cbb8720856340
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1702772471564 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) ≤ (507444679462398602455155847816109779501265212384663162054843467877853615896832080675365769807275740614418856815133933618558182156725987797554664359177578084800706295290093673 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 222483557959298157690481446685468266608873039602493878066073325925822404049468184492400036650593514118181145154291148762268686850250642539574288367312336888901416527748661248 rfl
  have hInt13 : (507444679462398602455155847816109779501265212384663162054843467877853615896832080675365769807275740614418856815133933618558182156725987797554664359177578084800706295290093673 : Int) * 1099511627776 < ((1702772471564 : Int)+1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 105182841891105643497838841966974408528012829206416907361204140020600588970639738451415299591229492012622611926877614345753960529992485305063897244384200711098583472251338751 rfl
  have hBridge14 : (rdn q11EdgeS001G034082F03AtanPositive.lo) = N3.frac (1702772471564) 1099511627776 := root129_rdn_cert (1702772471564 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1702772471566 : Int)-1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) < (507444679462696613311422590284339792589856709232011484881683912117361220573592621382026721227460914011680700621774085720873295606754578997699243994029712583021814398641545111 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 222483559777659938198730814648047585212313791396457721450764686855091841976052283293243645772952293121355223569841273181293583681043675554466205962791346367319828135344603135 rfl
  have hInt17 : (507444679462696613311422590284339792589856709232011484881683912117361220573592621382026721227460914011680700621774085720873295606754578997699243994029712583021814398641545111 : Int) * 1099511627776 ≤ (1702772471566 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 105182840072743862989589474004395089924572077412453063976512779091331151044055639650571690468870713009448533511327489926729063699199452290171979648905191232680171864655396864 rfl
  have hBridge18 : (rup q11EdgeS001G034082F03AtanPositive.hi) = N3.frac (1702772471566) 1099511627776 := root129_rup_cert (1702772471566 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G034082F03AtanValue.lo = N3.frac (425693117891) (274877906944) := rfl
  have hBridge20 : q11EdgeS001G034082F03AtanValue.hi = N3.frac (851386235783) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1702772471564 : Int) * 274877906944 = (425693117891 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G034082F03AtanPositive.lo) = q11EdgeS001G034082F03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1702772471566 : Int) * 549755813888 = (851386235783 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G034082F03AtanPositive.hi) = q11EdgeS001G034082F03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G034082F03 : EV := ⟨⟨((2623670523475 : Rat) / 549755813888), ((5247341046957 : Rat) / 1099511627776)⟩, ⟨((3902977607679 : Rat) / 2199023255552), ((3902977607681 : Rat) / 2199023255552)⟩, ⟨((425693117891 : Rat) / 274877906944), ((851386235783 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS001G034082F03AtU_exact : edge q11EdgeS001G034082F03U q11EdgeS001G034082Y = q11EdgeS001G034082F03 := by
  refine q11Edge082_exact q11EdgeS001G034082F03U q11EdgeS001G034082Y q11EdgeS001G034082F03LogArgument q11EdgeS001G034082F03AtanArgument q11EdgeS001G034082F03LogValue q11EdgeS001G034082F03AtanValue q11EdgeS001G034082F03
    q11EdgeS001G034082F03LogArgument_exact q11EdgeS001G034082F03AtanArgument_exact q11EdgeS001G034082F03LogValue_exact q11EdgeS001G034082F03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G034082F03U = N3.frac (1183472236078313073429) (200654437900266605000) := rfl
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
  have hInt18 : (0 : Int) * 200654437900266605000 ≤ (1183472236078313073429 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1183472236078313073429 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G034082F03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (40130887580053321 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40130887580053320 rfl
  have hInt22 : (0 : Int) * 40130887580053321 ≤ (5239799838000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5239799838000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G034082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G034082F03LogValue.lo = N3.frac (3902977607679) (1099511627776) := rfl
  have hBridge25 : q11EdgeS001G034082F03LogValue.hi = N3.frac (3902977607681) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (3902977607679 : Int) * (2199023255552 : Int) = (3902977607679 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G034082F03LogValue.lo) = N3.frac (3902977607679) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (3902977607681 : Int) * (2199023255552 : Int) = (3902977607681 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G034082F03LogValue.hi) = N3.frac (3902977607681) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G034082F03AtanValue.lo = N3.frac (425693117891) (274877906944) := rfl
  have hBridge37 : q11EdgeS001G034082F03AtanValue.hi = N3.frac (851386235783) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((3902977607679 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1703954352127 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G034082F03LogValue.lo) - (1 : Rat)) = N3.frac (1703954352127) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (200654437900266605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (441243775272400884815846440960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1183472236078313073429 : Int) * (1703954352127 : Int) * (441243775272400884815846440960000 : Int) = (2016582667287113948269785873333483 : Int) * 200654437900266605000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS001G034082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G034082F03LogValue.lo) - (1 : Rat))) = N3.frac (2016582667287113948269785873333483) (441243775272400884815846440960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (40130887580053321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (86180424857890797815595008 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (5239799838000000 : Int) * (425693117891 : Int) * (86180424857890797815595008 : Int) = (17426146329398255481703125 : Int) * 40130887580053321 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS001G034082Y * q11EdgeS001G034082F03AtanValue.lo) = N3.frac (17426146329398255481703125) (86180424857890797815595008) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (441243775272400884815846440960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (86180424857890797815595008 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (441243775272400884815846440960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((2016582667287113948269785873333483 : Int) * 86180424857890797815595008 + (17426146329398255481703125 : Int) * 441243775272400884815846440960000) * (441243775272400884815846440960000 : Int) = (2105804536493633016336105873333483 : Int) * 441243775272400884815846440960000 * 86180424857890797815595008 := rfl
  have hBridge57 : ((q11EdgeS001G034082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G034082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS001G034082Y * q11EdgeS001G034082F03AtanValue.lo)) = N3.frac (2105804536493633016336105873333483) (441243775272400884815846440960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((3902977607681 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1703954352129 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G034082F03LogValue.hi) - (1 : Rat)) = N3.frac (1703954352129) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (200654437900266605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (441243775272400884815846440960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (1183472236078313073429 : Int) * (1703954352129 : Int) * (441243775272400884815846440960000 : Int) = (2016582667289480892741942499480341 : Int) * 200654437900266605000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS001G034082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G034082F03LogValue.hi) - (1 : Rat))) = N3.frac (2016582667289480892741942499480341) (441243775272400884815846440960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (40130887580053321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (172360849715781595631190016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (5239799838000000 : Int) * (851386235783 : Int) * (172360849715781595631190016 : Int) = (34852292658837446899640625 : Int) * 40130887580053321 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS001G034082Y * q11EdgeS001G034082F03AtanValue.hi) = N3.frac (34852292658837446899640625) (172360849715781595631190016) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (441243775272400884815846440960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (172360849715781595631190016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (441243775272400884815846440960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((2016582667289480892741942499480341 : Int) * 172360849715781595631190016 + (34852292658837446899640625 : Int) * 441243775272400884815846440960000) * (441243775272400884815846440960000 : Int) = (2105804536496104756805022499480341 : Int) * 441243775272400884815846440960000 * 172360849715781595631190016 := rfl
  have hBridge77 : ((q11EdgeS001G034082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G034082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS001G034082Y * q11EdgeS001G034082F03AtanValue.hi)) = N3.frac (2105804536496104756805022499480341) (441243775272400884815846440960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (441243775272400884815846440960000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (5247341046950 : Int) * 441243775272400884815846440960000 ≤ (2105804536493633016336105873333483 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 149052881998546852494201541623808 rfl
  have hInt80 : (2105804536493633016336105873333483 : Int) * 1099511627776 < ((5247341046950 : Int)+1) * 441243775272400884815846440960000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 292190893273854032321644899336191 rfl
  have hBridge81 : (rdn ((q11EdgeS001G034082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G034082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS001G034082Y * q11EdgeS001G034082F03AtanValue.lo))) = N3.frac (5247341046950) 1099511627776 := root129_rdn_cert (5247341046950 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (441243775272400884815846440960000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((5247341046957 : Int)-1) * 441243775272400884815846440960000 < (2105804536496104756805022499480341 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 219297616782474689561005303791615 rfl
  have hInt84 : (2105804536496104756805022499480341 : Int) * 1099511627776 ≤ (5247341046957 : Int) * 441243775272400884815846440960000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 221946158489926195254841137168384 rfl
  have hBridge85 : (rup ((q11EdgeS001G034082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G034082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS001G034082Y * q11EdgeS001G034082F03AtanValue.hi))) = N3.frac (5247341046957) 1099511627776 := root129_rup_cert (5247341046957 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G034082F03.g.lo = N3.frac (2623670523475) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (5247341046950 : Int) * 549755813888 = (2623670523475 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G034082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G034082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS001G034082Y * q11EdgeS001G034082F03AtanValue.lo))) = q11EdgeS001G034082F03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G034082F03.g.hi = N3.frac (5247341046957) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (5247341046957 : Int) * 1099511627776 = (5247341046957 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G034082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G034082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS001G034082Y * q11EdgeS001G034082F03AtanValue.hi))) = q11EdgeS001G034082F03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G034082F03.l.lo = N3.frac (3902977607679) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (3902977607679 : Int) * 2199023255552 = (3902977607679 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G034082F03LogValue.lo) = q11EdgeS001G034082F03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G034082F03.l.hi = N3.frac (3902977607681) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (3902977607681 : Int) * 2199023255552 = (3902977607681 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G034082F03LogValue.hi) = q11EdgeS001G034082F03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G034082F03.a.lo = N3.frac (425693117891) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (425693117891 : Int) * 274877906944 = (425693117891 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS001G034082F03AtanValue.lo = q11EdgeS001G034082F03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G034082F03.a.hi = N3.frac (851386235783) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (851386235783 : Int) * 549755813888 = (851386235783 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS001G034082F03AtanValue.hi = q11EdgeS001G034082F03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G034082F03_exact : edge (q11EdgeS001G034082X + frequencyEdge 3) q11EdgeS001G034082Y = q11EdgeS001G034082F03 := by
  rw [q11EdgeS001G034082F03U_exact]
  exact q11EdgeS001G034082F03AtU_exact

end Li2Lean.P0.Q11Data
end
