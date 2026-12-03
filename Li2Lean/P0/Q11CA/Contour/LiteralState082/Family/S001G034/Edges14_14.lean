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
def q11EdgeS001G034082E0U : Rat := ((481181703427379955929 : Rat) / 200654437900266605000)
def q11EdgeS001G034082E0LogArgument : Rat := ((232222219271832659882715960903873982253041 : Rat) / 40262203449071947362832730078226025000000)
def q11EdgeS001G034082E0AtanArgument : Rat := ((481181703427379955929 : Rat) / 26198999190000000000)
theorem q11EdgeS001G034082E0U_exact : q11EdgeS001G034082X = q11EdgeS001G034082E0U := by
  have hBridge1 : q11EdgeS001G034082X = N3.frac (481181703427379955929) (200654437900266605000) := rfl
  have hBridge2 : q11EdgeS001G034082E0U = N3.frac (481181703427379955929) (200654437900266605000) := rfl
  have hInt3 : (200654437900266605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (200654437900266605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (481181703427379955929 : Int) * 200654437900266605000 = (481181703427379955929 : Int) * 200654437900266605000 := rfl
  have hBridge6 : q11EdgeS001G034082X = q11EdgeS001G034082E0U := by simpa only [hBridge1, hBridge2] using N3.eq hInt3 hInt4 hInt5
  exact hBridge6
theorem q11EdgeS001G034082E0LogArgument_exact : q11EdgeS001G034082E0U ^ 2 + q11EdgeS001G034082Y ^ 2 = q11EdgeS001G034082E0LogArgument := by
  have hBridge1 : q11EdgeS001G034082E0U = N3.frac (481181703427379955929) (200654437900266605000) := rfl
  have hInt2 : (200654437900266605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (200654437900266605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (40262203449071947362832730078226025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (481181703427379955929 : Int) * (481181703427379955929 : Int) * (40262203449071947362832730078226025000000 : Int) = (231535831713275039226615960903873982253041 : Int) * 200654437900266605000 * 200654437900266605000 := rfl
  have hBridge6 : (q11EdgeS001G034082E0U * q11EdgeS001G034082E0U) = N3.frac (231535831713275039226615960903873982253041) (40262203449071947362832730078226025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G034082E0U ^ 2) = (q11EdgeS001G034082E0U * q11EdgeS001G034082E0U) := pow_two q11EdgeS001G034082E0U
  have hBridge8 : (q11EdgeS001G034082E0U ^ 2) = N3.frac (231535831713275039226615960903873982253041) (40262203449071947362832730078226025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((231535831713275039226615960903873982253041 : Int) * 1610488137962877894513309203129041 + (27455502342304826244000000000000 : Int) * 40262203449071947362832730078226025000000) * (40262203449071947362832730078226025000000 : Int) = (232222219271832659882715960903873982253041 : Int) * 40262203449071947362832730078226025000000 * 1610488137962877894513309203129041 := rfl
  have hBridge21 : ((q11EdgeS001G034082E0U ^ 2) + (q11EdgeS001G034082Y ^ 2)) = N3.frac (232222219271832659882715960903873982253041) (40262203449071947362832730078226025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G034082E0LogArgument = N3.frac (232222219271832659882715960903873982253041) (40262203449071947362832730078226025000000) := rfl
  have hInt23 : (40262203449071947362832730078226025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (40262203449071947362832730078226025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (232222219271832659882715960903873982253041 : Int) * 40262203449071947362832730078226025000000 = (232222219271832659882715960903873982253041 : Int) * 40262203449071947362832730078226025000000 := rfl
  have hBridge26 : ((q11EdgeS001G034082E0U ^ 2) + (q11EdgeS001G034082Y ^ 2)) = q11EdgeS001G034082E0LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G034082E0AtanArgument_exact : q11EdgeS001G034082E0U / q11EdgeS001G034082Y = q11EdgeS001G034082E0AtanArgument := by
  have hBridge1 : q11EdgeS001G034082E0U = N3.frac (481181703427379955929) (200654437900266605000) := rfl
  have hBridge2 : q11EdgeS001G034082Y = N3.frac (5239799838000000) (40130887580053321) := rfl
  have hInt3 : (200654437900266605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (40130887580053321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (26198999190000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5239799838000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (481181703427379955929 : Int) * 40130887580053321 * (26198999190000000000 : Int) = (481181703427379955929 : Int) * 200654437900266605000 * (5239799838000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G034082E0U / q11EdgeS001G034082Y) = N3.frac (481181703427379955929) (26198999190000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G034082E0AtanArgument = N3.frac (481181703427379955929) (26198999190000000000) := rfl
  have hInt10 : (26198999190000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (26198999190000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (481181703427379955929 : Int) * 26198999190000000000 = (481181703427379955929 : Int) * 26198999190000000000 := rfl
  have hBridge13 : (q11EdgeS001G034082E0U / q11EdgeS001G034082Y) = q11EdgeS001G034082E0AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G034082E0LogK : Int := 3
def q11EdgeS001G034082E0LogDown : Rat := ((792713166581 : Rat) / 1099511627776)
def q11EdgeS001G034082E0LogUp : Rat := ((396356583291 : Rat) / 549755813888)
def q11EdgeS001G034082E0LogY : Rat := ((-306798461195 : Rat) / 1892224794357)
theorem q11EdgeS001G034082E0LogK_exact : logRed q11EdgeS001G034082E0LogArgument = q11EdgeS001G034082E0LogK := by
  have hBridge1 : q11EdgeS001G034082E0LogArgument = N3.frac (232222219271832659882715960903873982253041) (40262203449071947362832730078226025000000) := rfl
  have hInt2 : (40262203449071947362832730078226025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (16068305687432404608800598831142561684561 : Int) * 232222219271832659882715960903873982253041 + (-92677928355154980505718600795508338083725 : Int) * 40262203449071947362832730078226025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G034082E0LogArgument.num = (232222219271832659882715960903873982253041 : Int) ∧ q11EdgeS001G034082E0LogArgument.den = (40262203449071947362832730078226025000000 : Nat) := N3.canonical hInt2 (16068305687432404608800598831142561684561) (-92677928355154980505718600795508338083725) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 137 ≤ 232222219271832659882715960903873982253041 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (232222219271832659882715960903873982253041 : Nat) < 2 ^ (137 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 232222219271832659882715960903873982253041 = 137 := N3.log2 hInt5 hInt6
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
  have hInt21 : (232222219271832659882715960903873982253041 : Int) * 1 * (322097627592575578902661840625808200000000 : Int) = (232222219271832659882715960903873982253041 : Int) * 40262203449071947362832730078226025000000 * (8 : Int) := rfl
  have hBridge22 : (q11EdgeS001G034082E0LogArgument / pow2z (3 : Int)) = N3.frac (232222219271832659882715960903873982253041) (322097627592575578902661840625808200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt41 : (232222219271832659882715960903873982253041 : Int) * 3 ≤ (4 : Int) * 322097627592575578902661840625808200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 591723852554804335962499479791610853240877 rfl
  have hBridge42 : (q11EdgeS001G034082E0LogArgument / pow2z (3 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (322097627592575578902661840625808200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 322097627592575578902661840625808199999999 rfl
  have hInt45 : (2 : Int) * 322097627592575578902661840625808200000000 ≤ (232222219271832659882715960903873982253041 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 52471402630346821842824201460005546759123 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS001G034082E0LogArgument / pow2z (3 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (137 : Int) - 134 = 3 := rfl
  have he : (Nat.log2 q11EdgeS001G034082E0LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G034082E0LogArgument.den : Int) = 3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 232222219271832659882715960903873982253041 : Int) - (Nat.log2 40262203449071947362832730078226025000000 : Int)) = 3
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS001G034082E0LogArgument (3) he hBridge42 hBridge46
theorem q11EdgeS001G034082E0LogDown_exact : rdn (q11EdgeS001G034082E0LogArgument / pow2z q11EdgeS001G034082E0LogK) = q11EdgeS001G034082E0LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G034082E0LogK = pow2z (3 : Int) := by simp only [q11EdgeS001G034082E0LogK]
  have hBridge8 : pow2z q11EdgeS001G034082E0LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G034082E0LogArgument = N3.frac (232222219271832659882715960903873982253041) (40262203449071947362832730078226025000000) := rfl
  have hInt10 : (40262203449071947362832730078226025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (322097627592575578902661840625808200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (232222219271832659882715960903873982253041 : Int) * 1 * (322097627592575578902661840625808200000000 : Int) = (232222219271832659882715960903873982253041 : Int) * 40262203449071947362832730078226025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS001G034082E0LogArgument / pow2z q11EdgeS001G034082E0LogK) = N3.frac (232222219271832659882715960903873982253041) (322097627592575578902661840625808200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (322097627592575578902661840625808200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (792713166581 : Int) * 322097627592575578902661840625808200000000 ≤ (232222219271832659882715960903873982253041 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 189658416826514568956089557060681636066816 rfl
  have hInt18 : (232222219271832659882715960903873982253041 : Int) * 1099511627776 < ((792713166581 : Int)+1) * 322097627592575578902661840625808200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 132439210766061009946572283565126563933183 rfl
  have hBridge19 : (rdn (q11EdgeS001G034082E0LogArgument / pow2z q11EdgeS001G034082E0LogK)) = N3.frac (792713166581) 1099511627776 := root129_rdn_cert (792713166581 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G034082E0LogDown = N3.frac (792713166581) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (792713166581 : Int) * 1099511627776 = (792713166581 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G034082E0LogArgument / pow2z q11EdgeS001G034082E0LogK)) = q11EdgeS001G034082E0LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G034082E0LogUp_exact : rup (q11EdgeS001G034082E0LogArgument / pow2z q11EdgeS001G034082E0LogK) = q11EdgeS001G034082E0LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G034082E0LogK = pow2z (3 : Int) := by simp only [q11EdgeS001G034082E0LogK]
  have hBridge8 : pow2z q11EdgeS001G034082E0LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G034082E0LogArgument = N3.frac (232222219271832659882715960903873982253041) (40262203449071947362832730078226025000000) := rfl
  have hInt10 : (40262203449071947362832730078226025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (322097627592575578902661840625808200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (232222219271832659882715960903873982253041 : Int) * 1 * (322097627592575578902661840625808200000000 : Int) = (232222219271832659882715960903873982253041 : Int) * 40262203449071947362832730078226025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS001G034082E0LogArgument / pow2z q11EdgeS001G034082E0LogK) = N3.frac (232222219271832659882715960903873982253041) (322097627592575578902661840625808200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (322097627592575578902661840625808200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((792713166582 : Int)-1) * 322097627592575578902661840625808200000000 < (232222219271832659882715960903873982253041 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 189658416826514568956089557060681636066815 rfl
  have hInt18 : (232222219271832659882715960903873982253041 : Int) * 1099511627776 ≤ (792713166582 : Int) * 322097627592575578902661840625808200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 132439210766061009946572283565126563933184 rfl
  have hBridge19 : (rup (q11EdgeS001G034082E0LogArgument / pow2z q11EdgeS001G034082E0LogK)) = N3.frac (792713166582) 1099511627776 := root129_rup_cert (792713166582 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G034082E0LogUp = N3.frac (396356583291) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (792713166582 : Int) * 549755813888 = (396356583291 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G034082E0LogArgument / pow2z q11EdgeS001G034082E0LogK)) = q11EdgeS001G034082E0LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G034082E0LogY_exact : logCoordinate q11EdgeS001G034082E0LogDown = q11EdgeS001G034082E0LogY := by
  have hBridge1 : q11EdgeS001G034082E0LogDown = N3.frac (792713166581) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((792713166581 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-306798461195 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS001G034082E0LogDown - (1 : Rat)) = N3.frac (-306798461195) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((792713166581 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1892224794357 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS001G034082E0LogDown + (1 : Rat)) = N3.frac (1892224794357) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1892224794357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1892224794357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-306798461195 : Int) * 1099511627776 * (1892224794357 : Int) = (-306798461195 : Int) * 1099511627776 * (1892224794357 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G034082E0LogDown - (1 : Rat)) / (q11EdgeS001G034082E0LogDown + (1 : Rat))) = N3.frac (-306798461195) (1892224794357) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G034082E0LogDown = ((q11EdgeS001G034082E0LogDown - (1 : Rat)) / (q11EdgeS001G034082E0LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G034082E0LogDown = N3.frac (-306798461195) (1892224794357) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G034082E0LogY = N3.frac (-306798461195) (1892224794357) := rfl
  have hInt23 : (1892224794357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1892224794357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-306798461195 : Int) * 1892224794357 = (-306798461195 : Int) * 1892224794357 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G034082E0LogDown = q11EdgeS001G034082E0LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G034082E0LogH0 : Rat := ((45715943210139245940840263089514197947830857668364907180056871812950327464979939889002714572918307094898315342094652321305148 : Rat) / 45312498949987691279925721013551918476182184869895774591191333054682455009402580256475220239088144133350836844438861244303173)
def q11EdgeS001G034082E0LogH1 : Rat := ((4286246930312156846801566820035434859722884177842426354261203258313846359154363498527183388231209199 : Rat) / 12655303244400832858297216962889884676524656785164758905226079210788246478287320527221906625170322477)
def q11EdgeS001G034082E0LogH2 : Rat := ((3602247139919036016196486215995309774858298228152235785603582007037405713248 : Rat) / 17672463880717590765557182215320819264216081421729778634580876760561063421865)
def q11EdgeS001G034082E0LogH3 : Rat := ((143966323198636065306396263541212495481624469451911 : Rat) / 987146569572555486824097911973870904681071455801277)
def q11EdgeS001G034082E0LogH4 : Rat := ((4470309895366431068547796 : Rat) / 39385661396173300329477939)
def q11EdgeS001G034082E0LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G034082E0LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G034082E0LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G034082E0LogP1 : Rat := ((94125295791619920828025 : Rat) / 3580514672379390939043449)
def q11EdgeS001G034082E0LogP2 : Rat := ((8859571307859942778291093836518569201625400625 : Rat) / 12820085319124097231481791064595726034819109815601)
def q11EdgeS001G034082E0LogP3 : Rat := ((833909769939266069988098608781094657652711117209761150906322352515625 : Rat) / 45902503586279456533914759000833296790171640056440983466443835741717047849)
def q11EdgeS001G034082E0LogP4 : Rat := ((78492003759055136978158776477263934311782242396580811500184977122810500406213427191750390625 : Rat) / 164354587589621205951911908608959541253566971235905959808130898841405798419315851002881904222991201)
def q11EdgeS001G034082E0LogP5 : Rat := ((7388083071098007490710871615592250788526603932704458865709705059993127597434202856226332419257501311980367197265625 : Rat) / 588474012337502484154879493682492447742625777531113955729757572138733181940293250084093769338807066666893984992712483692249)
def q11EdgeS001G034082E0LogP6 : Rat := ((695405504400159664788847037426615789145327001848107920799221705428862848175768988463611474905792583605877646096435992606956829765869140625 : Rat) / 2107039835488398368496384807262500016645755612986055293419459226834099103229041866827304491048272406714499262281545198357105251276300899835755526801)
theorem q11EdgeS001G034082E0LogH6_exact : hsum (q11EdgeS001G034082E0LogY ^ 2) 6 0 = q11EdgeS001G034082E0LogH6 := by
  have hBridge1 : q11EdgeS001G034082E0LogY = N3.frac (-306798461195) (1892224794357) := rfl
  have hInt2 : (1892224794357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1892224794357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3580514672379390939043449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-306798461195 : Int) * (-306798461195 : Int) * (3580514672379390939043449 : Int) = (94125295791619920828025 : Int) * 1892224794357 * 1892224794357 := rfl
  have hBridge6 : (q11EdgeS001G034082E0LogY * q11EdgeS001G034082E0LogY) = N3.frac (94125295791619920828025) (3580514672379390939043449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G034082E0LogY ^ 2) = (q11EdgeS001G034082E0LogY * q11EdgeS001G034082E0LogY) := pow_two q11EdgeS001G034082E0LogY
  have hBridge8 : (q11EdgeS001G034082E0LogY ^ 2) = N3.frac (94125295791619920828025) (3580514672379390939043449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G034082E0LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G034082E0LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G034082E0LogH5_exact : hsum (q11EdgeS001G034082E0LogY ^ 2) 5 1 = q11EdgeS001G034082E0LogH5 := by
  have hBridge1 : q11EdgeS001G034082E0LogY = N3.frac (-306798461195) (1892224794357) := rfl
  have hInt2 : (1892224794357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1892224794357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3580514672379390939043449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-306798461195 : Int) * (-306798461195 : Int) * (3580514672379390939043449 : Int) = (94125295791619920828025 : Int) * 1892224794357 * 1892224794357 := rfl
  have hBridge6 : (q11EdgeS001G034082E0LogY * q11EdgeS001G034082E0LogY) = N3.frac (94125295791619920828025) (3580514672379390939043449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G034082E0LogY ^ 2) = (q11EdgeS001G034082E0LogY * q11EdgeS001G034082E0LogY) := pow_two q11EdgeS001G034082E0LogY
  have hBridge8 : (q11EdgeS001G034082E0LogY ^ 2) = N3.frac (94125295791619920828025) (3580514672379390939043449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G034082E0LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G034082E0LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3580514672379390939043449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (94125295791619920828025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3580514672379390939043449 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G034082E0LogY ^ 2) * q11EdgeS001G034082E0LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G034082E0LogY ^ 2) * q11EdgeS001G034082E0LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G034082E0LogY ^ 2) * q11EdgeS001G034082E0LogH6)) = q11EdgeS001G034082E0LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G034082E0LogY ^ 2) 5 0 q11EdgeS001G034082E0LogH6 q11EdgeS001G034082E0LogH5 q11EdgeS001G034082E0LogH6_exact hBridge32
theorem q11EdgeS001G034082E0LogH4_exact : hsum (q11EdgeS001G034082E0LogY ^ 2) 4 2 = q11EdgeS001G034082E0LogH4 := by
  have hBridge1 : q11EdgeS001G034082E0LogY = N3.frac (-306798461195) (1892224794357) := rfl
  have hInt2 : (1892224794357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1892224794357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3580514672379390939043449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-306798461195 : Int) * (-306798461195 : Int) * (3580514672379390939043449 : Int) = (94125295791619920828025 : Int) * 1892224794357 * 1892224794357 := rfl
  have hBridge6 : (q11EdgeS001G034082E0LogY * q11EdgeS001G034082E0LogY) = N3.frac (94125295791619920828025) (3580514672379390939043449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G034082E0LogY ^ 2) = (q11EdgeS001G034082E0LogY * q11EdgeS001G034082E0LogY) := pow_two q11EdgeS001G034082E0LogY
  have hBridge8 : (q11EdgeS001G034082E0LogY ^ 2) = N3.frac (94125295791619920828025) (3580514672379390939043449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G034082E0LogH4 = N3.frac (4470309895366431068547796) (39385661396173300329477939) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G034082E0LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3580514672379390939043449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (39385661396173300329477939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (94125295791619920828025 : Int) * (1 : Int) * (39385661396173300329477939 : Int) = (94125295791619920828025 : Int) * 3580514672379390939043449 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G034082E0LogY ^ 2) * q11EdgeS001G034082E0LogH5) = N3.frac (94125295791619920828025) (39385661396173300329477939) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (39385661396173300329477939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (39385661396173300329477939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 39385661396173300329477939 + (94125295791619920828025 : Int) * 9) * (39385661396173300329477939 : Int) = (4470309895366431068547796 : Int) * 9 * 39385661396173300329477939 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G034082E0LogY ^ 2) * q11EdgeS001G034082E0LogH5)) = N3.frac (4470309895366431068547796) (39385661396173300329477939) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (39385661396173300329477939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (39385661396173300329477939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4470309895366431068547796 : Int) * 39385661396173300329477939 = (4470309895366431068547796 : Int) * 39385661396173300329477939 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G034082E0LogY ^ 2) * q11EdgeS001G034082E0LogH5)) = q11EdgeS001G034082E0LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G034082E0LogY ^ 2) 4 1 q11EdgeS001G034082E0LogH5 q11EdgeS001G034082E0LogH4 q11EdgeS001G034082E0LogH5_exact hBridge32
theorem q11EdgeS001G034082E0LogH3_exact : hsum (q11EdgeS001G034082E0LogY ^ 2) 3 3 = q11EdgeS001G034082E0LogH3 := by
  have hBridge1 : q11EdgeS001G034082E0LogY = N3.frac (-306798461195) (1892224794357) := rfl
  have hInt2 : (1892224794357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1892224794357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3580514672379390939043449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-306798461195 : Int) * (-306798461195 : Int) * (3580514672379390939043449 : Int) = (94125295791619920828025 : Int) * 1892224794357 * 1892224794357 := rfl
  have hBridge6 : (q11EdgeS001G034082E0LogY * q11EdgeS001G034082E0LogY) = N3.frac (94125295791619920828025) (3580514672379390939043449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G034082E0LogY ^ 2) = (q11EdgeS001G034082E0LogY * q11EdgeS001G034082E0LogY) := pow_two q11EdgeS001G034082E0LogY
  have hBridge8 : (q11EdgeS001G034082E0LogY ^ 2) = N3.frac (94125295791619920828025) (3580514672379390939043449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G034082E0LogH3 = N3.frac (143966323198636065306396263541212495481624469451911) (987146569572555486824097911973870904681071455801277) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G034082E0LogH4 = N3.frac (4470309895366431068547796) (39385661396173300329477939) := rfl
  have hInt19 : (3580514672379390939043449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (39385661396173300329477939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (141020938510365069546299701710552986383010207971611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (94125295791619920828025 : Int) * (4470309895366431068547796 : Int) * (141020938510365069546299701710552986383010207971611 : Int) = (420769241181570822870937404379929871230608782900 : Int) * 3580514672379390939043449 * 39385661396173300329477939 := rfl
  have hBridge23 : ((q11EdgeS001G034082E0LogY ^ 2) * q11EdgeS001G034082E0LogH4) = N3.frac (420769241181570822870937404379929871230608782900) (141020938510365069546299701710552986383010207971611) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (141020938510365069546299701710552986383010207971611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (987146569572555486824097911973870904681071455801277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 141020938510365069546299701710552986383010207971611 + (420769241181570822870937404379929871230608782900 : Int) * 7) * (987146569572555486824097911973870904681071455801277 : Int) = (143966323198636065306396263541212495481624469451911 : Int) * 7 * 141020938510365069546299701710552986383010207971611 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G034082E0LogY ^ 2) * q11EdgeS001G034082E0LogH4)) = N3.frac (143966323198636065306396263541212495481624469451911) (987146569572555486824097911973870904681071455801277) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (987146569572555486824097911973870904681071455801277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (987146569572555486824097911973870904681071455801277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (143966323198636065306396263541212495481624469451911 : Int) * 987146569572555486824097911973870904681071455801277 = (143966323198636065306396263541212495481624469451911 : Int) * 987146569572555486824097911973870904681071455801277 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G034082E0LogY ^ 2) * q11EdgeS001G034082E0LogH4)) = q11EdgeS001G034082E0LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G034082E0LogY ^ 2) 3 2 q11EdgeS001G034082E0LogH4 q11EdgeS001G034082E0LogH3 q11EdgeS001G034082E0LogH4_exact hBridge32
theorem q11EdgeS001G034082E0LogH2_exact : hsum (q11EdgeS001G034082E0LogY ^ 2) 2 4 = q11EdgeS001G034082E0LogH2 := by
  have hBridge1 : q11EdgeS001G034082E0LogY = N3.frac (-306798461195) (1892224794357) := rfl
  have hInt2 : (1892224794357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1892224794357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3580514672379390939043449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-306798461195 : Int) * (-306798461195 : Int) * (3580514672379390939043449 : Int) = (94125295791619920828025 : Int) * 1892224794357 * 1892224794357 := rfl
  have hBridge6 : (q11EdgeS001G034082E0LogY * q11EdgeS001G034082E0LogY) = N3.frac (94125295791619920828025) (3580514672379390939043449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G034082E0LogY ^ 2) = (q11EdgeS001G034082E0LogY * q11EdgeS001G034082E0LogY) := pow_two q11EdgeS001G034082E0LogY
  have hBridge8 : (q11EdgeS001G034082E0LogY ^ 2) = N3.frac (94125295791619920828025) (3580514672379390939043449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G034082E0LogH2 = N3.frac (3602247139919036016196486215995309774858298228152235785603582007037405713248) (17672463880717590765557182215320819264216081421729778634580876760561063421865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G034082E0LogH3 = N3.frac (143966323198636065306396263541212495481624469451911) (987146569572555486824097911973870904681071455801277) := rfl
  have hInt19 : (3580514672379390939043449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (987146569572555486824097911973870904681071455801277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3534492776143518153111436443064163852843216284345955726916175352112212684373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (94125295791619920828025 : Int) * (143966323198636065306396263541212495481624469451911 : Int) * (3534492776143518153111436443064163852843216284345955726916175352112212684373 : Int) = (13550872755103572617009954586229184403016388761256011737481330985038605775 : Int) * 3580514672379390939043449 * 987146569572555486824097911973870904681071455801277 := rfl
  have hBridge23 : ((q11EdgeS001G034082E0LogY ^ 2) * q11EdgeS001G034082E0LogH3) = N3.frac (13550872755103572617009954586229184403016388761256011737481330985038605775) (3534492776143518153111436443064163852843216284345955726916175352112212684373) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3534492776143518153111436443064163852843216284345955726916175352112212684373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (17672463880717590765557182215320819264216081421729778634580876760561063421865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3534492776143518153111436443064163852843216284345955726916175352112212684373 + (13550872755103572617009954586229184403016388761256011737481330985038605775 : Int) * 5) * (17672463880717590765557182215320819264216081421729778634580876760561063421865 : Int) = (3602247139919036016196486215995309774858298228152235785603582007037405713248 : Int) * 5 * 3534492776143518153111436443064163852843216284345955726916175352112212684373 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G034082E0LogY ^ 2) * q11EdgeS001G034082E0LogH3)) = N3.frac (3602247139919036016196486215995309774858298228152235785603582007037405713248) (17672463880717590765557182215320819264216081421729778634580876760561063421865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (17672463880717590765557182215320819264216081421729778634580876760561063421865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (17672463880717590765557182215320819264216081421729778634580876760561063421865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3602247139919036016196486215995309774858298228152235785603582007037405713248 : Int) * 17672463880717590765557182215320819264216081421729778634580876760561063421865 = (3602247139919036016196486215995309774858298228152235785603582007037405713248 : Int) * 17672463880717590765557182215320819264216081421729778634580876760561063421865 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G034082E0LogY ^ 2) * q11EdgeS001G034082E0LogH3)) = q11EdgeS001G034082E0LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G034082E0LogY ^ 2) 2 3 q11EdgeS001G034082E0LogH3 q11EdgeS001G034082E0LogH2 q11EdgeS001G034082E0LogH3_exact hBridge32
theorem q11EdgeS001G034082E0LogH1_exact : hsum (q11EdgeS001G034082E0LogY ^ 2) 1 5 = q11EdgeS001G034082E0LogH1 := by
  have hBridge1 : q11EdgeS001G034082E0LogY = N3.frac (-306798461195) (1892224794357) := rfl
  have hInt2 : (1892224794357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1892224794357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3580514672379390939043449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-306798461195 : Int) * (-306798461195 : Int) * (3580514672379390939043449 : Int) = (94125295791619920828025 : Int) * 1892224794357 * 1892224794357 := rfl
  have hBridge6 : (q11EdgeS001G034082E0LogY * q11EdgeS001G034082E0LogY) = N3.frac (94125295791619920828025) (3580514672379390939043449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G034082E0LogY ^ 2) = (q11EdgeS001G034082E0LogY * q11EdgeS001G034082E0LogY) := pow_two q11EdgeS001G034082E0LogY
  have hBridge8 : (q11EdgeS001G034082E0LogY ^ 2) = N3.frac (94125295791619920828025) (3580514672379390939043449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G034082E0LogH1 = N3.frac (4286246930312156846801566820035434859722884177842426354261203258313846359154363498527183388231209199) (12655303244400832858297216962889884676524656785164758905226079210788246478287320527221906625170322477) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G034082E0LogH2 = N3.frac (3602247139919036016196486215995309774858298228152235785603582007037405713248) (17672463880717590765557182215320819264216081421729778634580876760561063421865) := rfl
  have hInt19 : (3580514672379390939043449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (17672463880717590765557182215320819264216081421729778634580876760561063421865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (12655303244400832858297216962889884676524656785164758905226079210788246478287320527221906625170322477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (94125295791619920828025 : Int) * (3602247139919036016196486215995309774858298228152235785603582007037405713248 : Int) * (12655303244400832858297216962889884676524656785164758905226079210788246478287320527221906625170322477 : Int) = (67812515511879227369161165738806634214665249454173385852510188051097533058589989453214513174435040 : Int) * 3580514672379390939043449 * 17672463880717590765557182215320819264216081421729778634580876760561063421865 := rfl
  have hBridge23 : ((q11EdgeS001G034082E0LogY ^ 2) * q11EdgeS001G034082E0LogH2) = N3.frac (67812515511879227369161165738806634214665249454173385852510188051097533058589989453214513174435040) (12655303244400832858297216962889884676524656785164758905226079210788246478287320527221906625170322477) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (12655303244400832858297216962889884676524656785164758905226079210788246478287320527221906625170322477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (12655303244400832858297216962889884676524656785164758905226079210788246478287320527221906625170322477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 12655303244400832858297216962889884676524656785164758905226079210788246478287320527221906625170322477 + (67812515511879227369161165738806634214665249454173385852510188051097533058589989453214513174435040 : Int) * 3) * (12655303244400832858297216962889884676524656785164758905226079210788246478287320527221906625170322477 : Int) = (4286246930312156846801566820035434859722884177842426354261203258313846359154363498527183388231209199 : Int) * 3 * 12655303244400832858297216962889884676524656785164758905226079210788246478287320527221906625170322477 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G034082E0LogY ^ 2) * q11EdgeS001G034082E0LogH2)) = N3.frac (4286246930312156846801566820035434859722884177842426354261203258313846359154363498527183388231209199) (12655303244400832858297216962889884676524656785164758905226079210788246478287320527221906625170322477) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (12655303244400832858297216962889884676524656785164758905226079210788246478287320527221906625170322477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (12655303244400832858297216962889884676524656785164758905226079210788246478287320527221906625170322477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4286246930312156846801566820035434859722884177842426354261203258313846359154363498527183388231209199 : Int) * 12655303244400832858297216962889884676524656785164758905226079210788246478287320527221906625170322477 = (4286246930312156846801566820035434859722884177842426354261203258313846359154363498527183388231209199 : Int) * 12655303244400832858297216962889884676524656785164758905226079210788246478287320527221906625170322477 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G034082E0LogY ^ 2) * q11EdgeS001G034082E0LogH2)) = q11EdgeS001G034082E0LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G034082E0LogY ^ 2) 1 4 q11EdgeS001G034082E0LogH2 q11EdgeS001G034082E0LogH1 q11EdgeS001G034082E0LogH2_exact hBridge32
theorem q11EdgeS001G034082E0LogH0_exact : hsum (q11EdgeS001G034082E0LogY ^ 2) 0 6 = q11EdgeS001G034082E0LogH0 := by
  have hBridge1 : q11EdgeS001G034082E0LogY = N3.frac (-306798461195) (1892224794357) := rfl
  have hInt2 : (1892224794357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1892224794357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3580514672379390939043449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-306798461195 : Int) * (-306798461195 : Int) * (3580514672379390939043449 : Int) = (94125295791619920828025 : Int) * 1892224794357 * 1892224794357 := rfl
  have hBridge6 : (q11EdgeS001G034082E0LogY * q11EdgeS001G034082E0LogY) = N3.frac (94125295791619920828025) (3580514672379390939043449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G034082E0LogY ^ 2) = (q11EdgeS001G034082E0LogY * q11EdgeS001G034082E0LogY) := pow_two q11EdgeS001G034082E0LogY
  have hBridge8 : (q11EdgeS001G034082E0LogY ^ 2) = N3.frac (94125295791619920828025) (3580514672379390939043449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G034082E0LogH0 = N3.frac (45715943210139245940840263089514197947830857668364907180056871812950327464979939889002714572918307094898315342094652321305148) (45312498949987691279925721013551918476182184869895774591191333054682455009402580256475220239088144133350836844438861244303173) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G034082E0LogH1 = N3.frac (4286246930312156846801566820035434859722884177842426354261203258313846359154363498527183388231209199) (12655303244400832858297216962889884676524656785164758905226079210788246478287320527221906625170322477) := rfl
  have hInt19 : (3580514672379390939043449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (12655303244400832858297216962889884676524656785164758905226079210788246478287320527221906625170322477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (45312498949987691279925721013551918476182184869895774591191333054682455009402580256475220239088144133350836844438861244303173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (94125295791619920828025 : Int) * (4286246930312156846801566820035434859722884177842426354261203258313846359154363498527183388231209199 : Int) * (45312498949987691279925721013551918476182184869895774591191333054682455009402580256475220239088144133350836844438861244303173 : Int) = (403444260151554660914542075962279471648672798469132588865538758267872455577359632527494333830162961547478497655791077001975 : Int) * 3580514672379390939043449 * 12655303244400832858297216962889884676524656785164758905226079210788246478287320527221906625170322477 := rfl
  have hBridge23 : ((q11EdgeS001G034082E0LogY ^ 2) * q11EdgeS001G034082E0LogH1) = N3.frac (403444260151554660914542075962279471648672798469132588865538758267872455577359632527494333830162961547478497655791077001975) (45312498949987691279925721013551918476182184869895774591191333054682455009402580256475220239088144133350836844438861244303173) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (45312498949987691279925721013551918476182184869895774591191333054682455009402580256475220239088144133350836844438861244303173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (45312498949987691279925721013551918476182184869895774591191333054682455009402580256475220239088144133350836844438861244303173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 45312498949987691279925721013551918476182184869895774591191333054682455009402580256475220239088144133350836844438861244303173 + (403444260151554660914542075962279471648672798469132588865538758267872455577359632527494333830162961547478497655791077001975 : Int) * 1) * (45312498949987691279925721013551918476182184869895774591191333054682455009402580256475220239088144133350836844438861244303173 : Int) = (45715943210139245940840263089514197947830857668364907180056871812950327464979939889002714572918307094898315342094652321305148 : Int) * 1 * 45312498949987691279925721013551918476182184869895774591191333054682455009402580256475220239088144133350836844438861244303173 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G034082E0LogY ^ 2) * q11EdgeS001G034082E0LogH1)) = N3.frac (45715943210139245940840263089514197947830857668364907180056871812950327464979939889002714572918307094898315342094652321305148) (45312498949987691279925721013551918476182184869895774591191333054682455009402580256475220239088144133350836844438861244303173) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (45312498949987691279925721013551918476182184869895774591191333054682455009402580256475220239088144133350836844438861244303173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (45312498949987691279925721013551918476182184869895774591191333054682455009402580256475220239088144133350836844438861244303173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (45715943210139245940840263089514197947830857668364907180056871812950327464979939889002714572918307094898315342094652321305148 : Int) * 45312498949987691279925721013551918476182184869895774591191333054682455009402580256475220239088144133350836844438861244303173 = (45715943210139245940840263089514197947830857668364907180056871812950327464979939889002714572918307094898315342094652321305148 : Int) * 45312498949987691279925721013551918476182184869895774591191333054682455009402580256475220239088144133350836844438861244303173 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G034082E0LogY ^ 2) * q11EdgeS001G034082E0LogH1)) = q11EdgeS001G034082E0LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G034082E0LogY ^ 2) 0 5 q11EdgeS001G034082E0LogH1 q11EdgeS001G034082E0LogH0 q11EdgeS001G034082E0LogH1_exact hBridge32
theorem q11EdgeS001G034082E0LogP0_exact : (q11EdgeS001G034082E0LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G034082E0LogP0 := by
  have hBridge1 : q11EdgeS001G034082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G034082E0LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G034082E0LogP1_exact : (q11EdgeS001G034082E0LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G034082E0LogP1 := by
  have hBridge1 : q11EdgeS001G034082E0LogP1 = N3.frac (94125295791619920828025) (3580514672379390939043449) := rfl
  have hBridge2 : q11EdgeS001G034082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G034082E0LogY = N3.frac (-306798461195) (1892224794357) := rfl
  have hInt4 : (1892224794357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1892224794357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3580514672379390939043449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-306798461195 : Int) * (-306798461195 : Int) * (3580514672379390939043449 : Int) = (94125295791619920828025 : Int) * 1892224794357 * 1892224794357 := rfl
  have hBridge8 : (q11EdgeS001G034082E0LogY * q11EdgeS001G034082E0LogY) = N3.frac (94125295791619920828025) (3580514672379390939043449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G034082E0LogY ^ 2) = (q11EdgeS001G034082E0LogY * q11EdgeS001G034082E0LogY) := pow_two q11EdgeS001G034082E0LogY
  have hBridge10 : (q11EdgeS001G034082E0LogY ^ 2) = N3.frac (94125295791619920828025) (3580514672379390939043449) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3580514672379390939043449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3580514672379390939043449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (94125295791619920828025 : Int) * (3580514672379390939043449 : Int) = (94125295791619920828025 : Int) * 1 * 3580514672379390939043449 := rfl
  have hBridge15 : (q11EdgeS001G034082E0LogP0 * (q11EdgeS001G034082E0LogY ^ 2)) = N3.frac (94125295791619920828025) (3580514672379390939043449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3580514672379390939043449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3580514672379390939043449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (94125295791619920828025 : Int) * 3580514672379390939043449 = (94125295791619920828025 : Int) * 3580514672379390939043449 := rfl
  have hBridge19 : (q11EdgeS001G034082E0LogP0 * (q11EdgeS001G034082E0LogY ^ 2)) = q11EdgeS001G034082E0LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G034082E0LogY ^ 2) 0 q11EdgeS001G034082E0LogP0 q11EdgeS001G034082E0LogP1 q11EdgeS001G034082E0LogP0_exact hBridge19
theorem q11EdgeS001G034082E0LogP2_exact : (q11EdgeS001G034082E0LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G034082E0LogP2 := by
  have hBridge1 : q11EdgeS001G034082E0LogP2 = N3.frac (8859571307859942778291093836518569201625400625) (12820085319124097231481791064595726034819109815601) := rfl
  have hBridge2 : q11EdgeS001G034082E0LogP1 = N3.frac (94125295791619920828025) (3580514672379390939043449) := rfl
  have hBridge3 : q11EdgeS001G034082E0LogY = N3.frac (-306798461195) (1892224794357) := rfl
  have hInt4 : (1892224794357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1892224794357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3580514672379390939043449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-306798461195 : Int) * (-306798461195 : Int) * (3580514672379390939043449 : Int) = (94125295791619920828025 : Int) * 1892224794357 * 1892224794357 := rfl
  have hBridge8 : (q11EdgeS001G034082E0LogY * q11EdgeS001G034082E0LogY) = N3.frac (94125295791619920828025) (3580514672379390939043449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G034082E0LogY ^ 2) = (q11EdgeS001G034082E0LogY * q11EdgeS001G034082E0LogY) := pow_two q11EdgeS001G034082E0LogY
  have hBridge10 : (q11EdgeS001G034082E0LogY ^ 2) = N3.frac (94125295791619920828025) (3580514672379390939043449) := hBridge9.trans hBridge8
  have hInt11 : (3580514672379390939043449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3580514672379390939043449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (12820085319124097231481791064595726034819109815601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (94125295791619920828025 : Int) * (94125295791619920828025 : Int) * (12820085319124097231481791064595726034819109815601 : Int) = (8859571307859942778291093836518569201625400625 : Int) * 3580514672379390939043449 * 3580514672379390939043449 := rfl
  have hBridge15 : (q11EdgeS001G034082E0LogP1 * (q11EdgeS001G034082E0LogY ^ 2)) = N3.frac (8859571307859942778291093836518569201625400625) (12820085319124097231481791064595726034819109815601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (12820085319124097231481791064595726034819109815601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (12820085319124097231481791064595726034819109815601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8859571307859942778291093836518569201625400625 : Int) * 12820085319124097231481791064595726034819109815601 = (8859571307859942778291093836518569201625400625 : Int) * 12820085319124097231481791064595726034819109815601 := rfl
  have hBridge19 : (q11EdgeS001G034082E0LogP1 * (q11EdgeS001G034082E0LogY ^ 2)) = q11EdgeS001G034082E0LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G034082E0LogY ^ 2) 1 q11EdgeS001G034082E0LogP1 q11EdgeS001G034082E0LogP2 q11EdgeS001G034082E0LogP1_exact hBridge19
theorem q11EdgeS001G034082E0LogP3_exact : (q11EdgeS001G034082E0LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G034082E0LogP3 := by
  have hBridge1 : q11EdgeS001G034082E0LogP3 = N3.frac (833909769939266069988098608781094657652711117209761150906322352515625) (45902503586279456533914759000833296790171640056440983466443835741717047849) := rfl
  have hBridge2 : q11EdgeS001G034082E0LogP2 = N3.frac (8859571307859942778291093836518569201625400625) (12820085319124097231481791064595726034819109815601) := rfl
  have hBridge3 : q11EdgeS001G034082E0LogY = N3.frac (-306798461195) (1892224794357) := rfl
  have hInt4 : (1892224794357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1892224794357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3580514672379390939043449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-306798461195 : Int) * (-306798461195 : Int) * (3580514672379390939043449 : Int) = (94125295791619920828025 : Int) * 1892224794357 * 1892224794357 := rfl
  have hBridge8 : (q11EdgeS001G034082E0LogY * q11EdgeS001G034082E0LogY) = N3.frac (94125295791619920828025) (3580514672379390939043449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G034082E0LogY ^ 2) = (q11EdgeS001G034082E0LogY * q11EdgeS001G034082E0LogY) := pow_two q11EdgeS001G034082E0LogY
  have hBridge10 : (q11EdgeS001G034082E0LogY ^ 2) = N3.frac (94125295791619920828025) (3580514672379390939043449) := hBridge9.trans hBridge8
  have hInt11 : (12820085319124097231481791064595726034819109815601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3580514672379390939043449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (45902503586279456533914759000833296790171640056440983466443835741717047849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8859571307859942778291093836518569201625400625 : Int) * (94125295791619920828025 : Int) * (45902503586279456533914759000833296790171640056440983466443835741717047849 : Int) = (833909769939266069988098608781094657652711117209761150906322352515625 : Int) * 12820085319124097231481791064595726034819109815601 * 3580514672379390939043449 := rfl
  have hBridge15 : (q11EdgeS001G034082E0LogP2 * (q11EdgeS001G034082E0LogY ^ 2)) = N3.frac (833909769939266069988098608781094657652711117209761150906322352515625) (45902503586279456533914759000833296790171640056440983466443835741717047849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (45902503586279456533914759000833296790171640056440983466443835741717047849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (45902503586279456533914759000833296790171640056440983466443835741717047849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (833909769939266069988098608781094657652711117209761150906322352515625 : Int) * 45902503586279456533914759000833296790171640056440983466443835741717047849 = (833909769939266069988098608781094657652711117209761150906322352515625 : Int) * 45902503586279456533914759000833296790171640056440983466443835741717047849 := rfl
  have hBridge19 : (q11EdgeS001G034082E0LogP2 * (q11EdgeS001G034082E0LogY ^ 2)) = q11EdgeS001G034082E0LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G034082E0LogY ^ 2) 2 q11EdgeS001G034082E0LogP2 q11EdgeS001G034082E0LogP3 q11EdgeS001G034082E0LogP2_exact hBridge19
theorem q11EdgeS001G034082E0LogP4_exact : (q11EdgeS001G034082E0LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G034082E0LogP4 := by
  have hBridge1 : q11EdgeS001G034082E0LogP4 = N3.frac (78492003759055136978158776477263934311782242396580811500184977122810500406213427191750390625) (164354587589621205951911908608959541253566971235905959808130898841405798419315851002881904222991201) := rfl
  have hBridge2 : q11EdgeS001G034082E0LogP3 = N3.frac (833909769939266069988098608781094657652711117209761150906322352515625) (45902503586279456533914759000833296790171640056440983466443835741717047849) := rfl
  have hBridge3 : q11EdgeS001G034082E0LogY = N3.frac (-306798461195) (1892224794357) := rfl
  have hInt4 : (1892224794357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1892224794357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3580514672379390939043449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-306798461195 : Int) * (-306798461195 : Int) * (3580514672379390939043449 : Int) = (94125295791619920828025 : Int) * 1892224794357 * 1892224794357 := rfl
  have hBridge8 : (q11EdgeS001G034082E0LogY * q11EdgeS001G034082E0LogY) = N3.frac (94125295791619920828025) (3580514672379390939043449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G034082E0LogY ^ 2) = (q11EdgeS001G034082E0LogY * q11EdgeS001G034082E0LogY) := pow_two q11EdgeS001G034082E0LogY
  have hBridge10 : (q11EdgeS001G034082E0LogY ^ 2) = N3.frac (94125295791619920828025) (3580514672379390939043449) := hBridge9.trans hBridge8
  have hInt11 : (45902503586279456533914759000833296790171640056440983466443835741717047849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3580514672379390939043449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (164354587589621205951911908608959541253566971235905959808130898841405798419315851002881904222991201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (833909769939266069988098608781094657652711117209761150906322352515625 : Int) * (94125295791619920828025 : Int) * (164354587589621205951911908608959541253566971235905959808130898841405798419315851002881904222991201 : Int) = (78492003759055136978158776477263934311782242396580811500184977122810500406213427191750390625 : Int) * 45902503586279456533914759000833296790171640056440983466443835741717047849 * 3580514672379390939043449 := rfl
  have hBridge15 : (q11EdgeS001G034082E0LogP3 * (q11EdgeS001G034082E0LogY ^ 2)) = N3.frac (78492003759055136978158776477263934311782242396580811500184977122810500406213427191750390625) (164354587589621205951911908608959541253566971235905959808130898841405798419315851002881904222991201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (164354587589621205951911908608959541253566971235905959808130898841405798419315851002881904222991201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (164354587589621205951911908608959541253566971235905959808130898841405798419315851002881904222991201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (78492003759055136978158776477263934311782242396580811500184977122810500406213427191750390625 : Int) * 164354587589621205951911908608959541253566971235905959808130898841405798419315851002881904222991201 = (78492003759055136978158776477263934311782242396580811500184977122810500406213427191750390625 : Int) * 164354587589621205951911908608959541253566971235905959808130898841405798419315851002881904222991201 := rfl
  have hBridge19 : (q11EdgeS001G034082E0LogP3 * (q11EdgeS001G034082E0LogY ^ 2)) = q11EdgeS001G034082E0LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G034082E0LogY ^ 2) 3 q11EdgeS001G034082E0LogP3 q11EdgeS001G034082E0LogP4 q11EdgeS001G034082E0LogP3_exact hBridge19
theorem q11EdgeS001G034082E0LogP5_exact : (q11EdgeS001G034082E0LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G034082E0LogP5 := by
  have hBridge1 : q11EdgeS001G034082E0LogP5 = N3.frac (7388083071098007490710871615592250788526603932704458865709705059993127597434202856226332419257501311980367197265625) (588474012337502484154879493682492447742625777531113955729757572138733181940293250084093769338807066666893984992712483692249) := rfl
  have hBridge2 : q11EdgeS001G034082E0LogP4 = N3.frac (78492003759055136978158776477263934311782242396580811500184977122810500406213427191750390625) (164354587589621205951911908608959541253566971235905959808130898841405798419315851002881904222991201) := rfl
  have hBridge3 : q11EdgeS001G034082E0LogY = N3.frac (-306798461195) (1892224794357) := rfl
  have hInt4 : (1892224794357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1892224794357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3580514672379390939043449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-306798461195 : Int) * (-306798461195 : Int) * (3580514672379390939043449 : Int) = (94125295791619920828025 : Int) * 1892224794357 * 1892224794357 := rfl
  have hBridge8 : (q11EdgeS001G034082E0LogY * q11EdgeS001G034082E0LogY) = N3.frac (94125295791619920828025) (3580514672379390939043449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G034082E0LogY ^ 2) = (q11EdgeS001G034082E0LogY * q11EdgeS001G034082E0LogY) := pow_two q11EdgeS001G034082E0LogY
  have hBridge10 : (q11EdgeS001G034082E0LogY ^ 2) = N3.frac (94125295791619920828025) (3580514672379390939043449) := hBridge9.trans hBridge8
  have hInt11 : (164354587589621205951911908608959541253566971235905959808130898841405798419315851002881904222991201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3580514672379390939043449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (588474012337502484154879493682492447742625777531113955729757572138733181940293250084093769338807066666893984992712483692249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (78492003759055136978158776477263934311782242396580811500184977122810500406213427191750390625 : Int) * (94125295791619920828025 : Int) * (588474012337502484154879493682492447742625777531113955729757572138733181940293250084093769338807066666893984992712483692249 : Int) = (7388083071098007490710871615592250788526603932704458865709705059993127597434202856226332419257501311980367197265625 : Int) * 164354587589621205951911908608959541253566971235905959808130898841405798419315851002881904222991201 * 3580514672379390939043449 := rfl
  have hBridge15 : (q11EdgeS001G034082E0LogP4 * (q11EdgeS001G034082E0LogY ^ 2)) = N3.frac (7388083071098007490710871615592250788526603932704458865709705059993127597434202856226332419257501311980367197265625) (588474012337502484154879493682492447742625777531113955729757572138733181940293250084093769338807066666893984992712483692249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (588474012337502484154879493682492447742625777531113955729757572138733181940293250084093769338807066666893984992712483692249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (588474012337502484154879493682492447742625777531113955729757572138733181940293250084093769338807066666893984992712483692249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7388083071098007490710871615592250788526603932704458865709705059993127597434202856226332419257501311980367197265625 : Int) * 588474012337502484154879493682492447742625777531113955729757572138733181940293250084093769338807066666893984992712483692249 = (7388083071098007490710871615592250788526603932704458865709705059993127597434202856226332419257501311980367197265625 : Int) * 588474012337502484154879493682492447742625777531113955729757572138733181940293250084093769338807066666893984992712483692249 := rfl
  have hBridge19 : (q11EdgeS001G034082E0LogP4 * (q11EdgeS001G034082E0LogY ^ 2)) = q11EdgeS001G034082E0LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G034082E0LogY ^ 2) 4 q11EdgeS001G034082E0LogP4 q11EdgeS001G034082E0LogP5 q11EdgeS001G034082E0LogP4_exact hBridge19
theorem q11EdgeS001G034082E0LogP6_exact : (q11EdgeS001G034082E0LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G034082E0LogP6 := by
  have hBridge1 : q11EdgeS001G034082E0LogP6 = N3.frac (695405504400159664788847037426615789145327001848107920799221705428862848175768988463611474905792583605877646096435992606956829765869140625) (2107039835488398368496384807262500016645755612986055293419459226834099103229041866827304491048272406714499262281545198357105251276300899835755526801) := rfl
  have hBridge2 : q11EdgeS001G034082E0LogP5 = N3.frac (7388083071098007490710871615592250788526603932704458865709705059993127597434202856226332419257501311980367197265625) (588474012337502484154879493682492447742625777531113955729757572138733181940293250084093769338807066666893984992712483692249) := rfl
  have hBridge3 : q11EdgeS001G034082E0LogY = N3.frac (-306798461195) (1892224794357) := rfl
  have hInt4 : (1892224794357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1892224794357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3580514672379390939043449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-306798461195 : Int) * (-306798461195 : Int) * (3580514672379390939043449 : Int) = (94125295791619920828025 : Int) * 1892224794357 * 1892224794357 := rfl
  have hBridge8 : (q11EdgeS001G034082E0LogY * q11EdgeS001G034082E0LogY) = N3.frac (94125295791619920828025) (3580514672379390939043449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G034082E0LogY ^ 2) = (q11EdgeS001G034082E0LogY * q11EdgeS001G034082E0LogY) := pow_two q11EdgeS001G034082E0LogY
  have hBridge10 : (q11EdgeS001G034082E0LogY ^ 2) = N3.frac (94125295791619920828025) (3580514672379390939043449) := hBridge9.trans hBridge8
  have hInt11 : (588474012337502484154879493682492447742625777531113955729757572138733181940293250084093769338807066666893984992712483692249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3580514672379390939043449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2107039835488398368496384807262500016645755612986055293419459226834099103229041866827304491048272406714499262281545198357105251276300899835755526801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7388083071098007490710871615592250788526603932704458865709705059993127597434202856226332419257501311980367197265625 : Int) * (94125295791619920828025 : Int) * (2107039835488398368496384807262500016645755612986055293419459226834099103229041866827304491048272406714499262281545198357105251276300899835755526801 : Int) = (695405504400159664788847037426615789145327001848107920799221705428862848175768988463611474905792583605877646096435992606956829765869140625 : Int) * 588474012337502484154879493682492447742625777531113955729757572138733181940293250084093769338807066666893984992712483692249 * 3580514672379390939043449 := rfl
  have hBridge15 : (q11EdgeS001G034082E0LogP5 * (q11EdgeS001G034082E0LogY ^ 2)) = N3.frac (695405504400159664788847037426615789145327001848107920799221705428862848175768988463611474905792583605877646096435992606956829765869140625) (2107039835488398368496384807262500016645755612986055293419459226834099103229041866827304491048272406714499262281545198357105251276300899835755526801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2107039835488398368496384807262500016645755612986055293419459226834099103229041866827304491048272406714499262281545198357105251276300899835755526801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2107039835488398368496384807262500016645755612986055293419459226834099103229041866827304491048272406714499262281545198357105251276300899835755526801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (695405504400159664788847037426615789145327001848107920799221705428862848175768988463611474905792583605877646096435992606956829765869140625 : Int) * 2107039835488398368496384807262500016645755612986055293419459226834099103229041866827304491048272406714499262281545198357105251276300899835755526801 = (695405504400159664788847037426615789145327001848107920799221705428862848175768988463611474905792583605877646096435992606956829765869140625 : Int) * 2107039835488398368496384807262500016645755612986055293419459226834099103229041866827304491048272406714499262281545198357105251276300899835755526801 := rfl
  have hBridge19 : (q11EdgeS001G034082E0LogP5 * (q11EdgeS001G034082E0LogY ^ 2)) = q11EdgeS001G034082E0LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G034082E0LogY ^ 2) 5 q11EdgeS001G034082E0LogP5 q11EdgeS001G034082E0LogP6 q11EdgeS001G034082E0LogP5_exact hBridge19
def q11EdgeS001G034082E0LogPositive : QI := ⟨((240831750065 : Rat) / 137438953472), ((481663500191 : Rat) / 274877906944)⟩
theorem q11EdgeS001G034082E0LogPositive_exact : logPos q11EdgeS001G034082E0LogArgument q11EdgeS001G034082E0LogK = q11EdgeS001G034082E0LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G034082E0LogArgument q11EdgeS001G034082E0LogK q11EdgeS001G034082E0LogDown q11EdgeS001G034082E0LogUp q11EdgeS001G034082E0LogY q11EdgeS001G034082E0LogH0 q11EdgeS001G034082E0LogP6 q11EdgeS001G034082E0LogPositive
    q11EdgeS001G034082E0LogDown_exact q11EdgeS001G034082E0LogUp_exact q11EdgeS001G034082E0LogY_exact q11EdgeS001G034082E0LogH0_exact q11EdgeS001G034082E0LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G034082E0LogDown = N3.frac (792713166581) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G034082E0LogUp = N3.frac (396356583291) (549755813888) := rfl
  have hBridge6 : q11EdgeS001G034082E0LogY = N3.frac (-306798461195) (1892224794357) := rfl
  have hBridge7 : q11EdgeS001G034082E0LogH0 = N3.frac (45715943210139245940840263089514197947830857668364907180056871812950327464979939889002714572918307094898315342094652321305148) (45312498949987691279925721013551918476182184869895774591191333054682455009402580256475220239088144133350836844438861244303173) := rfl
  have hBridge8 : q11EdgeS001G034082E0LogP6 = N3.frac (695405504400159664788847037426615789145327001848107920799221705428862848175768988463611474905792583605877646096435992606956829765869140625) (2107039835488398368496384807262500016645755612986055293419459226834099103229041866827304491048272406714499262281545198357105251276300899835755526801) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (792713166581 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 792713166580 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G034082E0LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1892224794357 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1892224794356 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-306798461195 : Int) * 1 < (0 : Int) * 1892224794357 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 306798461194 rfl
  have hBridge16 : q11EdgeS001G034082E0LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G034082E0LogY) = N3.frac (306798461195) (1892224794357) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-306798461195) (1892224794357))
  have hInt18 : (1892224794357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (45312498949987691279925721013551918476182184869895774591191333054682455009402580256475220239088144133350836844438861244303173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (85741434007442237559838649567103232548736663567905488875840245933037205066102701927234011934574847905926563233302183017060828667687594761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-306798461195 : Int) * (45715943210139245940840263089514197947830857668364907180056871812950327464979939889002714572918307094898315342094652321305148 : Int) * (85741434007442237559838649567103232548736663567905488875840245933037205066102701927234011934574847905926563233302183017060828667687594761 : Int) = (-14025581028948729176327442721161912470499134020791419154580455064798530339227190809489631934149138237159253981952499340214954120431731860 : Int) * 1892224794357 * 45312498949987691279925721013551918476182184869895774591191333054682455009402580256475220239088144133350836844438861244303173 := rfl
  have hBridge22 : (q11EdgeS001G034082E0LogY * q11EdgeS001G034082E0LogH0) = N3.frac (-14025581028948729176327442721161912470499134020791419154580455064798530339227190809489631934149138237159253981952499340214954120431731860) (85741434007442237559838649567103232548736663567905488875840245933037205066102701927234011934574847905926563233302183017060828667687594761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (85741434007442237559838649567103232548736663567905488875840245933037205066102701927234011934574847905926563233302183017060828667687594761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (85741434007442237559838649567103232548736663567905488875840245933037205066102701927234011934574847905926563233302183017060828667687594761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-14025581028948729176327442721161912470499134020791419154580455064798530339227190809489631934149138237159253981952499340214954120431731860 : Int) * (85741434007442237559838649567103232548736663567905488875840245933037205066102701927234011934574847905926563233302183017060828667687594761 : Int) = (-28051162057897458352654885442323824940998268041582838309160910129597060678454381618979263868298276474318507963904998680429908240863463720 : Int) * 1 * 85741434007442237559838649567103232548736663567905488875840245933037205066102701927234011934574847905926563233302183017060828667687594761 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G034082E0LogY * q11EdgeS001G034082E0LogH0)) = N3.frac (-28051162057897458352654885442323824940998268041582838309160910129597060678454381618979263868298276474318507963904998680429908240863463720) (85741434007442237559838649567103232548736663567905488875840245933037205066102701927234011934574847905926563233302183017060828667687594761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1892224794357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2107039835488398368496384807262500016645755612986055293419459226834099103229041866827304491048272406714499262281545198357105251276300899835755526801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3986993019409041713487366049220223174115223991699416956299267530838299391762931861127439620606439802155460832580925069597474258346103281979366556776748427061957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (306798461195 : Int) * (695405504400159664788847037426615789145327001848107920799221705428862848175768988463611474905792583605877646096435992606956829765869140625 : Int) * (3986993019409041713487366049220223174115223991699416956299267530838299391762931861127439620606439802155460832580925069597474258346103281979366556776748427061957 : Int) = (213349338656501786669525295680720296846276908392082431223492153779218699359030838546437707753441522242126646179835361105626751823964224475487060546875 : Int) * 1892224794357 * 2107039835488398368496384807262500016645755612986055293419459226834099103229041866827304491048272406714499262281545198357105251276300899835755526801 := rfl
  have hBridge32 : ((-q11EdgeS001G034082E0LogY) * q11EdgeS001G034082E0LogP6) = N3.frac (213349338656501786669525295680720296846276908392082431223492153779218699359030838546437707753441522242126646179835361105626751823964224475487060546875) (3986993019409041713487366049220223174115223991699416956299267530838299391762931861127439620606439802155460832580925069597474258346103281979366556776748427061957) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1892224794357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1892224794357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3580514672379390939043449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-306798461195 : Int) * (-306798461195 : Int) * (3580514672379390939043449 : Int) = (94125295791619920828025 : Int) * 1892224794357 * 1892224794357 := rfl
  have hBridge37 : (q11EdgeS001G034082E0LogY * q11EdgeS001G034082E0LogY) = N3.frac (94125295791619920828025) (3580514672379390939043449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G034082E0LogY ^ 2) = (q11EdgeS001G034082E0LogY * q11EdgeS001G034082E0LogY) := pow_two q11EdgeS001G034082E0LogY
  have hBridge39 : (q11EdgeS001G034082E0LogY ^ 2) = N3.frac (94125295791619920828025) (3580514672379390939043449) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3580514672379390939043449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3580514672379390939043449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3580514672379390939043449 - (94125295791619920828025 : Int) * 1) * (3580514672379390939043449 : Int) = (3486389376587771018215424 : Int) * 1 * 3580514672379390939043449 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G034082E0LogY ^ 2)) = N3.frac (3486389376587771018215424) (3580514672379390939043449) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (3986993019409041713487366049220223174115223991699416956299267530838299391762931861127439620606439802155460832580925069597474258346103281979366556776748427061957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3580514672379390939043449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (3882182138401922752364864134432456423494352125135549105410727075726764781145642658668310825234285225909349156241979436473431420575497519090146654150030767685632 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3486389376587771018215424 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (213349338656501786669525295680720296846276908392082431223492153779218699359030838546437707753441522242126646179835361105626751823964224475487060546875 : Int) * 3580514672379390939043449 * (3882182138401922752364864134432456423494352125135549105410727075726764781145642658668310825234285225909349156241979436473431420575497519090146654150030767685632 : Int) = (213349338656501786669525295680720296846276908392082431223492153779218699359030838546437707753441522242126646179835361105626751823964224475487060546875 : Int) * 3986993019409041713487366049220223174115223991699416956299267530838299391762931861127439620606439802155460832580925069597474258346103281979366556776748427061957 * (3486389376587771018215424 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G034082E0LogY) * q11EdgeS001G034082E0LogP6) / ((1 : Rat) - (q11EdgeS001G034082E0LogY ^ 2))) = N3.frac (213349338656501786669525295680720296846276908392082431223492153779218699359030838546437707753441522242126646179835361105626751823964224475487060546875) (3882182138401922752364864134432456423494352125135549105410727075726764781145642658668310825234285225909349156241979436473431420575497519090146654150030767685632) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (3882182138401922752364864134432456423494352125135549105410727075726764781145642658668310825234285225909349156241979436473431420575497519090146654150030767685632 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1941091069200961376182432067216228211747176062567774552705363537863382390572821329334155412617142612954674578120989718236715710287748759545073327075015383842816 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (213349338656501786669525295680720296846276908392082431223492153779218699359030838546437707753441522242126646179835361105626751823964224475487060546875 : Int) * (1941091069200961376182432067216228211747176062567774552705363537863382390572821329334155412617142612954674578120989718236715710287748759545073327075015383842816 : Int) = (213349338656501786669525295680720296846276908392082431223492153779218699359030838546437707753441522242126646179835361105626751823964224475487060546875 : Int) * 1 * 3882182138401922752364864134432456423494352125135549105410727075726764781145642658668310825234285225909349156241979436473431420575497519090146654150030767685632 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G034082E0LogY) * q11EdgeS001G034082E0LogP6) / ((1 : Rat) - (q11EdgeS001G034082E0LogY ^ 2)))) = N3.frac (213349338656501786669525295680720296846276908392082431223492153779218699359030838546437707753441522242126646179835361105626751823964224475487060546875) (1941091069200961376182432067216228211747176062567774552705363537863382390572821329334155412617142612954674578120989718236715710287748759545073327075015383842816) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge61 : (q11EdgeS001G034082E0LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS001G034082E0LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS001G034082E0LogK : Rat) = N3.frac (3) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (3 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G034082E0LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((396356583291 : Int) * 1099511627776 - (792713166581 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS001G034082E0LogUp - q11EdgeS001G034082E0LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (792713166581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (792713166581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (792713166581 : Int) = (1 : Int) * 1099511627776 * (792713166581 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G034082E0LogUp - q11EdgeS001G034082E0LogDown) / q11EdgeS001G034082E0LogDown) = N3.frac (1) (792713166581) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (85741434007442237559838649567103232548736663567905488875840245933037205066102701927234011934574847905926563233302183017060828667687594761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1941091069200961376182432067216228211747176062567774552705363537863382390572821329334155412617142612954674578120989718236715710287748759545073327075015383842816 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (21352001761210575138006752739378510329218936688245520079758998916497206296301034622675709538788568742501420359330886900603872813165236354995806597825169222270976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-28051162057897458352654885442323824940998268041582838309160910129597060678454381618979263868298276474318507963904998680429908240863463720 : Int) * 1941091069200961376182432067216228211747176062567774552705363537863382390572821329334155412617142612954674578120989718236715710287748759545073327075015383842816 - (213349338656501786669525295680720296846276908392082431223492153779218699359030838546437707753441522242126646179835361105626751823964224475487060546875 : Int) * 85741434007442237559838649567103232548736663567905488875840245933037205066102701927234011934574847905926563233302183017060828667687594761) * (21352001761210575138006752739378510329218936688245520079758998916497206296301034622675709538788568742501420359330886900603872813165236354995806597825169222270976 : Int) = (-6985519530889389566863999051316771903434392511546634800320908361259329673198774576206496742945033431703718732952657898416331100226354502926554936558231792331145 : Int) * 85741434007442237559838649567103232548736663567905488875840245933037205066102701927234011934574847905926563233302183017060828667687594761 * 1941091069200961376182432067216228211747176062567774552705363537863382390572821329334155412617142612954674578120989718236715710287748759545073327075015383842816 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G034082E0LogY * q11EdgeS001G034082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS001G034082E0LogY) * q11EdgeS001G034082E0LogP6) / ((1 : Rat) - (q11EdgeS001G034082E0LogY ^ 2))))) = N3.frac (-6985519530889389566863999051316771903434392511546634800320908361259329673198774576206496742945033431703718732952657898416331100226354502926554936558231792331145) (21352001761210575138006752739378510329218936688245520079758998916497206296301034622675709538788568742501420359330886900603872813165236354995806597825169222270976) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G034082E0LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (21352001761210575138006752739378510329218936688245520079758998916497206296301034622675709538788568742501420359330886900603872813165236354995806597825169222270976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (10181427841763770646098495835961585201844662040827522315864085634468653820181386290872435349840435382128439120927279901792465597708337953088668154633125888000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-6985519530889389566863999051316771903434392511546634800320908361259329673198774576206496742945033431703718732952657898416331100226354502926554936558231792331145 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 21352001761210575138006752739378510329218936688245520079758998916497206296301034622675709538788568742501420359330886900603872813165236354995806597825169222270976) * (10181427841763770646098495835961585201844662040827522315864085634468653820181386290872435349840435382128439120927279901792465597708337953088668154633125888000000000000000000000 : Int) = (17840728726097536449889482845252443397675837122128588434190836047312817523261896581343979770708226087112545363821655365344888438356924017486037890722127572755207542919044833763 : Int) * 21352001761210575138006752739378510329218936688245520079758998916497206296301034622675709538788568742501420359330886900603872813165236354995806597825169222270976 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G034082E0LogY * q11EdgeS001G034082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS001G034082E0LogY) * q11EdgeS001G034082E0LogP6) / ((1 : Rat) - (q11EdgeS001G034082E0LogY ^ 2))))) + ((q11EdgeS001G034082E0LogK : Rat) * L2.lo)) = N3.frac (17840728726097536449889482845252443397675837122128588434190836047312817523261896581343979770708226087112545363821655365344888438356924017486037890722127572755207542919044833763) (10181427841763770646098495835961585201844662040827522315864085634468653820181386290872435349840435382128439120927279901792465597708337953088668154633125888000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (85741434007442237559838649567103232548736663567905488875840245933037205066102701927234011934574847905926563233302183017060828667687594761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1941091069200961376182432067216228211747176062567774552705363537863382390572821329334155412617142612954674578120989718236715710287748759545073327075015383842816 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (7117333920403525046002250913126170109739645562748506693252999638832402098767011540891903179596189580833806786443628966867957604388412118331935532608389740756992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-28051162057897458352654885442323824940998268041582838309160910129597060678454381618979263868298276474318507963904998680429908240863463720 : Int) * 1941091069200961376182432067216228211747176062567774552705363537863382390572821329334155412617142612954674578120989718236715710287748759545073327075015383842816 + (213349338656501786669525295680720296846276908392082431223492153779218699359030838546437707753441522242126646179835361105626751823964224475487060546875 : Int) * 85741434007442237559838649567103232548736663567905488875840245933037205066102701927234011934574847905926563233302183017060828667687594761) * (7117333920403525046002250913126170109739645562748506693252999638832402098767011540891903179596189580833806786443628966867957604388412118331935532608389740756992 : Int) = (-2328506508731901372140319914862405132819515326976180938565031624780834096685321063435939431641134620376001747875290560819984385300855320933113999365838820099965 : Int) * 85741434007442237559838649567103232548736663567905488875840245933037205066102701927234011934574847905926563233302183017060828667687594761 * 1941091069200961376182432067216228211747176062567774552705363537863382390572821329334155412617142612954674578120989718236715710287748759545073327075015383842816 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G034082E0LogY * q11EdgeS001G034082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS001G034082E0LogY) * q11EdgeS001G034082E0LogP6) / ((1 : Rat) - (q11EdgeS001G034082E0LogY ^ 2))))) = N3.frac (-2328506508731901372140319914862405132819515326976180938565031624780834096685321063435939431641134620376001747875290560819984385300855320933113999365838820099965) (7117333920403525046002250913126170109739645562748506693252999638832402098767011540891903179596189580833806786443628966867957604388412118331935532608389740756992) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (7117333920403525046002250913126170109739645562748506693252999638832402098767011540891903179596189580833806786443628966867957604388412118331935532608389740756992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (792713166581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (1016761988629075006571750130446595729962806508964072384750428519833200299823858791555986168513741368690543826634804138123993943484058874047419361801198534393856 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-2328506508731901372140319914862405132819515326976180938565031624780834096685321063435939431641134620376001747875290560819984385300855320933113999365838820099965 : Int) * 792713166581 + (1 : Int) * 7117333920403525046002250913126170109739645562748506693252999638832402098767011540891903179596189580833806786443628966867957604388412118331935532608389740756992) * (1016761988629075006571750130446595729962806508964072384750428519833200299823858791555986168513741368690543826634804138123993943484058874047419361801198534393856 : Int) = (-332643786960417560595918201476701224691366906398492611438379768982502827837147010405980461724564744397014461916394529906825449915077524561769800825194534032219 : Int) * 7117333920403525046002250913126170109739645562748506693252999638832402098767011540891903179596189580833806786443628966867957604388412118331935532608389740756992 * 792713166581 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G034082E0LogY * q11EdgeS001G034082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS001G034082E0LogY) * q11EdgeS001G034082E0LogP6) / ((1 : Rat) - (q11EdgeS001G034082E0LogY ^ 2))))) + ((q11EdgeS001G034082E0LogUp - q11EdgeS001G034082E0LogDown) / q11EdgeS001G034082E0LogDown)) = N3.frac (-332643786960417560595918201476701224691366906398492611438379768982502827837147010405980461724564744397014461916394529906825449915077524561769800825194534032219) (1016761988629075006571750130446595729962806508964072384750428519833200299823858791555986168513741368690543826634804138123993943484058874047419361801198534393856) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G034082E0LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (1016761988629075006571750130446595729962806508964072384750428519833200299823858791555986168513741368690543826634804138123993943484058874047419361801198534393856 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (484829897226846221242785515998170723897364859087024872184004077831840658103875537660592159516211208672782815282251423894879314176587521575650864506339328000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-332643786960417560595918201476701224691366906398492611438379768982502827837147010405980461724564744397014461916394529906825449915077524561769800825194534032219 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 1016761988629075006571750130446595729962806508964072384750428519833200299823858791555986168513741368690543826634804138123993943484058874047419361801198534393856) * (484829897226846221242785515998170723897364859087024872184004077831840658103875537660592159516211208672782815282251423894879314176587521575650864506339328000000000000000000000 : Int) = (849558510873738278783444031158550128179558910818159897737111823240590702769908389450007132796296043810950935367267487601876585628073988981475831719179007443433998399490088937 : Int) * 1016761988629075006571750130446595729962806508964072384750428519833200299823858791555986168513741368690543826634804138123993943484058874047419361801198534393856 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G034082E0LogY * q11EdgeS001G034082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS001G034082E0LogY) * q11EdgeS001G034082E0LogP6) / ((1 : Rat) - (q11EdgeS001G034082E0LogY ^ 2))))) + ((q11EdgeS001G034082E0LogUp - q11EdgeS001G034082E0LogDown) / q11EdgeS001G034082E0LogDown)) + ((q11EdgeS001G034082E0LogK : Rat) * L2.hi)) = N3.frac (849558510873738278783444031158550128179558910818159897737111823240590702769908389450007132796296043810950935367267487601876585628073988981475831719179007443433998399490088937) (484829897226846221242785515998170723897364859087024872184004077831840658103875537660592159516211208672782815282251423894879314176587521575650864506339328000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (10181427841763770646098495835961585201844662040827522315864085634468653820181386290872435349840435382128439120927279901792465597708337953088668154633125888000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1926654000520 : Int) * 10181427841763770646098495835961585201844662040827522315864085634468653820181386290872435349840435382128439120927279901792465597708337953088668154633125888000000000000000000000 ≤ (17840728726097536449889482845252443397675837122128588434190836047312817523261896581343979770708226087112545363821655365344888438356924017486037890722127572755207542919044833763 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1666906056065406176392143645013964767318138083217547562359458479096045961626863704276336758229783888374556118995703879701899867992418178062130594032652935632367761879453401088 rfl
  have hInt115 : (17840728726097536449889482845252443397675837122128588434190836047312817523261896581343979770708226087112545363821655365344888438356924017486037890722127572755207542919044833763 : Int) * 1099511627776 < ((1926654000520 : Int)+1) * 10181427841763770646098495835961585201844662040827522315864085634468653820181386290872435349840435382128439120927279901792465597708337953088668154633125888000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8514521785698364469706352190947620434526523957609974753504627155372607858554522586596098591610651493753883001931576022090565729715919775026537560600472952367632238120546598911 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G034082E0LogY * q11EdgeS001G034082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS001G034082E0LogY) * q11EdgeS001G034082E0LogP6) / ((1 : Rat) - (q11EdgeS001G034082E0LogY ^ 2))))) + ((q11EdgeS001G034082E0LogK : Rat) * L2.lo))) = N3.frac (1926654000520) 1099511627776 := root129_rdn_cert (1926654000520 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (484829897226846221242785515998170723897364859087024872184004077831840658103875537660592159516211208672782815282251423894879314176587521575650864506339328000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1926654000764 : Int)-1) * 484829897226846221242785515998170723897364859087024872184004077831840658103875537660592159516211208672782815282251423894879314176587521575650864506339328000000000000000000000 < (849558510873738278783444031158550128179558910818159897737111823240590702769908389450007132796296043810950935367267487601876585628073988981475831719179007443433998399490088937 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 121179789003679350343747988442408090218399525777349648774828194155123005388326220087850009046818947989920769218576688812707438237660377539661725609228559443526415499879514111 rfl
  have hInt119 : (849558510873738278783444031158550128179558910818159897737111823240590702769908389450007132796296043810950935367267487601876585628073988981475831719179007443433998399490088937 : Int) * 1099511627776 ≤ (1926654000764 : Int) * 484829897226846221242785515998170723897364859087024872184004077831840658103875537660592159516211208672782815282251423894879314176587521575650864506339328000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 363650108223166870899037527555762633678965333309675223409175883676717652715549317572742150469392260682862046063674735082171875938927144035989138897110768556473584500120485888 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G034082E0LogY * q11EdgeS001G034082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS001G034082E0LogY) * q11EdgeS001G034082E0LogP6) / ((1 : Rat) - (q11EdgeS001G034082E0LogY ^ 2))))) + ((q11EdgeS001G034082E0LogUp - q11EdgeS001G034082E0LogDown) / q11EdgeS001G034082E0LogDown)) + ((q11EdgeS001G034082E0LogK : Rat) * L2.hi))) = N3.frac (1926654000764) 1099511627776 := root129_rup_cert (1926654000764 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G034082E0LogPositive.lo = N3.frac (240831750065) (137438953472) := rfl
  have hBridge122 : q11EdgeS001G034082E0LogPositive.hi = N3.frac (481663500191) (274877906944) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1926654000520 : Int) * 137438953472 = (240831750065 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G034082E0LogY * q11EdgeS001G034082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS001G034082E0LogY) * q11EdgeS001G034082E0LogP6) / ((1 : Rat) - (q11EdgeS001G034082E0LogY ^ 2))))) + ((q11EdgeS001G034082E0LogK : Rat) * L2.lo))) = q11EdgeS001G034082E0LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1926654000764 : Int) * 274877906944 = (481663500191 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G034082E0LogY * q11EdgeS001G034082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS001G034082E0LogY) * q11EdgeS001G034082E0LogP6) / ((1 : Rat) - (q11EdgeS001G034082E0LogY ^ 2))))) + ((q11EdgeS001G034082E0LogUp - q11EdgeS001G034082E0LogDown) / q11EdgeS001G034082E0LogDown)) + ((q11EdgeS001G034082E0LogK : Rat) * L2.hi))) = q11EdgeS001G034082E0LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G034082E0LogValue : QI := ⟨((240831750065 : Rat) / 137438953472), ((481663500191 : Rat) / 274877906944)⟩
theorem q11EdgeS001G034082E0LogValue_exact : logI q11EdgeS001G034082E0LogArgument = q11EdgeS001G034082E0LogValue := by
  refine q11LogI082_exact q11EdgeS001G034082E0LogArgument q11EdgeS001G034082E0LogK q11EdgeS001G034082E0LogPositive q11EdgeS001G034082E0LogValue q11EdgeS001G034082E0LogK_exact q11EdgeS001G034082E0LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G034082E0LogArgument = N3.frac (232222219271832659882715960903873982253041) (40262203449071947362832730078226025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (40262203449071947362832730078226025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40262203449071947362832730078226024999999 rfl
  have hInt7 : (0 : Int) * 40262203449071947362832730078226025000000 < (232222219271832659882715960903873982253041 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 232222219271832659882715960903873982253040 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G034082E0LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G034082E0LogPositive.lo = N3.frac (240831750065) (137438953472) := rfl
  have hBridge10 : q11EdgeS001G034082E0LogPositive.hi = N3.frac (481663500191) (274877906944) := rfl
  have hBridge11 : q11EdgeS001G034082E0LogValue.lo = N3.frac (240831750065) (137438953472) := rfl
  have hBridge12 : q11EdgeS001G034082E0LogValue.hi = N3.frac (481663500191) (274877906944) := rfl
  have hInt13 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (240831750065 : Int) * 137438953472 = (240831750065 : Int) * 137438953472 := rfl
  have hBridge16 : q11EdgeS001G034082E0LogPositive.lo = q11EdgeS001G034082E0LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (481663500191 : Int) * 274877906944 = (481663500191 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS001G034082E0LogPositive.hi = q11EdgeS001G034082E0LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G034082E0AtanMagnitude : Rat := ((481181703427379955929 : Rat) / 26198999190000000000)
def q11EdgeS001G034082E0AtanReduced : Rat := ((26198999190000000000 : Rat) / 481181703427379955929)
def q11EdgeS001G034082E0AtanRatio : Rat := ((26198999190000000000 : Rat) / 481181703427379955929)
def q11EdgeS001G034082E0AtanDown : Rat := ((59865335777 : Rat) / 1099511627776)
def q11EdgeS001G034082E0AtanUp : Rat := ((29932667889 : Rat) / 549755813888)
def q11EdgeS001G034082E0AtanIndex : Nat := 0
theorem q11EdgeS001G034082E0AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G034082E0AtanArgument = q11EdgeS001G034082E0AtanMagnitude := by
  have hBridge1 : q11EdgeS001G034082E0AtanArgument = N3.frac (481181703427379955929) (26198999190000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (26198999190000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26198999189999999999 rfl
  have hInt5 : (0 : Int) * 26198999190000000000 ≤ (481181703427379955929 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 481181703427379955929 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G034082E0AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G034082E0AtanMagnitude = N3.frac (481181703427379955929) (26198999190000000000) := rfl
  have hInt8 : (26198999190000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (26198999190000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (481181703427379955929 : Int) * 26198999190000000000 = (481181703427379955929 : Int) * 26198999190000000000 := rfl
  have hBridge11 : q11EdgeS001G034082E0AtanArgument = q11EdgeS001G034082E0AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G034082E0AtanReduced_exact : q11AtanPArg082 q11EdgeS001G034082E0AtanMagnitude = q11EdgeS001G034082E0AtanReduced := by
  have hBridge1 : q11EdgeS001G034082E0AtanMagnitude = N3.frac (481181703427379955929) (26198999190000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (26198999190000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26198999189999999999 rfl
  have hInt5 : (1 : Int) * 26198999190000000000 < (481181703427379955929 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 454982704237379955928 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G034082E0AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (26198999190000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (481181703427379955929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (481181703427379955929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 26198999190000000000 * (481181703427379955929 : Int) = (26198999190000000000 : Int) * 1 * (481181703427379955929 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G034082E0AtanMagnitude) = N3.frac (26198999190000000000) (481181703427379955929) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G034082E0AtanReduced = N3.frac (26198999190000000000) (481181703427379955929) := rfl
  have hInt14 : (481181703427379955929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (481181703427379955929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (26198999190000000000 : Int) * 481181703427379955929 = (26198999190000000000 : Int) * 481181703427379955929 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G034082E0AtanMagnitude) = q11EdgeS001G034082E0AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G034082E0AtanIndex_exact : atIdx q11EdgeS001G034082E0AtanReduced = q11EdgeS001G034082E0AtanIndex := by
  have hBridge1 : q11EdgeS001G034082E0AtanReduced = N3.frac (26198999190000000000) (481181703427379955929) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (481181703427379955929 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 481181703427379955928 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (26198999190000000000 : Int) * 8 < (1 : Int) * 481181703427379955929 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 271589709907379955928 rfl
  have hBridge13 : q11EdgeS001G034082E0AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G034082E0AtanIndex]
theorem q11EdgeS001G034082E0AtanRatio_exact : (q11EdgeS001G034082E0AtanReduced - (q11EdgeS001G034082E0AtanIndex : Rat) / 4) / (1 + q11EdgeS001G034082E0AtanReduced * ((q11EdgeS001G034082E0AtanIndex : Rat) / 4)) = q11EdgeS001G034082E0AtanRatio := by
  have hBridge1 : q11EdgeS001G034082E0AtanReduced = N3.frac (26198999190000000000) (481181703427379955929) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G034082E0AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G034082E0AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G034082E0AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G034082E0AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (481181703427379955929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (481181703427379955929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((26198999190000000000 : Int) * 1 - (0 : Int) * 481181703427379955929) * (481181703427379955929 : Int) = (26198999190000000000 : Int) * 481181703427379955929 * 1 := rfl
  have hBridge16 : (q11EdgeS001G034082E0AtanReduced - ((q11EdgeS001G034082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (26198999190000000000) (481181703427379955929) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (481181703427379955929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (26198999190000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 481181703427379955929 * 1 := rfl
  have hBridge22 : (q11EdgeS001G034082E0AtanReduced * ((q11EdgeS001G034082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G034082E0AtanReduced * ((q11EdgeS001G034082E0AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (481181703427379955929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (481181703427379955929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (26198999190000000000 : Int) * 1 * (481181703427379955929 : Int) = (26198999190000000000 : Int) * 481181703427379955929 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G034082E0AtanReduced - ((q11EdgeS001G034082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G034082E0AtanReduced * ((q11EdgeS001G034082E0AtanIndex : Rat) / (4 : Rat))))) = N3.frac (26198999190000000000) (481181703427379955929) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G034082E0AtanRatio = N3.frac (26198999190000000000) (481181703427379955929) := rfl
  have hInt35 : (481181703427379955929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (481181703427379955929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (26198999190000000000 : Int) * 481181703427379955929 = (26198999190000000000 : Int) * 481181703427379955929 := rfl
  have hBridge38 : ((q11EdgeS001G034082E0AtanReduced - ((q11EdgeS001G034082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G034082E0AtanReduced * ((q11EdgeS001G034082E0AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G034082E0AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G034082E0AtanDown_exact : rdn q11EdgeS001G034082E0AtanRatio = q11EdgeS001G034082E0AtanDown := by
  have hBridge1 : q11EdgeS001G034082E0AtanRatio = N3.frac (26198999190000000000) (481181703427379955929) := rfl
  have hInt2 : 0 < (481181703427379955929 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (59865335777 : Int) * 481181703427379955929 ≤ (26198999190000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 70072704390953028167 rfl
  have hInt4 : (26198999190000000000 : Int) * 1099511627776 < ((59865335777 : Int)+1) * 481181703427379955929 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 411108999036426927761 rfl
  have hBridge5 : (rdn q11EdgeS001G034082E0AtanRatio) = N3.frac (59865335777) 1099511627776 := root129_rdn_cert (59865335777 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G034082E0AtanDown = N3.frac (59865335777) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (59865335777 : Int) * 1099511627776 = (59865335777 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G034082E0AtanRatio) = q11EdgeS001G034082E0AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G034082E0AtanUp_exact : rup q11EdgeS001G034082E0AtanRatio = q11EdgeS001G034082E0AtanUp := by
  have hBridge1 : q11EdgeS001G034082E0AtanRatio = N3.frac (26198999190000000000) (481181703427379955929) := rfl
  have hInt2 : 0 < (481181703427379955929 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((59865335778 : Int)-1) * 481181703427379955929 < (26198999190000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 70072704390953028166 rfl
  have hInt4 : (26198999190000000000 : Int) * 1099511627776 ≤ (59865335778 : Int) * 481181703427379955929 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 411108999036426927762 rfl
  have hBridge5 : (rup q11EdgeS001G034082E0AtanRatio) = N3.frac (59865335778) 1099511627776 := root129_rup_cert (59865335778 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G034082E0AtanUp = N3.frac (29932667889) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (59865335778 : Int) * 549755813888 = (29932667889 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G034082E0AtanRatio) = q11EdgeS001G034082E0AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G034082E0AtanH0 : Rat := ((8938669909125291643968876777497440437211020132176484867081955068492699740947655689527266384091632398501261740259113909918853 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS001G034082E0AtanH1 : Rat := ((2462686131139433421904970457465793539522188216842403412325237020583640294981900539107773312586438203 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS001G034082E0AtanH2 : Rat := ((1221838261071199080190467258980361728391030364399242170995911867385284593413 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS001G034082E0AtanH3 : Rat := ((144355859608351587135643457830888542327306218743999 : Rat) / (693 * 2 ^ 160))
def q11EdgeS001G034082E0AtanH4 : Rat := ((13265929289911684316024375 : Rat) / (99 * 2 ^ 80))
def q11EdgeS001G034082E0AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G034082E0AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G034082E0AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G034082E0AtanP1 : Rat := ((3583858427692956193729 : Rat) / (1 * 2 ^ 80))
def q11EdgeS001G034082E0AtanP2 : Rat := ((12844041229745828118355230694993383378925441 : Rat) / (1 * 2 ^ 160))
def q11EdgeS001G034082E0AtanP3 : Rat := ((46031225406860387092723960372793606514123998215641133509442759489 : Rat) / (1 * 2 ^ 240))
def q11EdgeS001G034082E0AtanP4 : Rat := ((164969395111410724645360409010731984007775070984592345217894385298897434298295837044481 : Rat) / (1 * 2 ^ 320))
def q11EdgeS001G034082E0AtanP5 : Rat := ((591226956981438493496630163931117196732161391618842775500299843896340152095270507382592944920936590626259649 : Rat) / (1 * 2 ^ 400))
def q11EdgeS001G034082E0AtanP6 : Rat := ((2118873712457189209239919550863474571518889741667371887980339787841061002069717659357083033744117650511551013240847269767099541121 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS001G034082E0AtanH6_exact : hsum (-q11EdgeS001G034082E0AtanDown ^ 2) 6 0 = q11EdgeS001G034082E0AtanH6 := by
  have hBridge1 : q11EdgeS001G034082E0AtanDown = N3.frac (59865335777) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (59865335777 : Int) * (59865335777 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3583858427692956193729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G034082E0AtanDown * q11EdgeS001G034082E0AtanDown) = N3.frac (3583858427692956193729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G034082E0AtanDown ^ 2) = (q11EdgeS001G034082E0AtanDown * q11EdgeS001G034082E0AtanDown) := pow_two q11EdgeS001G034082E0AtanDown
  have hBridge8 : (q11EdgeS001G034082E0AtanDown ^ 2) = N3.frac (3583858427692956193729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G034082E0AtanDown ^ 2)) = N3.frac (-3583858427692956193729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3583858427692956193729) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G034082E0AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G034082E0AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G034082E0AtanH5_exact : hsum (-q11EdgeS001G034082E0AtanDown ^ 2) 5 1 = q11EdgeS001G034082E0AtanH5 := by
  have hBridge1 : q11EdgeS001G034082E0AtanDown = N3.frac (59865335777) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (59865335777 : Int) * (59865335777 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3583858427692956193729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G034082E0AtanDown * q11EdgeS001G034082E0AtanDown) = N3.frac (3583858427692956193729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G034082E0AtanDown ^ 2) = (q11EdgeS001G034082E0AtanDown * q11EdgeS001G034082E0AtanDown) := pow_two q11EdgeS001G034082E0AtanDown
  have hBridge8 : (q11EdgeS001G034082E0AtanDown ^ 2) = N3.frac (3583858427692956193729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G034082E0AtanDown ^ 2)) = N3.frac (-3583858427692956193729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3583858427692956193729) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G034082E0AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G034082E0AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-3583858427692956193729 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G034082E0AtanDown ^ 2)) * q11EdgeS001G034082E0AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G034082E0AtanDown ^ 2)) * q11EdgeS001G034082E0AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G034082E0AtanDown ^ 2)) * q11EdgeS001G034082E0AtanH6)) = q11EdgeS001G034082E0AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G034082E0AtanDown ^ 2) 5 0 q11EdgeS001G034082E0AtanH6 q11EdgeS001G034082E0AtanH5 q11EdgeS001G034082E0AtanH6_exact hBridge33
private theorem root158SharedFracBridge_da4b923a9c4a4b6e : q11EdgeS001G034082E0AtanH4 = N3.frac (13265929289911684316024375) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G034082E0AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G034082E0AtanH4_exact : hsum (-q11EdgeS001G034082E0AtanDown ^ 2) 4 2 = q11EdgeS001G034082E0AtanH4 := by
  have hBridge1 : q11EdgeS001G034082E0AtanDown = N3.frac (59865335777) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (59865335777 : Int) * (59865335777 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3583858427692956193729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G034082E0AtanDown * q11EdgeS001G034082E0AtanDown) = N3.frac (3583858427692956193729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G034082E0AtanDown ^ 2) = (q11EdgeS001G034082E0AtanDown * q11EdgeS001G034082E0AtanDown) := pow_two q11EdgeS001G034082E0AtanDown
  have hBridge8 : (q11EdgeS001G034082E0AtanDown ^ 2) = N3.frac (3583858427692956193729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G034082E0AtanDown ^ 2)) = N3.frac (-3583858427692956193729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3583858427692956193729) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G034082E0AtanH4 = N3.frac (13265929289911684316024375) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_da4b923a9c4a4b6e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G034082E0AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-3583858427692956193729 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-3583858427692956193729 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G034082E0AtanDown ^ 2)) * q11EdgeS001G034082E0AtanH5) = N3.frac (-3583858427692956193729) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-3583858427692956193729 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13265929289911684316024375 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G034082E0AtanDown ^ 2)) * q11EdgeS001G034082E0AtanH5)) = N3.frac (13265929289911684316024375) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13265929289911684316024375 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13265929289911684316024375 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G034082E0AtanDown ^ 2)) * q11EdgeS001G034082E0AtanH5)) = q11EdgeS001G034082E0AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G034082E0AtanDown ^ 2) 4 1 q11EdgeS001G034082E0AtanH5 q11EdgeS001G034082E0AtanH4 q11EdgeS001G034082E0AtanH5_exact hBridge33
private theorem root158SharedFracBridge_3a5607e0df6c604d : q11EdgeS001G034082E0AtanH3 = N3.frac (144355859608351587135643457830888542327306218743999) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G034082E0AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G034082E0AtanH3_exact : hsum (-q11EdgeS001G034082E0AtanDown ^ 2) 3 3 = q11EdgeS001G034082E0AtanH3 := by
  have hBridge1 : q11EdgeS001G034082E0AtanDown = N3.frac (59865335777) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (59865335777 : Int) * (59865335777 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3583858427692956193729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G034082E0AtanDown * q11EdgeS001G034082E0AtanDown) = N3.frac (3583858427692956193729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G034082E0AtanDown ^ 2) = (q11EdgeS001G034082E0AtanDown * q11EdgeS001G034082E0AtanDown) := pow_two q11EdgeS001G034082E0AtanDown
  have hBridge8 : (q11EdgeS001G034082E0AtanDown ^ 2) = N3.frac (3583858427692956193729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G034082E0AtanDown ^ 2)) = N3.frac (-3583858427692956193729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3583858427692956193729) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G034082E0AtanH3 = N3.frac (144355859608351587135643457830888542327306218743999) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_3a5607e0df6c604d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G034082E0AtanH4 = N3.frac (13265929289911684316024375) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_da4b923a9c4a4b6e
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-3583858427692956193729 : Int) * (13265929289911684316024375 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-47543212486828823788762944003353802661586144375 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G034082E0AtanDown ^ 2)) * q11EdgeS001G034082E0AtanH4) = N3.frac (-47543212486828823788762944003353802661586144375) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-47543212486828823788762944003353802661586144375 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144355859608351587135643457830888542327306218743999 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G034082E0AtanDown ^ 2)) * q11EdgeS001G034082E0AtanH4)) = N3.frac (144355859608351587135643457830888542327306218743999) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144355859608351587135643457830888542327306218743999 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144355859608351587135643457830888542327306218743999 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G034082E0AtanDown ^ 2)) * q11EdgeS001G034082E0AtanH4)) = q11EdgeS001G034082E0AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G034082E0AtanDown ^ 2) 3 2 q11EdgeS001G034082E0AtanH4 q11EdgeS001G034082E0AtanH3 q11EdgeS001G034082E0AtanH4_exact hBridge33
private theorem root158SharedFracBridge_2bcf4f7c5f6b768f : q11EdgeS001G034082E0AtanH2 = N3.frac (1221838261071199080190467258980361728391030364399242170995911867385284593413) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G034082E0AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G034082E0AtanH2_exact : hsum (-q11EdgeS001G034082E0AtanDown ^ 2) 2 4 = q11EdgeS001G034082E0AtanH2 := by
  have hBridge1 : q11EdgeS001G034082E0AtanDown = N3.frac (59865335777) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (59865335777 : Int) * (59865335777 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3583858427692956193729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G034082E0AtanDown * q11EdgeS001G034082E0AtanDown) = N3.frac (3583858427692956193729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G034082E0AtanDown ^ 2) = (q11EdgeS001G034082E0AtanDown * q11EdgeS001G034082E0AtanDown) := pow_two q11EdgeS001G034082E0AtanDown
  have hBridge8 : (q11EdgeS001G034082E0AtanDown ^ 2) = N3.frac (3583858427692956193729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G034082E0AtanDown ^ 2)) = N3.frac (-3583858427692956193729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3583858427692956193729) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G034082E0AtanH2 = N3.frac (1221838261071199080190467258980361728391030364399242170995911867385284593413) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_2bcf4f7c5f6b768f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G034082E0AtanH3 = N3.frac (144355859608351587135643457830888542327306218743999) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_3a5607e0df6c604d
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-3583858427692956193729 : Int) * (144355859608351587135643457830888542327306218743999 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-517350964044252042151581806896160615483195227112353396472246022100182271 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G034082E0AtanDown ^ 2)) * q11EdgeS001G034082E0AtanH3) = N3.frac (-517350964044252042151581806896160615483195227112353396472246022100182271) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-517350964044252042151581806896160615483195227112353396472246022100182271 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1221838261071199080190467258980361728391030364399242170995911867385284593413 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G034082E0AtanDown ^ 2)) * q11EdgeS001G034082E0AtanH3)) = N3.frac (1221838261071199080190467258980361728391030364399242170995911867385284593413) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1221838261071199080190467258980361728391030364399242170995911867385284593413 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1221838261071199080190467258980361728391030364399242170995911867385284593413 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G034082E0AtanDown ^ 2)) * q11EdgeS001G034082E0AtanH3)) = q11EdgeS001G034082E0AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G034082E0AtanDown ^ 2) 2 3 q11EdgeS001G034082E0AtanH3 q11EdgeS001G034082E0AtanH2 q11EdgeS001G034082E0AtanH3_exact hBridge33
private theorem root158SharedFracBridge_d17e79605c0356e5 : q11EdgeS001G034082E0AtanH1 = N3.frac (2462686131139433421904970457465793539522188216842403412325237020583640294981900539107773312586438203) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G034082E0AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G034082E0AtanH1_exact : hsum (-q11EdgeS001G034082E0AtanDown ^ 2) 1 5 = q11EdgeS001G034082E0AtanH1 := by
  have hBridge1 : q11EdgeS001G034082E0AtanDown = N3.frac (59865335777) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (59865335777 : Int) * (59865335777 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3583858427692956193729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G034082E0AtanDown * q11EdgeS001G034082E0AtanDown) = N3.frac (3583858427692956193729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G034082E0AtanDown ^ 2) = (q11EdgeS001G034082E0AtanDown * q11EdgeS001G034082E0AtanDown) := pow_two q11EdgeS001G034082E0AtanDown
  have hBridge8 : (q11EdgeS001G034082E0AtanDown ^ 2) = N3.frac (3583858427692956193729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G034082E0AtanDown ^ 2)) = N3.frac (-3583858427692956193729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3583858427692956193729) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G034082E0AtanH1 = N3.frac (2462686131139433421904970457465793539522188216842403412325237020583640294981900539107773312586438203) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_d17e79605c0356e5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G034082E0AtanH2 = N3.frac (1221838261071199080190467258980361728391030364399242170995911867385284593413) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_2bcf4f7c5f6b768f
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-3583858427692956193729 : Int) * (1221838261071199080190467258980361728391030364399242170995911867385284593413 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-4378895349217723261279613160039152843935506479530536963596036451023488294739296168747897825307077 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G034082E0AtanDown ^ 2)) * q11EdgeS001G034082E0AtanH2) = N3.frac (-4378895349217723261279613160039152843935506479530536963596036451023488294739296168747897825307077) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-4378895349217723261279613160039152843935506479530536963596036451023488294739296168747897825307077 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2462686131139433421904970457465793539522188216842403412325237020583640294981900539107773312586438203 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G034082E0AtanDown ^ 2)) * q11EdgeS001G034082E0AtanH2)) = N3.frac (2462686131139433421904970457465793539522188216842403412325237020583640294981900539107773312586438203) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2462686131139433421904970457465793539522188216842403412325237020583640294981900539107773312586438203 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2462686131139433421904970457465793539522188216842403412325237020583640294981900539107773312586438203 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G034082E0AtanDown ^ 2)) * q11EdgeS001G034082E0AtanH2)) = q11EdgeS001G034082E0AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G034082E0AtanDown ^ 2) 1 4 q11EdgeS001G034082E0AtanH2 q11EdgeS001G034082E0AtanH1 q11EdgeS001G034082E0AtanH2_exact hBridge33
private theorem root158SharedFracBridge_97099701762e6bfc : q11EdgeS001G034082E0AtanH0 = N3.frac (8938669909125291643968876777497440437211020132176484867081955068492699740947655689527266384091632398501261740259113909918853) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G034082E0AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G034082E0AtanH0_exact : hsum (-q11EdgeS001G034082E0AtanDown ^ 2) 0 6 = q11EdgeS001G034082E0AtanH0 := by
  have hBridge1 : q11EdgeS001G034082E0AtanDown = N3.frac (59865335777) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (59865335777 : Int) * (59865335777 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3583858427692956193729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G034082E0AtanDown * q11EdgeS001G034082E0AtanDown) = N3.frac (3583858427692956193729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G034082E0AtanDown ^ 2) = (q11EdgeS001G034082E0AtanDown * q11EdgeS001G034082E0AtanDown) := pow_two q11EdgeS001G034082E0AtanDown
  have hBridge8 : (q11EdgeS001G034082E0AtanDown ^ 2) = N3.frac (3583858427692956193729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G034082E0AtanDown ^ 2)) = N3.frac (-3583858427692956193729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3583858427692956193729) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G034082E0AtanH0 = N3.frac (8938669909125291643968876777497440437211020132176484867081955068492699740947655689527266384091632398501261740259113909918853) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_97099701762e6bfc
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G034082E0AtanH1 = N3.frac (2462686131139433421904970457465793539522188216842403412325237020583640294981900539107773312586438203) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_d17e79605c0356e5
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-3583858427692956193729 : Int) * (2462686131139433421904970457465793539522188216842403412325237020583640294981900539107773312586438203 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-8825918445846619188883153492995707341410439976774604876279601920644269340699049864454765024045187424142750626456154628987 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G034082E0AtanDown ^ 2)) * q11EdgeS001G034082E0AtanH1) = N3.frac (-8825918445846619188883153492995707341410439976774604876279601920644269340699049864454765024045187424142750626456154628987) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-8825918445846619188883153492995707341410439976774604876279601920644269340699049864454765024045187424142750626456154628987 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8938669909125291643968876777497440437211020132176484867081955068492699740947655689527266384091632398501261740259113909918853 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G034082E0AtanDown ^ 2)) * q11EdgeS001G034082E0AtanH1)) = N3.frac (8938669909125291643968876777497440437211020132176484867081955068492699740947655689527266384091632398501261740259113909918853) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8938669909125291643968876777497440437211020132176484867081955068492699740947655689527266384091632398501261740259113909918853 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8938669909125291643968876777497440437211020132176484867081955068492699740947655689527266384091632398501261740259113909918853 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G034082E0AtanDown ^ 2)) * q11EdgeS001G034082E0AtanH1)) = q11EdgeS001G034082E0AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G034082E0AtanDown ^ 2) 0 5 q11EdgeS001G034082E0AtanH1 q11EdgeS001G034082E0AtanH0 q11EdgeS001G034082E0AtanH1_exact hBridge33
theorem q11EdgeS001G034082E0AtanP0_exact : (q11EdgeS001G034082E0AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G034082E0AtanP0 := by
  have hBridge1 : q11EdgeS001G034082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G034082E0AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_528c729ec4617a54 : q11EdgeS001G034082E0AtanP1 = N3.frac (3583858427692956193729) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G034082E0AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G034082E0AtanP1_exact : (q11EdgeS001G034082E0AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G034082E0AtanP1 := by
  have hBridge1 : q11EdgeS001G034082E0AtanP1 = N3.frac (3583858427692956193729) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_528c729ec4617a54
  have hBridge2 : q11EdgeS001G034082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G034082E0AtanDown = N3.frac (59865335777) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (59865335777 : Int) * (59865335777 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3583858427692956193729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G034082E0AtanDown * q11EdgeS001G034082E0AtanDown) = N3.frac (3583858427692956193729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G034082E0AtanDown ^ 2) = (q11EdgeS001G034082E0AtanDown * q11EdgeS001G034082E0AtanDown) := pow_two q11EdgeS001G034082E0AtanDown
  have hBridge10 : (q11EdgeS001G034082E0AtanDown ^ 2) = N3.frac (3583858427692956193729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (3583858427692956193729 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3583858427692956193729 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G034082E0AtanP0 * (q11EdgeS001G034082E0AtanDown ^ 2)) = N3.frac (3583858427692956193729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3583858427692956193729 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (3583858427692956193729 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G034082E0AtanP0 * (q11EdgeS001G034082E0AtanDown ^ 2)) = q11EdgeS001G034082E0AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G034082E0AtanDown ^ 2) 0 q11EdgeS001G034082E0AtanP0 q11EdgeS001G034082E0AtanP1 q11EdgeS001G034082E0AtanP0_exact hBridge19
private theorem root158SharedFracBridge_e5828a55e1415c7a : q11EdgeS001G034082E0AtanP2 = N3.frac (12844041229745828118355230694993383378925441) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G034082E0AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G034082E0AtanP2_exact : (q11EdgeS001G034082E0AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G034082E0AtanP2 := by
  have hBridge1 : q11EdgeS001G034082E0AtanP2 = N3.frac (12844041229745828118355230694993383378925441) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_e5828a55e1415c7a
  have hBridge2 : q11EdgeS001G034082E0AtanP1 = N3.frac (3583858427692956193729) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_528c729ec4617a54
  have hBridge3 : q11EdgeS001G034082E0AtanDown = N3.frac (59865335777) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (59865335777 : Int) * (59865335777 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3583858427692956193729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G034082E0AtanDown * q11EdgeS001G034082E0AtanDown) = N3.frac (3583858427692956193729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G034082E0AtanDown ^ 2) = (q11EdgeS001G034082E0AtanDown * q11EdgeS001G034082E0AtanDown) := pow_two q11EdgeS001G034082E0AtanDown
  have hBridge10 : (q11EdgeS001G034082E0AtanDown ^ 2) = N3.frac (3583858427692956193729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3583858427692956193729 : Int) * (3583858427692956193729 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (12844041229745828118355230694993383378925441 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G034082E0AtanP1 * (q11EdgeS001G034082E0AtanDown ^ 2)) = N3.frac (12844041229745828118355230694993383378925441) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (12844041229745828118355230694993383378925441 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (12844041229745828118355230694993383378925441 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G034082E0AtanP1 * (q11EdgeS001G034082E0AtanDown ^ 2)) = q11EdgeS001G034082E0AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G034082E0AtanDown ^ 2) 1 q11EdgeS001G034082E0AtanP1 q11EdgeS001G034082E0AtanP2 q11EdgeS001G034082E0AtanP1_exact hBridge19
private theorem root158SharedFracBridge_a2b6afd837c8504a : q11EdgeS001G034082E0AtanP3 = N3.frac (46031225406860387092723960372793606514123998215641133509442759489) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G034082E0AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G034082E0AtanP3_exact : (q11EdgeS001G034082E0AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G034082E0AtanP3 := by
  have hBridge1 : q11EdgeS001G034082E0AtanP3 = N3.frac (46031225406860387092723960372793606514123998215641133509442759489) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_a2b6afd837c8504a
  have hBridge2 : q11EdgeS001G034082E0AtanP2 = N3.frac (12844041229745828118355230694993383378925441) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_e5828a55e1415c7a
  have hBridge3 : q11EdgeS001G034082E0AtanDown = N3.frac (59865335777) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (59865335777 : Int) * (59865335777 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3583858427692956193729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G034082E0AtanDown * q11EdgeS001G034082E0AtanDown) = N3.frac (3583858427692956193729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G034082E0AtanDown ^ 2) = (q11EdgeS001G034082E0AtanDown * q11EdgeS001G034082E0AtanDown) := pow_two q11EdgeS001G034082E0AtanDown
  have hBridge10 : (q11EdgeS001G034082E0AtanDown ^ 2) = N3.frac (3583858427692956193729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (12844041229745828118355230694993383378925441 : Int) * (3583858427692956193729 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (46031225406860387092723960372793606514123998215641133509442759489 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G034082E0AtanP2 * (q11EdgeS001G034082E0AtanDown ^ 2)) = N3.frac (46031225406860387092723960372793606514123998215641133509442759489) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (46031225406860387092723960372793606514123998215641133509442759489 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (46031225406860387092723960372793606514123998215641133509442759489 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G034082E0AtanP2 * (q11EdgeS001G034082E0AtanDown ^ 2)) = q11EdgeS001G034082E0AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G034082E0AtanDown ^ 2) 2 q11EdgeS001G034082E0AtanP2 q11EdgeS001G034082E0AtanP3 q11EdgeS001G034082E0AtanP2_exact hBridge19
private theorem root158SharedFracBridge_902db04bd2480c22 : q11EdgeS001G034082E0AtanP4 = N3.frac (164969395111410724645360409010731984007775070984592345217894385298897434298295837044481) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G034082E0AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G034082E0AtanP4_exact : (q11EdgeS001G034082E0AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G034082E0AtanP4 := by
  have hBridge1 : q11EdgeS001G034082E0AtanP4 = N3.frac (164969395111410724645360409010731984007775070984592345217894385298897434298295837044481) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_902db04bd2480c22
  have hBridge2 : q11EdgeS001G034082E0AtanP3 = N3.frac (46031225406860387092723960372793606514123998215641133509442759489) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_a2b6afd837c8504a
  have hBridge3 : q11EdgeS001G034082E0AtanDown = N3.frac (59865335777) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (59865335777 : Int) * (59865335777 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3583858427692956193729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G034082E0AtanDown * q11EdgeS001G034082E0AtanDown) = N3.frac (3583858427692956193729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G034082E0AtanDown ^ 2) = (q11EdgeS001G034082E0AtanDown * q11EdgeS001G034082E0AtanDown) := pow_two q11EdgeS001G034082E0AtanDown
  have hBridge10 : (q11EdgeS001G034082E0AtanDown ^ 2) = N3.frac (3583858427692956193729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (46031225406860387092723960372793606514123998215641133509442759489 : Int) * (3583858427692956193729 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (164969395111410724645360409010731984007775070984592345217894385298897434298295837044481 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G034082E0AtanP3 * (q11EdgeS001G034082E0AtanDown ^ 2)) = N3.frac (164969395111410724645360409010731984007775070984592345217894385298897434298295837044481) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (164969395111410724645360409010731984007775070984592345217894385298897434298295837044481 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (164969395111410724645360409010731984007775070984592345217894385298897434298295837044481 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G034082E0AtanP3 * (q11EdgeS001G034082E0AtanDown ^ 2)) = q11EdgeS001G034082E0AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G034082E0AtanDown ^ 2) 3 q11EdgeS001G034082E0AtanP3 q11EdgeS001G034082E0AtanP4 q11EdgeS001G034082E0AtanP3_exact hBridge19
private theorem root158SharedFracBridge_cb0e5b5a23df33b2 : q11EdgeS001G034082E0AtanP5 = N3.frac (591226956981438493496630163931117196732161391618842775500299843896340152095270507382592944920936590626259649) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G034082E0AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G034082E0AtanP5_exact : (q11EdgeS001G034082E0AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G034082E0AtanP5 := by
  have hBridge1 : q11EdgeS001G034082E0AtanP5 = N3.frac (591226956981438493496630163931117196732161391618842775500299843896340152095270507382592944920936590626259649) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_cb0e5b5a23df33b2
  have hBridge2 : q11EdgeS001G034082E0AtanP4 = N3.frac (164969395111410724645360409010731984007775070984592345217894385298897434298295837044481) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_902db04bd2480c22
  have hBridge3 : q11EdgeS001G034082E0AtanDown = N3.frac (59865335777) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (59865335777 : Int) * (59865335777 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3583858427692956193729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G034082E0AtanDown * q11EdgeS001G034082E0AtanDown) = N3.frac (3583858427692956193729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G034082E0AtanDown ^ 2) = (q11EdgeS001G034082E0AtanDown * q11EdgeS001G034082E0AtanDown) := pow_two q11EdgeS001G034082E0AtanDown
  have hBridge10 : (q11EdgeS001G034082E0AtanDown ^ 2) = N3.frac (3583858427692956193729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (164969395111410724645360409010731984007775070984592345217894385298897434298295837044481 : Int) * (3583858427692956193729 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (591226956981438493496630163931117196732161391618842775500299843896340152095270507382592944920936590626259649 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G034082E0AtanP4 * (q11EdgeS001G034082E0AtanDown ^ 2)) = N3.frac (591226956981438493496630163931117196732161391618842775500299843896340152095270507382592944920936590626259649) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (591226956981438493496630163931117196732161391618842775500299843896340152095270507382592944920936590626259649 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (591226956981438493496630163931117196732161391618842775500299843896340152095270507382592944920936590626259649 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G034082E0AtanP4 * (q11EdgeS001G034082E0AtanDown ^ 2)) = q11EdgeS001G034082E0AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G034082E0AtanDown ^ 2) 4 q11EdgeS001G034082E0AtanP4 q11EdgeS001G034082E0AtanP5 q11EdgeS001G034082E0AtanP4_exact hBridge19
private theorem root158SharedFracBridge_f2fc6772433c5aa4 : q11EdgeS001G034082E0AtanP6 = N3.frac (2118873712457189209239919550863474571518889741667371887980339787841061002069717659357083033744117650511551013240847269767099541121) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS001G034082E0AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G034082E0AtanP6_exact : (q11EdgeS001G034082E0AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G034082E0AtanP6 := by
  have hBridge1 : q11EdgeS001G034082E0AtanP6 = N3.frac (2118873712457189209239919550863474571518889741667371887980339787841061002069717659357083033744117650511551013240847269767099541121) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_f2fc6772433c5aa4
  have hBridge2 : q11EdgeS001G034082E0AtanP5 = N3.frac (591226956981438493496630163931117196732161391618842775500299843896340152095270507382592944920936590626259649) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_cb0e5b5a23df33b2
  have hBridge3 : q11EdgeS001G034082E0AtanDown = N3.frac (59865335777) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (59865335777 : Int) * (59865335777 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3583858427692956193729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G034082E0AtanDown * q11EdgeS001G034082E0AtanDown) = N3.frac (3583858427692956193729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G034082E0AtanDown ^ 2) = (q11EdgeS001G034082E0AtanDown * q11EdgeS001G034082E0AtanDown) := pow_two q11EdgeS001G034082E0AtanDown
  have hBridge10 : (q11EdgeS001G034082E0AtanDown ^ 2) = N3.frac (3583858427692956193729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (591226956981438493496630163931117196732161391618842775500299843896340152095270507382592944920936590626259649 : Int) * (3583858427692956193729 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (2118873712457189209239919550863474571518889741667371887980339787841061002069717659357083033744117650511551013240847269767099541121 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G034082E0AtanP5 * (q11EdgeS001G034082E0AtanDown ^ 2)) = N3.frac (2118873712457189209239919550863474571518889741667371887980339787841061002069717659357083033744117650511551013240847269767099541121) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2118873712457189209239919550863474571518889741667371887980339787841061002069717659357083033744117650511551013240847269767099541121 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (2118873712457189209239919550863474571518889741667371887980339787841061002069717659357083033744117650511551013240847269767099541121 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G034082E0AtanP5 * (q11EdgeS001G034082E0AtanDown ^ 2)) = q11EdgeS001G034082E0AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G034082E0AtanDown ^ 2) 5 q11EdgeS001G034082E0AtanP5 q11EdgeS001G034082E0AtanP6 q11EdgeS001G034082E0AtanP5_exact hBridge19
def q11EdgeS001G034082E0AtanSeries : QI := ⟨((646916123744676347553511232943626175993442773783471749454563648172304919986362012088655048338553373932731638750164413851342169469844397786574555621847970670771 : Rat) / (3465 * 2 ^ 520)), ((646916123755493273899610593608877691853786973018961647906219274155030438788322339890615340991279135512007606541361891091656071676970263615159004374864883291981 : Rat) / (3465 * 2 ^ 520))⟩
def q11EdgeS001G034082E0AtanShifted : QI := ⟨((646916123744676347553511232943626175993442773783471749454563648172304919986362012088655048338553373932731638750164413851342169469844397786574555621847970670771 : Rat) / (3465 * 2 ^ 520)), ((646916123755493273899610593608877691853786973018961647906219274155030438788322339890615340991279135512007606541361891091656071676970263615159004374864883291981 : Rat) / (3465 * 2 ^ 520))⟩
def q11EdgeS001G034082E0AtanPositive : QI := ⟨((343989869211344392817186821867738093639715838467184707642858273206439775828457739583938622796376950239135797221752377259256621384985156411007991777844411342189840803778057639 : Rat) / (66089630126953125 * 2 ^ 520)), ((343989869211550709315095712980945584990202115378110238404505537863845951478307437984763266131317058674400148888745085986574521689866339439445244165350218418610365830482307673 : Rat) / (66089630126953125 * 2 ^ 520))⟩
def q11EdgeS001G034082E0AtanValue : QI := ⟨((833651271147 : Rat) / 549755813888), ((208412817787 : Rat) / 137438953472)⟩
private theorem root158SharedFracBridge_11fe58e8dff57980 : q11EdgeS001G034082E0AtanSeries.lo = N3.frac (646916123744676347553511232943626175993442773783471749454563648172304919986362012088655048338553373932731638750164413851342169469844397786574555621847970670771) (((3465 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G034082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_028d98267185fcad : q11EdgeS001G034082E0AtanSeries.hi = N3.frac (646916123755493273899610593608877691853786973018961647906219274155030438788322339890615340991279135512007606541361891091656071676970263615159004374864883291981) (((3465 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G034082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G034082E0AtanSeries_exact : atser q11EdgeS001G034082E0AtanRatio = q11EdgeS001G034082E0AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G034082E0AtanRatio q11EdgeS001G034082E0AtanDown q11EdgeS001G034082E0AtanUp q11EdgeS001G034082E0AtanH0 q11EdgeS001G034082E0AtanP6 q11EdgeS001G034082E0AtanSeries
    q11EdgeS001G034082E0AtanDown_exact q11EdgeS001G034082E0AtanUp_exact q11EdgeS001G034082E0AtanH0_exact q11EdgeS001G034082E0AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G034082E0AtanDown = N3.frac (59865335777) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G034082E0AtanUp = N3.frac (29932667889) (549755813888) := rfl
  have hBridge6 : q11EdgeS001G034082E0AtanH0 = N3.frac (8938669909125291643968876777497440437211020132176484867081955068492699740947655689527266384091632398501261740259113909918853) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_97099701762e6bfc
  have hBridge7 : q11EdgeS001G034082E0AtanP6 = N3.frac (2118873712457189209239919550863474571518889741667371887980339787841061002069717659357083033744117650511551013240847269767099541121) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_f2fc6772433c5aa4
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (59865335777 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 59865335777 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G034082E0AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (59865335777 : Int) * (8938669909125291643968876777497440437211020132176484867081955068492699740947655689527266384091632398501261740259113909918853 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (535116475509551660629249145222421989531695405617452188391420454352942503265072324034534264480570224672329905638775213201783465667703781 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G034082E0AtanDown * q11EdgeS001G034082E0AtanH0) = N3.frac (535116475509551660629249145222421989531695405617452188391420454352942503265072324034534264480570224672329905638775213201783465667703781) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (59865335777 : Int) * (2118873712457189209239919550863474571518889741667371887980339787841061002069717659357083033744117650511551013240847269767099541121 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (126847086265308179748768894864908935508879535283158005919073471773658058796843739640998281758361424646466337224727894776581114616591283986017 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G034082E0AtanDown * q11EdgeS001G034082E0AtanP6) = N3.frac (126847086265308179748768894864908935508879535283158005919073471773658058796843739640998281758361424646466337224727894776581114616591283986017) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (126847086265308179748768894864908935508879535283158005919073471773658058796843739640998281758361424646466337224727894776581114616591283986017 : Int) * 1 * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (9757468174254475365289914989608379654529195021781385070697959367204466061295672280076790904489340357420487478825222675121624201276252614309 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G034082E0AtanDown * q11EdgeS001G034082E0AtanP6) / (13 : Rat)) = N3.frac (9757468174254475365289914989608379654529195021781385070697959367204466061295672280076790904489340357420487478825222675121624201276252614309) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt31 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : ((535116475509551660629249145222421989531695405617452188391420454352942503265072324034534264480570224672329905638775213201783465667703781 : Int) * ((1 * 2 ^ 520 : Nat) : Int) - (9757468174254475365289914989608379654529195021781385070697959367204466061295672280076790904489340357420487478825222675121624201276252614309 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((3465 * 2 ^ 520 : Nat) : Int) : Int) = (646916123744676347553511232943626175993442773783471749454563648172304919986362012088655048338553373932731638750164413851342169469844397786574555621847970670771 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((1 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G034082E0AtanDown * q11EdgeS001G034082E0AtanH0) - ((q11EdgeS001G034082E0AtanDown * q11EdgeS001G034082E0AtanP6) / (13 : Rat))) = N3.frac (646916123744676347553511232943626175993442773783471749454563648172304919986362012088655048338553373932731638750164413851342169469844397786574555621847970670771) (((3465 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt36 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt37 : ((535116475509551660629249145222421989531695405617452188391420454352942503265072324034534264480570224672329905638775213201783465667703781 : Int) * ((1 * 2 ^ 520 : Nat) : Int) + (9757468174254475365289914989608379654529195021781385070697959367204466061295672280076790904489340357420487478825222675121624201276252614309 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((3465 * 2 ^ 520 : Nat) : Int) : Int) = (646916123744676415172765680527140457452553651769542755341885149117303459923220426815604853117562274864892606861293090775320397728637536379430270466278587832141 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((1 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G034082E0AtanDown * q11EdgeS001G034082E0AtanH0) + ((q11EdgeS001G034082E0AtanDown * q11EdgeS001G034082E0AtanP6) / (13 : Rat))) = N3.frac (646916123744676415172765680527140457452553651769542755341885149117303459923220426815604853117562274864892606861293090775320397728637536379430270466278587832141) (((3465 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((29932667889 : Int) * 1099511627776 - (59865335777 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS001G034082E0AtanUp - q11EdgeS001G034082E0AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt47 : ((646916123744676415172765680527140457452553651769542755341885149117303459923220426815604853117562274864892606861293090775320397728637536379430270466278587832141 : Int) * 1099511627776 + (1 : Int) * ((3465 * 2 ^ 520 : Nat) : Int)) * (((3465 * 2 ^ 520 : Nat) : Int) : Int) = (646916123755493273899610593608877691853786973018961647906219274155030438788322339890615340991279135512007606541361891091656071676970263615159004374864883291981 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G034082E0AtanDown * q11EdgeS001G034082E0AtanH0) + ((q11EdgeS001G034082E0AtanDown * q11EdgeS001G034082E0AtanP6) / (13 : Rat))) + (q11EdgeS001G034082E0AtanUp - q11EdgeS001G034082E0AtanDown)) = N3.frac (646916123755493273899610593608877691853786973018961647906219274155030438788322339890615340991279135512007606541361891091656071676970263615159004374864883291981) (((3465 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G034082E0AtanSeries.lo = N3.frac (646916123744676347553511232943626175993442773783471749454563648172304919986362012088655048338553373932731638750164413851342169469844397786574555621847970670771) (((3465 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_11fe58e8dff57980
  have hBridge52 : q11EdgeS001G034082E0AtanSeries.hi = N3.frac (646916123755493273899610593608877691853786973018961647906219274155030438788322339890615340991279135512007606541361891091656071676970263615159004374864883291981) (((3465 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_028d98267185fcad
  have hInt53 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt54 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt55 : (646916123744676347553511232943626175993442773783471749454563648172304919986362012088655048338553373932731638750164413851342169469844397786574555621847970670771 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) = (646916123744676347553511232943626175993442773783471749454563648172304919986362012088655048338553373932731638750164413851342169469844397786574555621847970670771 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G034082E0AtanDown * q11EdgeS001G034082E0AtanH0) - ((q11EdgeS001G034082E0AtanDown * q11EdgeS001G034082E0AtanP6) / (13 : Rat))) = q11EdgeS001G034082E0AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt58 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt59 : (646916123755493273899610593608877691853786973018961647906219274155030438788322339890615340991279135512007606541361891091656071676970263615159004374864883291981 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) = (646916123755493273899610593608877691853786973018961647906219274155030438788322339890615340991279135512007606541361891091656071676970263615159004374864883291981 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G034082E0AtanDown * q11EdgeS001G034082E0AtanH0) + ((q11EdgeS001G034082E0AtanDown * q11EdgeS001G034082E0AtanP6) / (13 : Rat))) + (q11EdgeS001G034082E0AtanUp - q11EdgeS001G034082E0AtanDown)) = q11EdgeS001G034082E0AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_2c290ed07f47320d : q11EdgeS001G034082E0AtanShifted.lo = N3.frac (646916123744676347553511232943626175993442773783471749454563648172304919986362012088655048338553373932731638750164413851342169469844397786574555621847970670771) (((3465 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G034082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_97fa4b9a52cad03e : q11EdgeS001G034082E0AtanShifted.hi = N3.frac (646916123755493273899610593608877691853786973018961647906219274155030438788322339890615340991279135512007606541361891091656071676970263615159004374864883291981) (((3465 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G034082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G034082E0AtanShifted_exact : atanS q11EdgeS001G034082E0AtanReduced = q11EdgeS001G034082E0AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G034082E0AtanReduced q11EdgeS001G034082E0AtanRatio q11EdgeS001G034082E0AtanIndex q11EdgeS001G034082E0AtanSeries q11EdgeS001G034082E0AtanShifted
    q11EdgeS001G034082E0AtanIndex_exact q11EdgeS001G034082E0AtanRatio_exact q11EdgeS001G034082E0AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G034082E0AtanSeries.lo = N3.frac (646916123744676347553511232943626175993442773783471749454563648172304919986362012088655048338553373932731638750164413851342169469844397786574555621847970670771) (((3465 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_11fe58e8dff57980
  have hBridge5 : q11EdgeS001G034082E0AtanSeries.hi = N3.frac (646916123755493273899610593608877691853786973018961647906219274155030438788322339890615340991279135512007606541361891091656071676970263615159004374864883291981) (((3465 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_028d98267185fcad
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt8 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt9 : ((0 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) + (646916123744676347553511232943626175993442773783471749454563648172304919986362012088655048338553373932731638750164413851342169469844397786574555621847970670771 : Int) * 1) * (((3465 * 2 ^ 520 : Nat) : Int) : Int) = (646916123744676347553511232943626175993442773783471749454563648172304919986362012088655048338553373932731638750164413851342169469844397786574555621847970670771 : Int) * 1 * ((3465 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G034082E0AtanSeries.lo) = N3.frac (646916123744676347553511232943626175993442773783471749454563648172304919986362012088655048338553373932731638750164413851342169469844397786574555621847970670771) (((3465 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt13 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : ((0 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) + (646916123755493273899610593608877691853786973018961647906219274155030438788322339890615340991279135512007606541361891091656071676970263615159004374864883291981 : Int) * 1) * (((3465 * 2 ^ 520 : Nat) : Int) : Int) = (646916123755493273899610593608877691853786973018961647906219274155030438788322339890615340991279135512007606541361891091656071676970263615159004374864883291981 : Int) * 1 * ((3465 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G034082E0AtanSeries.hi) = N3.frac (646916123755493273899610593608877691853786973018961647906219274155030438788322339890615340991279135512007606541361891091656071676970263615159004374864883291981) (((3465 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G034082E0AtanShifted.lo = N3.frac (646916123744676347553511232943626175993442773783471749454563648172304919986362012088655048338553373932731638750164413851342169469844397786574555621847970670771) (((3465 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2c290ed07f47320d
  have hBridge17 : q11EdgeS001G034082E0AtanShifted.hi = N3.frac (646916123755493273899610593608877691853786973018961647906219274155030438788322339890615340991279135512007606541361891091656071676970263615159004374864883291981) (((3465 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_97fa4b9a52cad03e
  have hInt18 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt19 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt20 : (646916123744676347553511232943626175993442773783471749454563648172304919986362012088655048338553373932731638750164413851342169469844397786574555621847970670771 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) = (646916123744676347553511232943626175993442773783471749454563648172304919986362012088655048338553373932731638750164413851342169469844397786574555621847970670771 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G034082E0AtanSeries.lo) = q11EdgeS001G034082E0AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt24 : (646916123755493273899610593608877691853786973018961647906219274155030438788322339890615340991279135512007606541361891091656071676970263615159004374864883291981 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) = (646916123755493273899610593608877691853786973018961647906219274155030438788322339890615340991279135512007606541361891091656071676970263615159004374864883291981 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G034082E0AtanSeries.hi) = q11EdgeS001G034082E0AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G034082E0AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_67deb0d9db17c3aa : q11EdgeS001G034082E0AtanPositive.lo = N3.frac (343989869211344392817186821867738093639715838467184707642858273206439775828457739583938622796376950239135797221752377259256621384985156411007991777844411342189840803778057639) (((66089630126953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G034082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_bdb10eda611f0c91 : q11EdgeS001G034082E0AtanPositive.hi = N3.frac (343989869211550709315095712980945584990202115378110238404505537863845951478307437984763266131317058674400148888745085986574521689866339439445244165350218418610365830482307673) (((66089630126953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G034082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G034082E0AtanPositive_exact : atanP q11EdgeS001G034082E0AtanMagnitude = q11EdgeS001G034082E0AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G034082E0AtanMagnitude q11EdgeS001G034082E0AtanReduced q11EdgeS001G034082E0AtanShifted q11EdgeS001G034082E0AtanPositive
    q11EdgeS001G034082E0AtanReduced_exact q11EdgeS001G034082E0AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G034082E0AtanMagnitude = N3.frac (481181703427379955929) (26198999190000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (26198999190000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26198999189999999999 rfl
  have hInt7 : (1 : Int) * 26198999190000000000 < (481181703427379955929 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 454982704237379955928 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G034082E0AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G034082E0AtanShifted.lo = N3.frac (646916123744676347553511232943626175993442773783471749454563648172304919986362012088655048338553373932731638750164413851342169469844397786574555621847970670771) (((3465 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2c290ed07f47320d
  have hBridge24 : q11EdgeS001G034082E0AtanShifted.hi = N3.frac (646916123755493273899610593608877691853786973018961647906219274155030438788322339890615340991279135512007606541361891091656071676970263615159004374864883291981) (((3465 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_97fa4b9a52cad03e
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (((66089630126953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt33 : ((157079632679489661923 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) - (646916123755493273899610593608877691853786973018961647906219274155030438788322339890615340991279135512007606541361891091656071676970263615159004374864883291981 : Int) * 100000000000000000000) * (((66089630126953125 * 2 ^ 520 : Nat) : Int) : Int) = (343989869211344392817186821867738093639715838467184707642858273206439775828457739583938622796376950239135797221752377259256621384985156411007991777844411342189840803778057639 : Int) * 100000000000000000000 * ((3465 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G034082E0AtanShifted.hi) = N3.frac (343989869211344392817186821867738093639715838467184707642858273206439775828457739583938622796376950239135797221752377259256621384985156411007991777844411342189840803778057639) (((66089630126953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt42 : (((66089630126953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt43 : ((314159265358979323847 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) - (646916123744676347553511232943626175993442773783471749454563648172304919986362012088655048338553373932731638750164413851342169469844397786574555621847970670771 : Int) * 200000000000000000000) * (((66089630126953125 * 2 ^ 520 : Nat) : Int) : Int) = (343989869211550709315095712980945584990202115378110238404505537863845951478307437984763266131317058674400148888745085986574521689866339439445244165350218418610365830482307673 : Int) * 200000000000000000000 * ((3465 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G034082E0AtanShifted.lo) = N3.frac (343989869211550709315095712980945584990202115378110238404505537863845951478307437984763266131317058674400148888745085986574521689866339439445244165350218418610365830482307673) (((66089630126953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G034082E0AtanPositive.lo = N3.frac (343989869211344392817186821867738093639715838467184707642858273206439775828457739583938622796376950239135797221752377259256621384985156411007991777844411342189840803778057639) (((66089630126953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_67deb0d9db17c3aa
  have hBridge46 : q11EdgeS001G034082E0AtanPositive.hi = N3.frac (343989869211550709315095712980945584990202115378110238404505537863845951478307437984763266131317058674400148888745085986574521689866339439445244165350218418610365830482307673) (((66089630126953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bdb10eda611f0c91
  have hInt47 : (((66089630126953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt48 : (((66089630126953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt49 : (343989869211344392817186821867738093639715838467184707642858273206439775828457739583938622796376950239135797221752377259256621384985156411007991777844411342189840803778057639 : Int) * ((66089630126953125 * 2 ^ 520 : Nat) : Int) = (343989869211344392817186821867738093639715838467184707642858273206439775828457739583938622796376950239135797221752377259256621384985156411007991777844411342189840803778057639 : Int) * ((66089630126953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G034082E0AtanShifted.hi) = q11EdgeS001G034082E0AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((66089630126953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt52 : (((66089630126953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt53 : (343989869211550709315095712980945584990202115378110238404505537863845951478307437984763266131317058674400148888745085986574521689866339439445244165350218418610365830482307673 : Int) * ((66089630126953125 * 2 ^ 520 : Nat) : Int) = (343989869211550709315095712980945584990202115378110238404505537863845951478307437984763266131317058674400148888745085986574521689866339439445244165350218418610365830482307673 : Int) * ((66089630126953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G034082E0AtanShifted.lo) = q11EdgeS001G034082E0AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G034082E0AtanValue_exact : atanI q11EdgeS001G034082E0AtanArgument = q11EdgeS001G034082E0AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G034082E0AtanArgument q11EdgeS001G034082E0AtanMagnitude q11EdgeS001G034082E0AtanPositive q11EdgeS001G034082E0AtanValue
    q11EdgeS001G034082E0AtanMagnitude_exact q11EdgeS001G034082E0AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G034082E0AtanArgument = N3.frac (481181703427379955929) (26198999190000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (26198999190000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26198999189999999999 rfl
  have hInt7 : (0 : Int) * 26198999190000000000 ≤ (481181703427379955929 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 481181703427379955929 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G034082E0AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G034082E0AtanPositive.lo = N3.frac (343989869211344392817186821867738093639715838467184707642858273206439775828457739583938622796376950239135797221752377259256621384985156411007991777844411342189840803778057639) (((66089630126953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_67deb0d9db17c3aa
  have hBridge10 : q11EdgeS001G034082E0AtanPositive.hi = N3.frac (343989869211550709315095712980945584990202115378110238404505537863845951478307437984763266131317058674400148888745085986574521689866339439445244165350218418610365830482307673) (((66089630126953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bdb10eda611f0c91
  have hInt11 : 0 < ((66089630126953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 66089630126953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt12 : (1667302542294 : Int) * ((66089630126953125 * 2 ^ 520 : Nat) : Int) ≤ (343989869211344392817186821867738093639715838467184707642858273206439775828457739583938622796376950239135797221752377259256621384985156411007991777844411342189840803778057639 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 87434786070075687983762020166044675682996813113428477044078382144491818309828462233819766595685756388464541231326241198161378089253913621163826834418707372316365288441380864 rfl
  have hInt13 : (343989869211344392817186821867738093639715838467184707642858273206439775828457739583938622796376950239135797221752377259256621384985156411007991777844411342189840803778057639 : Int) * 1099511627776 < ((1667302542294 : Int)+1) * ((66089630126953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 139411183057126943608152025824107945565616480677355912867113709664570253781015484419590850802499401702091905978713671722777377789375944117431840127525049427683634711558619135 rfl
  have hBridge14 : (rdn q11EdgeS001G034082E0AtanPositive.lo) = N3.frac (1667302542294) 1099511627776 := root129_rdn_cert (1667302542294 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((66089630126953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 66089630126953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt16 : ((1667302542296 : Int)-1) * ((66089630126953125 * 2 ^ 520 : Nat) : Int) < (343989869211550709315095712980945584990202115378110238404505537863845951478307437984763266131317058674400148888745085986574521689866339439445244165350218418610365830482307673 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 87436205395721624417757481386498909915998805778189121735425453096646244652352209515036950324956220538360357518032211119618852080252725946020423120226050180452188709084725247 rfl
  have hInt17 : (343989869211550709315095712980945584990202115378110238404505537863845951478307437984763266131317058674400148888745085986574521689866339439445244165350218418610365830482307673 : Int) * 1099511627776 ≤ (1667302542296 : Int) * ((66089630126953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 139409763731481007174156564603653711332614488012595268175766638712415827438491737138373667073228937552196089692007701801319903798377131792575243841717706619547811290915274752 rfl
  have hBridge18 : (rup q11EdgeS001G034082E0AtanPositive.hi) = N3.frac (1667302542296) 1099511627776 := root129_rup_cert (1667302542296 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G034082E0AtanValue.lo = N3.frac (833651271147) (549755813888) := rfl
  have hBridge20 : q11EdgeS001G034082E0AtanValue.hi = N3.frac (208412817787) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1667302542294 : Int) * 549755813888 = (833651271147 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G034082E0AtanPositive.lo) = q11EdgeS001G034082E0AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1667302542296 : Int) * 137438953472 = (208412817787 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G034082E0AtanPositive.hi) = q11EdgeS001G034082E0AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G034082E0 : EV := ⟨⟨((-54441589537 : Rat) / 549755813888), ((-27220794695 : Rat) / 274877906944)⟩, ⟨((240831750065 : Rat) / 274877906944), ((481663500191 : Rat) / 549755813888)⟩, ⟨((833651271147 : Rat) / 549755813888), ((208412817787 : Rat) / 137438953472)⟩⟩
theorem q11EdgeS001G034082E0AtU_exact : edge q11EdgeS001G034082E0U q11EdgeS001G034082Y = q11EdgeS001G034082E0 := by
  refine q11Edge082_exact q11EdgeS001G034082E0U q11EdgeS001G034082Y q11EdgeS001G034082E0LogArgument q11EdgeS001G034082E0AtanArgument q11EdgeS001G034082E0LogValue q11EdgeS001G034082E0AtanValue q11EdgeS001G034082E0
    q11EdgeS001G034082E0LogArgument_exact q11EdgeS001G034082E0AtanArgument_exact q11EdgeS001G034082E0LogValue_exact q11EdgeS001G034082E0AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G034082E0U = N3.frac (481181703427379955929) (200654437900266605000) := rfl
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
  have hInt18 : (0 : Int) * 200654437900266605000 ≤ (481181703427379955929 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 481181703427379955929 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G034082E0U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (40130887580053321 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40130887580053320 rfl
  have hInt22 : (0 : Int) * 40130887580053321 ≤ (5239799838000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5239799838000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G034082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G034082E0LogValue.lo = N3.frac (240831750065) (137438953472) := rfl
  have hBridge25 : q11EdgeS001G034082E0LogValue.hi = N3.frac (481663500191) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (240831750065 : Int) * (274877906944 : Int) = (240831750065 : Int) * 2 * 137438953472 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G034082E0LogValue.lo) = N3.frac (240831750065) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (481663500191 : Int) * (549755813888 : Int) = (481663500191 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G034082E0LogValue.hi) = N3.frac (481663500191) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G034082E0AtanValue.lo = N3.frac (833651271147) (549755813888) := rfl
  have hBridge37 : q11EdgeS001G034082E0AtanValue.hi = N3.frac (208412817787) (137438953472) := rfl
  have hInt38 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((240831750065 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-34046156879 : Int) * 274877906944 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G034082E0LogValue.lo) - (1 : Rat)) = N3.frac (-34046156879) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (200654437900266605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (55155471909050110601980805120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (481181703427379955929 : Int) * (-34046156879 : Int) * (55155471909050110601980805120000 : Int) = (-16382387762193029963498840185591 : Int) * 200654437900266605000 * 274877906944 := rfl
  have hBridge47 : (q11EdgeS001G034082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G034082E0LogValue.lo) - (1 : Rat))) = N3.frac (-16382387762193029963498840185591) (55155471909050110601980805120000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (40130887580053321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (172360849715781595631190016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (5239799838000000 : Int) * (833651271147 : Int) * (172360849715781595631190016 : Int) = (34126295277379255267078125 : Int) * 40130887580053321 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS001G034082Y * q11EdgeS001G034082E0AtanValue.lo) = N3.frac (34126295277379255267078125) (172360849715781595631190016) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (55155471909050110601980805120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (172360849715781595631190016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (55155471909050110601980805120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-16382387762193029963498840185591 : Int) * 172360849715781595631190016 + (34126295277379255267078125 : Int) * 55155471909050110601980805120000) * (55155471909050110601980805120000 : Int) = (-5461973273431668278033840185591 : Int) * 55155471909050110601980805120000 * 172360849715781595631190016 := rfl
  have hBridge57 : ((q11EdgeS001G034082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G034082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS001G034082Y * q11EdgeS001G034082E0AtanValue.lo)) = N3.frac (-5461973273431668278033840185591) (55155471909050110601980805120000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((481663500191 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-68092313697 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G034082E0LogValue.hi) - (1 : Rat)) = N3.frac (-68092313697) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (200654437900266605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (110310943818100221203961610240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (481181703427379955929 : Int) * (-68092313697 : Int) * (110310943818100221203961610240000 : Int) = (-32764775495033976017927503059513 : Int) * 200654437900266605000 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS001G034082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G034082E0LogValue.hi) - (1 : Rat))) = N3.frac (-32764775495033976017927503059513) (110310943818100221203961610240000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (40130887580053321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (43090212428945398907797504 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (5239799838000000 : Int) * (208412817787 : Int) * (43090212428945398907797504 : Int) = (8531573819355047800828125 : Int) * 40130887580053321 * 137438953472 := rfl
  have hBridge72 : (q11EdgeS001G034082Y * q11EdgeS001G034082E0AtanValue.hi) = N3.frac (8531573819355047800828125) (43090212428945398907797504) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (110310943818100221203961610240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (43090212428945398907797504 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (110310943818100221203961610240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-32764775495033976017927503059513 : Int) * 43090212428945398907797504 + (8531573819355047800828125 : Int) * 110310943818100221203961610240000) * (110310943818100221203961610240000 : Int) = (-10923946517485053647807503059513 : Int) * 110310943818100221203961610240000 * 43090212428945398907797504 := rfl
  have hBridge77 : ((q11EdgeS001G034082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G034082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS001G034082Y * q11EdgeS001G034082E0AtanValue.hi)) = N3.frac (-10923946517485053647807503059513) (110310943818100221203961610240000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (55155471909050110601980805120000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-108883179074 : Int) * 55155471909050110601980805120000 ≤ (-5461973273431668278033840185591 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 44219112026731375720253708304384 rfl
  have hInt80 : (-5461973273431668278033840185591 : Int) * 1099511627776 < ((-108883179074 : Int)+1) * 55155471909050110601980805120000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10936359882318734881727096815615 rfl
  have hBridge81 : (rdn ((q11EdgeS001G034082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G034082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS001G034082Y * q11EdgeS001G034082E0AtanValue.lo))) = N3.frac (-108883179074) 1099511627776 := root129_rdn_cert (-108883179074 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (110310943818100221203961610240000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-108883178780 : Int)-1) * 110310943818100221203961610240000 < (-10923946517485053647807503059513 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 69095347075084770751321485606911 rfl
  have hInt84 : (-10923946517485053647807503059513 : Int) * 1099511627776 ≤ (-108883178780 : Int) * 110310943818100221203961610240000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 41215596743015450452640124633088 rfl
  have hBridge85 : (rup ((q11EdgeS001G034082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G034082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS001G034082Y * q11EdgeS001G034082E0AtanValue.hi))) = N3.frac (-108883178780) 1099511627776 := root129_rup_cert (-108883178780 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G034082E0.g.lo = N3.frac (-54441589537) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-108883179074 : Int) * 549755813888 = (-54441589537 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G034082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G034082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS001G034082Y * q11EdgeS001G034082E0AtanValue.lo))) = q11EdgeS001G034082E0.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G034082E0.g.hi = N3.frac (-27220794695) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-108883178780 : Int) * 274877906944 = (-27220794695 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G034082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G034082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS001G034082Y * q11EdgeS001G034082E0AtanValue.hi))) = q11EdgeS001G034082E0.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G034082E0.l.lo = N3.frac (240831750065) (274877906944) := rfl
  have hInt97 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (240831750065 : Int) * 274877906944 = (240831750065 : Int) * 274877906944 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G034082E0LogValue.lo) = q11EdgeS001G034082E0.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G034082E0.l.hi = N3.frac (481663500191) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (481663500191 : Int) * 549755813888 = (481663500191 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G034082E0LogValue.hi) = q11EdgeS001G034082E0.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G034082E0.a.lo = N3.frac (833651271147) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (833651271147 : Int) * 549755813888 = (833651271147 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS001G034082E0AtanValue.lo = q11EdgeS001G034082E0.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G034082E0.a.hi = N3.frac (208412817787) (137438953472) := rfl
  have hInt112 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (208412817787 : Int) * 137438953472 = (208412817787 : Int) * 137438953472 := rfl
  have hBridge115 : q11EdgeS001G034082E0AtanValue.hi = q11EdgeS001G034082E0.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G034082E0_exact : edge (q11EdgeS001G034082X) q11EdgeS001G034082Y = q11EdgeS001G034082E0 := by
  rw [q11EdgeS001G034082E0U_exact]
  exact q11EdgeS001G034082E0AtU_exact

end Li2Lean.P0.Q11Data
end
