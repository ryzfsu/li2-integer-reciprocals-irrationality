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
def q11EdgeS001G034082F02U : Rat := ((982817798178046468429 : Rat) / 200654437900266605000)
def q11EdgeS001G034082F02LogArgument : Rat := ((966617211974100900773933143604038893728041 : Rat) / 40262203449071947362832730078226025000000)
def q11EdgeS001G034082F02AtanArgument : Rat := ((982817798178046468429 : Rat) / 26198999190000000000)
theorem q11EdgeS001G034082F02U_exact : q11EdgeS001G034082X + frequencyEdge 2 = q11EdgeS001G034082F02U := by
  have hBridge1 : q11EdgeS001G034082X = N3.frac (481181703427379955929) (200654437900266605000) := rfl
  have hBridge2 : frequencyEdge 2 = N3.frac (5) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200654437900266605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (200654437900266605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((481181703427379955929 : Int) * 2 + (5 : Int) * 200654437900266605000) * (200654437900266605000 : Int) = (982817798178046468429 : Int) * 200654437900266605000 * 2 := rfl
  have hBridge7 : (q11EdgeS001G034082X + frequencyEdge 2) = N3.frac (982817798178046468429) (200654437900266605000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G034082F02U = N3.frac (982817798178046468429) (200654437900266605000) := rfl
  have hInt9 : (200654437900266605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (200654437900266605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (982817798178046468429 : Int) * 200654437900266605000 = (982817798178046468429 : Int) * 200654437900266605000 := rfl
  have hBridge12 : (q11EdgeS001G034082X + frequencyEdge 2) = q11EdgeS001G034082F02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G034082F02LogArgument_exact : q11EdgeS001G034082F02U ^ 2 + q11EdgeS001G034082Y ^ 2 = q11EdgeS001G034082F02LogArgument := by
  have hBridge1 : q11EdgeS001G034082F02U = N3.frac (982817798178046468429) (200654437900266605000) := rfl
  have hInt2 : (200654437900266605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (200654437900266605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (40262203449071947362832730078226025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (982817798178046468429 : Int) * (982817798178046468429 : Int) * (40262203449071947362832730078226025000000 : Int) = (965930824415543280117833143604038893728041 : Int) * 200654437900266605000 * 200654437900266605000 := rfl
  have hBridge6 : (q11EdgeS001G034082F02U * q11EdgeS001G034082F02U) = N3.frac (965930824415543280117833143604038893728041) (40262203449071947362832730078226025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G034082F02U ^ 2) = (q11EdgeS001G034082F02U * q11EdgeS001G034082F02U) := pow_two q11EdgeS001G034082F02U
  have hBridge8 : (q11EdgeS001G034082F02U ^ 2) = N3.frac (965930824415543280117833143604038893728041) (40262203449071947362832730078226025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((965930824415543280117833143604038893728041 : Int) * 1610488137962877894513309203129041 + (27455502342304826244000000000000 : Int) * 40262203449071947362832730078226025000000) * (40262203449071947362832730078226025000000 : Int) = (966617211974100900773933143604038893728041 : Int) * 40262203449071947362832730078226025000000 * 1610488137962877894513309203129041 := rfl
  have hBridge21 : ((q11EdgeS001G034082F02U ^ 2) + (q11EdgeS001G034082Y ^ 2)) = N3.frac (966617211974100900773933143604038893728041) (40262203449071947362832730078226025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G034082F02LogArgument = N3.frac (966617211974100900773933143604038893728041) (40262203449071947362832730078226025000000) := rfl
  have hInt23 : (40262203449071947362832730078226025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (40262203449071947362832730078226025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (966617211974100900773933143604038893728041 : Int) * 40262203449071947362832730078226025000000 = (966617211974100900773933143604038893728041 : Int) * 40262203449071947362832730078226025000000 := rfl
  have hBridge26 : ((q11EdgeS001G034082F02U ^ 2) + (q11EdgeS001G034082Y ^ 2)) = q11EdgeS001G034082F02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G034082F02AtanArgument_exact : q11EdgeS001G034082F02U / q11EdgeS001G034082Y = q11EdgeS001G034082F02AtanArgument := by
  have hBridge1 : q11EdgeS001G034082F02U = N3.frac (982817798178046468429) (200654437900266605000) := rfl
  have hBridge2 : q11EdgeS001G034082Y = N3.frac (5239799838000000) (40130887580053321) := rfl
  have hInt3 : (200654437900266605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (40130887580053321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (26198999190000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5239799838000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (982817798178046468429 : Int) * 40130887580053321 * (26198999190000000000 : Int) = (982817798178046468429 : Int) * 200654437900266605000 * (5239799838000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G034082F02U / q11EdgeS001G034082Y) = N3.frac (982817798178046468429) (26198999190000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G034082F02AtanArgument = N3.frac (982817798178046468429) (26198999190000000000) := rfl
  have hInt10 : (26198999190000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (26198999190000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (982817798178046468429 : Int) * 26198999190000000000 = (982817798178046468429 : Int) * 26198999190000000000 := rfl
  have hBridge13 : (q11EdgeS001G034082F02U / q11EdgeS001G034082Y) = q11EdgeS001G034082F02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G034082F02LogK : Int := 5
def q11EdgeS001G034082F02LogDown : Rat := ((412455251579 : Rat) / 549755813888)
def q11EdgeS001G034082F02LogUp : Rat := ((824910503159 : Rat) / 1099511627776)
def q11EdgeS001G034082F02LogY : Rat := ((-137300562309 : Rat) / 962211065467)
theorem q11EdgeS001G034082F02LogK_exact : logRed q11EdgeS001G034082F02LogArgument = q11EdgeS001G034082F02LogK := by
  have hBridge1 : q11EdgeS001G034082F02LogArgument = N3.frac (966617211974100900773933143604038893728041) (40262203449071947362832730078226025000000) := rfl
  have hInt2 : (40262203449071947362832730078226025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (10279737373837676766786880182629538209561 : Int) * 966617211974100900773933143604038893728041 + (-246796504634770083989919859626528968947984 : Int) * 40262203449071947362832730078226025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G034082F02LogArgument.num = (966617211974100900773933143604038893728041 : Int) ∧ q11EdgeS001G034082F02LogArgument.den = (40262203449071947362832730078226025000000 : Nat) := N3.canonical hInt2 (10279737373837676766786880182629538209561) (-246796504634770083989919859626528968947984) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 139 ≤ 966617211974100900773933143604038893728041 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (966617211974100900773933143604038893728041 : Nat) < 2 ^ (139 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 966617211974100900773933143604038893728041 = 139 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 134 ≤ 40262203449071947362832730078226025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (40262203449071947362832730078226025000000 : Nat) < 2 ^ (134 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 40262203449071947362832730078226025000000 = 134 := N3.log2 hInt8 hInt9
  have hBridge11 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt12 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt13 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge14 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (5 : Int) = (32 : Rat) := hBridge14
  have hBridge16 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge15.trans hBridge11
  have hInt17 : (40262203449071947362832730078226025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1288390510370302315610647362503232800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (966617211974100900773933143604038893728041 : Int) * 1 * (1288390510370302315610647362503232800000000 : Int) = (966617211974100900773933143604038893728041 : Int) * 40262203449071947362832730078226025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS001G034082F02LogArgument / pow2z (5 : Int)) = N3.frac (966617211974100900773933143604038893728041) (1288390510370302315610647362503232800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (1288390510370302315610647362503232800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1288390510370302315610647362503232799999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (966617211974100900773933143604038893728041 : Int) * 3 ≤ (4 : Int) * 1288390510370302315610647362503232800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2253710405558906560120790019200814518815877 rfl
  have hBridge42 : (q11EdgeS001G034082F02LogArgument / pow2z (5 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (1288390510370302315610647362503232800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1288390510370302315610647362503232799999999 rfl
  have hInt45 : (2 : Int) * 1288390510370302315610647362503232800000000 ≤ (966617211974100900773933143604038893728041 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 323070615181698071100504705805651081184123 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS001G034082F02LogArgument / pow2z (5 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (139 : Int) - 134 = 5 := rfl
  have he : (Nat.log2 q11EdgeS001G034082F02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G034082F02LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 966617211974100900773933143604038893728041 : Int) - (Nat.log2 40262203449071947362832730078226025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS001G034082F02LogArgument (5) he hBridge42 hBridge46
theorem q11EdgeS001G034082F02LogDown_exact : rdn (q11EdgeS001G034082F02LogArgument / pow2z q11EdgeS001G034082F02LogK) = q11EdgeS001G034082F02LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G034082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS001G034082F02LogK]
  have hBridge8 : pow2z q11EdgeS001G034082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G034082F02LogArgument = N3.frac (966617211974100900773933143604038893728041) (40262203449071947362832730078226025000000) := rfl
  have hInt10 : (40262203449071947362832730078226025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1288390510370302315610647362503232800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (966617211974100900773933143604038893728041 : Int) * 1 * (1288390510370302315610647362503232800000000 : Int) = (966617211974100900773933143604038893728041 : Int) * 40262203449071947362832730078226025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS001G034082F02LogArgument / pow2z q11EdgeS001G034082F02LogK) = N3.frac (966617211974100900773933143604038893728041) (1288390510370302315610647362503232800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1288390510370302315610647362503232800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (824910503158 : Int) * 1288390510370302315610647362503232800000000 ≤ (966617211974100900773933143604038893728041 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 384019693063455089226175801323454565666816 rfl
  have hInt18 : (966617211974100900773933143604038893728041 : Int) * 1099511627776 < ((824910503158 : Int)+1) * 1288390510370302315610647362503232800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 904370817306847226384471561179778234333183 rfl
  have hBridge19 : (rdn (q11EdgeS001G034082F02LogArgument / pow2z q11EdgeS001G034082F02LogK)) = N3.frac (824910503158) 1099511627776 := root129_rdn_cert (824910503158 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G034082F02LogDown = N3.frac (412455251579) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (824910503158 : Int) * 549755813888 = (412455251579 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G034082F02LogArgument / pow2z q11EdgeS001G034082F02LogK)) = q11EdgeS001G034082F02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G034082F02LogUp_exact : rup (q11EdgeS001G034082F02LogArgument / pow2z q11EdgeS001G034082F02LogK) = q11EdgeS001G034082F02LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G034082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS001G034082F02LogK]
  have hBridge8 : pow2z q11EdgeS001G034082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G034082F02LogArgument = N3.frac (966617211974100900773933143604038893728041) (40262203449071947362832730078226025000000) := rfl
  have hInt10 : (40262203449071947362832730078226025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1288390510370302315610647362503232800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (966617211974100900773933143604038893728041 : Int) * 1 * (1288390510370302315610647362503232800000000 : Int) = (966617211974100900773933143604038893728041 : Int) * 40262203449071947362832730078226025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS001G034082F02LogArgument / pow2z q11EdgeS001G034082F02LogK) = N3.frac (966617211974100900773933143604038893728041) (1288390510370302315610647362503232800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1288390510370302315610647362503232800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((824910503159 : Int)-1) * 1288390510370302315610647362503232800000000 < (966617211974100900773933143604038893728041 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 384019693063455089226175801323454565666815 rfl
  have hInt18 : (966617211974100900773933143604038893728041 : Int) * 1099511627776 ≤ (824910503159 : Int) * 1288390510370302315610647362503232800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 904370817306847226384471561179778234333184 rfl
  have hBridge19 : (rup (q11EdgeS001G034082F02LogArgument / pow2z q11EdgeS001G034082F02LogK)) = N3.frac (824910503159) 1099511627776 := root129_rup_cert (824910503159 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G034082F02LogUp = N3.frac (824910503159) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (824910503159 : Int) * 1099511627776 = (824910503159 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G034082F02LogArgument / pow2z q11EdgeS001G034082F02LogK)) = q11EdgeS001G034082F02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G034082F02LogY_exact : logCoordinate q11EdgeS001G034082F02LogDown = q11EdgeS001G034082F02LogY := by
  have hBridge1 : q11EdgeS001G034082F02LogDown = N3.frac (412455251579) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((412455251579 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-137300562309 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS001G034082F02LogDown - (1 : Rat)) = N3.frac (-137300562309) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((412455251579 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (962211065467 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS001G034082F02LogDown + (1 : Rat)) = N3.frac (962211065467) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (962211065467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (962211065467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-137300562309 : Int) * 549755813888 * (962211065467 : Int) = (-137300562309 : Int) * 549755813888 * (962211065467 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G034082F02LogDown - (1 : Rat)) / (q11EdgeS001G034082F02LogDown + (1 : Rat))) = N3.frac (-137300562309) (962211065467) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G034082F02LogDown = ((q11EdgeS001G034082F02LogDown - (1 : Rat)) / (q11EdgeS001G034082F02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G034082F02LogDown = N3.frac (-137300562309) (962211065467) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G034082F02LogY = N3.frac (-137300562309) (962211065467) := rfl
  have hInt23 : (962211065467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (962211065467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-137300562309 : Int) * 962211065467 = (-137300562309 : Int) * 962211065467 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G034082F02LogDown = q11EdgeS001G034082F02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G034082F02LogH0 : Rat := ((263716999278424930114794507151865329157127214931214139416665599966014315219836281812511135455090430114556322036942408954028 : Rat) / 261917308673584943335328393593164349465948829983005536989605122276051263344770228916755238761250008224522479726152860287865)
def q11EdgeS001G034082F02LogH1 : Rat := ((286400962015975401034077685889420259548061691180179329131992333186039769399751363172570590616202369 : Rat) / 848681548703383362704975372646490290504857648806638061514183455249728690170412704281217467899128355)
def q11EdgeS001G034082F02LogH2 : Rat := ((62013151739399621123445450905406732722169649983265837083413343218597480288 : Rat) / 305550368276814264673742904475083043380760215316102924848106174447641053065)
def q11EdgeS001G034082F02LogH3 : Rat := ((9580996175975872918888604541107917344697996984135 : Rat) / 66004282310650379461102351816041532828786341777917)
def q11EdgeS001G034082F02LogH4 : Rat := ((10354014479271841281912308 : Rat) / 91659163316206796632880811)
def q11EdgeS001G034082F02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G034082F02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G034082F02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G034082F02LogP1 : Rat := ((18851444410367591411481 : Rat) / 925850134507139359928089)
def q11EdgeS001G034082F02LogP2 : Rat := ((355376956357179506218390137988214593858613361 : Rat) / 857198471566888044949381192416123802971251191921)
def q11EdgeS001G034082F02LogP3 : Rat := ((6699368937492999082862388356655961298738995334874372849519435397641 : Rat) / 793637320199517570581150401233981930859117442379488116488587466097768969)
def q11EdgeS001G034082F02LogP4 : Rat := ((126292781109692667458526316579756331731999518509549951306891276592785069907171049687716321 : Rat) / 734789219656608972038939716577047870566976319313106546765526801082016181965725285091963175670241)
def q11EdgeS001G034082F02LogP5 : Rat := ((2380801342520093574446997738646533464731044423621959533603405602581796937397946743857372348979623636703910481401 : Rat) / 680304697853467385286567256086141167444022935020793602570402915002730554142260334848714905873376644739019427860137299449)
def q11EdgeS001G034082F02LogP6 : Rat := ((44881544160646075452638595300126004702353873931998046954712637907057637758787229163943198044426294678355004432471431230740463788364881 : Rat) / 629860196013471580057677354875128557126104470462879179325850004308636894420684913541957463620302044811870067368544743725983349643843879299322961)
theorem q11EdgeS001G034082F02LogH6_exact : hsum (q11EdgeS001G034082F02LogY ^ 2) 6 0 = q11EdgeS001G034082F02LogH6 := by
  have hBridge1 : q11EdgeS001G034082F02LogY = N3.frac (-137300562309) (962211065467) := rfl
  have hInt2 : (962211065467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (962211065467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (925850134507139359928089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-137300562309 : Int) * (-137300562309 : Int) * (925850134507139359928089 : Int) = (18851444410367591411481 : Int) * 962211065467 * 962211065467 := rfl
  have hBridge6 : (q11EdgeS001G034082F02LogY * q11EdgeS001G034082F02LogY) = N3.frac (18851444410367591411481) (925850134507139359928089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G034082F02LogY ^ 2) = (q11EdgeS001G034082F02LogY * q11EdgeS001G034082F02LogY) := pow_two q11EdgeS001G034082F02LogY
  have hBridge8 : (q11EdgeS001G034082F02LogY ^ 2) = N3.frac (18851444410367591411481) (925850134507139359928089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G034082F02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G034082F02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G034082F02LogH5_exact : hsum (q11EdgeS001G034082F02LogY ^ 2) 5 1 = q11EdgeS001G034082F02LogH5 := by
  have hBridge1 : q11EdgeS001G034082F02LogY = N3.frac (-137300562309) (962211065467) := rfl
  have hInt2 : (962211065467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (962211065467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (925850134507139359928089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-137300562309 : Int) * (-137300562309 : Int) * (925850134507139359928089 : Int) = (18851444410367591411481 : Int) * 962211065467 * 962211065467 := rfl
  have hBridge6 : (q11EdgeS001G034082F02LogY * q11EdgeS001G034082F02LogY) = N3.frac (18851444410367591411481) (925850134507139359928089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G034082F02LogY ^ 2) = (q11EdgeS001G034082F02LogY * q11EdgeS001G034082F02LogY) := pow_two q11EdgeS001G034082F02LogY
  have hBridge8 : (q11EdgeS001G034082F02LogY ^ 2) = N3.frac (18851444410367591411481) (925850134507139359928089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G034082F02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G034082F02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (925850134507139359928089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (18851444410367591411481 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 925850134507139359928089 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G034082F02LogY ^ 2) * q11EdgeS001G034082F02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G034082F02LogY ^ 2) * q11EdgeS001G034082F02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G034082F02LogY ^ 2) * q11EdgeS001G034082F02LogH6)) = q11EdgeS001G034082F02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G034082F02LogY ^ 2) 5 0 q11EdgeS001G034082F02LogH6 q11EdgeS001G034082F02LogH5 q11EdgeS001G034082F02LogH6_exact hBridge32
theorem q11EdgeS001G034082F02LogH4_exact : hsum (q11EdgeS001G034082F02LogY ^ 2) 4 2 = q11EdgeS001G034082F02LogH4 := by
  have hBridge1 : q11EdgeS001G034082F02LogY = N3.frac (-137300562309) (962211065467) := rfl
  have hInt2 : (962211065467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (962211065467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (925850134507139359928089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-137300562309 : Int) * (-137300562309 : Int) * (925850134507139359928089 : Int) = (18851444410367591411481 : Int) * 962211065467 * 962211065467 := rfl
  have hBridge6 : (q11EdgeS001G034082F02LogY * q11EdgeS001G034082F02LogY) = N3.frac (18851444410367591411481) (925850134507139359928089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G034082F02LogY ^ 2) = (q11EdgeS001G034082F02LogY * q11EdgeS001G034082F02LogY) := pow_two q11EdgeS001G034082F02LogY
  have hBridge8 : (q11EdgeS001G034082F02LogY ^ 2) = N3.frac (18851444410367591411481) (925850134507139359928089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G034082F02LogH4 = N3.frac (10354014479271841281912308) (91659163316206796632880811) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G034082F02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (925850134507139359928089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10184351479578532959208979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (18851444410367591411481 : Int) * (1 : Int) * (10184351479578532959208979 : Int) = (18851444410367591411481 : Int) * 925850134507139359928089 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G034082F02LogY ^ 2) * q11EdgeS001G034082F02LogH5) = N3.frac (18851444410367591411481) (10184351479578532959208979) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10184351479578532959208979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (91659163316206796632880811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10184351479578532959208979 + (18851444410367591411481 : Int) * 9) * (91659163316206796632880811 : Int) = (10354014479271841281912308 : Int) * 9 * 10184351479578532959208979 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G034082F02LogY ^ 2) * q11EdgeS001G034082F02LogH5)) = N3.frac (10354014479271841281912308) (91659163316206796632880811) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (91659163316206796632880811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (91659163316206796632880811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (10354014479271841281912308 : Int) * 91659163316206796632880811 = (10354014479271841281912308 : Int) * 91659163316206796632880811 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G034082F02LogY ^ 2) * q11EdgeS001G034082F02LogH5)) = q11EdgeS001G034082F02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G034082F02LogY ^ 2) 4 1 q11EdgeS001G034082F02LogH5 q11EdgeS001G034082F02LogH4 q11EdgeS001G034082F02LogH5_exact hBridge32
theorem q11EdgeS001G034082F02LogH3_exact : hsum (q11EdgeS001G034082F02LogY ^ 2) 3 3 = q11EdgeS001G034082F02LogH3 := by
  have hBridge1 : q11EdgeS001G034082F02LogY = N3.frac (-137300562309) (962211065467) := rfl
  have hInt2 : (962211065467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (962211065467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (925850134507139359928089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-137300562309 : Int) * (-137300562309 : Int) * (925850134507139359928089 : Int) = (18851444410367591411481 : Int) * 962211065467 * 962211065467 := rfl
  have hBridge6 : (q11EdgeS001G034082F02LogY * q11EdgeS001G034082F02LogY) = N3.frac (18851444410367591411481) (925850134507139359928089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G034082F02LogY ^ 2) = (q11EdgeS001G034082F02LogY * q11EdgeS001G034082F02LogY) := pow_two q11EdgeS001G034082F02LogY
  have hBridge8 : (q11EdgeS001G034082F02LogY ^ 2) = N3.frac (18851444410367591411481) (925850134507139359928089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G034082F02LogH3 = N3.frac (9580996175975872918888604541107917344697996984135) (66004282310650379461102351816041532828786341777917) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G034082F02LogH4 = N3.frac (10354014479271841281912308) (91659163316206796632880811) := rfl
  have hInt19 : (925850134507139359928089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (91659163316206796632880811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9429183187235768494443193116577361832683763111131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (18851444410367591411481 : Int) * (10354014479271841281912308 : Int) * (9429183187235768494443193116577361832683763111131 : Int) = (21687569820014917777915917790079358859176267572 : Int) * 925850134507139359928089 * 91659163316206796632880811 := rfl
  have hBridge23 : ((q11EdgeS001G034082F02LogY ^ 2) * q11EdgeS001G034082F02LogH4) = N3.frac (21687569820014917777915917790079358859176267572) (9429183187235768494443193116577361832683763111131) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9429183187235768494443193116577361832683763111131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (66004282310650379461102351816041532828786341777917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 9429183187235768494443193116577361832683763111131 + (21687569820014917777915917790079358859176267572 : Int) * 7) * (66004282310650379461102351816041532828786341777917 : Int) = (9580996175975872918888604541107917344697996984135 : Int) * 7 * 9429183187235768494443193116577361832683763111131 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G034082F02LogY ^ 2) * q11EdgeS001G034082F02LogH4)) = N3.frac (9580996175975872918888604541107917344697996984135) (66004282310650379461102351816041532828786341777917) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (66004282310650379461102351816041532828786341777917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (66004282310650379461102351816041532828786341777917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (9580996175975872918888604541107917344697996984135 : Int) * 66004282310650379461102351816041532828786341777917 = (9580996175975872918888604541107917344697996984135 : Int) * 66004282310650379461102351816041532828786341777917 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G034082F02LogY ^ 2) * q11EdgeS001G034082F02LogH4)) = q11EdgeS001G034082F02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G034082F02LogY ^ 2) 3 2 q11EdgeS001G034082F02LogH4 q11EdgeS001G034082F02LogH3 q11EdgeS001G034082F02LogH4_exact hBridge32
theorem q11EdgeS001G034082F02LogH2_exact : hsum (q11EdgeS001G034082F02LogY ^ 2) 2 4 = q11EdgeS001G034082F02LogH2 := by
  have hBridge1 : q11EdgeS001G034082F02LogY = N3.frac (-137300562309) (962211065467) := rfl
  have hInt2 : (962211065467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (962211065467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (925850134507139359928089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-137300562309 : Int) * (-137300562309 : Int) * (925850134507139359928089 : Int) = (18851444410367591411481 : Int) * 962211065467 * 962211065467 := rfl
  have hBridge6 : (q11EdgeS001G034082F02LogY * q11EdgeS001G034082F02LogY) = N3.frac (18851444410367591411481) (925850134507139359928089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G034082F02LogY ^ 2) = (q11EdgeS001G034082F02LogY * q11EdgeS001G034082F02LogY) := pow_two q11EdgeS001G034082F02LogY
  have hBridge8 : (q11EdgeS001G034082F02LogY ^ 2) = N3.frac (18851444410367591411481) (925850134507139359928089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G034082F02LogH2 = N3.frac (62013151739399621123445450905406732722169649983265837083413343218597480288) (305550368276814264673742904475083043380760215316102924848106174447641053065) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G034082F02LogH3 = N3.frac (9580996175975872918888604541107917344697996984135) (66004282310650379461102351816041532828786341777917) := rfl
  have hInt19 : (925850134507139359928089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (66004282310650379461102351816041532828786341777917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (61110073655362852934748580895016608676152043063220584969621234889528210613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (18851444410367591411481 : Int) * (9580996175975872918888604541107917344697996984135 : Int) * (61110073655362852934748580895016608676152043063220584969621234889528210613 : Int) = (180615616807353637739374002078024809203521384009050422758421665813853935 : Int) * 925850134507139359928089 * 66004282310650379461102351816041532828786341777917 := rfl
  have hBridge23 : ((q11EdgeS001G034082F02LogY ^ 2) * q11EdgeS001G034082F02LogH3) = N3.frac (180615616807353637739374002078024809203521384009050422758421665813853935) (61110073655362852934748580895016608676152043063220584969621234889528210613) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (61110073655362852934748580895016608676152043063220584969621234889528210613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (305550368276814264673742904475083043380760215316102924848106174447641053065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 61110073655362852934748580895016608676152043063220584969621234889528210613 + (180615616807353637739374002078024809203521384009050422758421665813853935 : Int) * 5) * (305550368276814264673742904475083043380760215316102924848106174447641053065 : Int) = (62013151739399621123445450905406732722169649983265837083413343218597480288 : Int) * 5 * 61110073655362852934748580895016608676152043063220584969621234889528210613 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G034082F02LogY ^ 2) * q11EdgeS001G034082F02LogH3)) = N3.frac (62013151739399621123445450905406732722169649983265837083413343218597480288) (305550368276814264673742904475083043380760215316102924848106174447641053065) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (305550368276814264673742904475083043380760215316102924848106174447641053065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (305550368276814264673742904475083043380760215316102924848106174447641053065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (62013151739399621123445450905406732722169649983265837083413343218597480288 : Int) * 305550368276814264673742904475083043380760215316102924848106174447641053065 = (62013151739399621123445450905406732722169649983265837083413343218597480288 : Int) * 305550368276814264673742904475083043380760215316102924848106174447641053065 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G034082F02LogY ^ 2) * q11EdgeS001G034082F02LogH3)) = q11EdgeS001G034082F02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G034082F02LogY ^ 2) 2 3 q11EdgeS001G034082F02LogH3 q11EdgeS001G034082F02LogH2 q11EdgeS001G034082F02LogH3_exact hBridge32
theorem q11EdgeS001G034082F02LogH1_exact : hsum (q11EdgeS001G034082F02LogY ^ 2) 1 5 = q11EdgeS001G034082F02LogH1 := by
  have hBridge1 : q11EdgeS001G034082F02LogY = N3.frac (-137300562309) (962211065467) := rfl
  have hInt2 : (962211065467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (962211065467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (925850134507139359928089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-137300562309 : Int) * (-137300562309 : Int) * (925850134507139359928089 : Int) = (18851444410367591411481 : Int) * 962211065467 * 962211065467 := rfl
  have hBridge6 : (q11EdgeS001G034082F02LogY * q11EdgeS001G034082F02LogY) = N3.frac (18851444410367591411481) (925850134507139359928089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G034082F02LogY ^ 2) = (q11EdgeS001G034082F02LogY * q11EdgeS001G034082F02LogY) := pow_two q11EdgeS001G034082F02LogY
  have hBridge8 : (q11EdgeS001G034082F02LogY ^ 2) = N3.frac (18851444410367591411481) (925850134507139359928089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G034082F02LogH1 = N3.frac (286400962015975401034077685889420259548061691180179329131992333186039769399751363172570590616202369) (848681548703383362704975372646490290504857648806638061514183455249728690170412704281217467899128355) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G034082F02LogH2 = N3.frac (62013151739399621123445450905406732722169649983265837083413343218597480288) (305550368276814264673742904475083043380760215316102924848106174447641053065) := rfl
  have hInt19 : (925850134507139359928089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (305550368276814264673742904475083043380760215316102924848106174447641053065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (282893849567794454234991790882163430168285882935546020504727818416576230056804234760405822633042785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (18851444410367591411481 : Int) * (62013151739399621123445450905406732722169649983265837083413343218597480288 : Int) * (282893849567794454234991790882163430168285882935546020504727818416576230056804234760405822633042785 : Int) = (1169037482726982266361965002418943126591936081544436209088171589821179780982376137388255994386528 : Int) * 925850134507139359928089 * 305550368276814264673742904475083043380760215316102924848106174447641053065 := rfl
  have hBridge23 : ((q11EdgeS001G034082F02LogY ^ 2) * q11EdgeS001G034082F02LogH2) = N3.frac (1169037482726982266361965002418943126591936081544436209088171589821179780982376137388255994386528) (282893849567794454234991790882163430168285882935546020504727818416576230056804234760405822633042785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (282893849567794454234991790882163430168285882935546020504727818416576230056804234760405822633042785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (848681548703383362704975372646490290504857648806638061514183455249728690170412704281217467899128355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 282893849567794454234991790882163430168285882935546020504727818416576230056804234760405822633042785 + (1169037482726982266361965002418943126591936081544436209088171589821179780982376137388255994386528 : Int) * 3) * (848681548703383362704975372646490290504857648806638061514183455249728690170412704281217467899128355 : Int) = (286400962015975401034077685889420259548061691180179329131992333186039769399751363172570590616202369 : Int) * 3 * 282893849567794454234991790882163430168285882935546020504727818416576230056804234760405822633042785 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G034082F02LogY ^ 2) * q11EdgeS001G034082F02LogH2)) = N3.frac (286400962015975401034077685889420259548061691180179329131992333186039769399751363172570590616202369) (848681548703383362704975372646490290504857648806638061514183455249728690170412704281217467899128355) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (848681548703383362704975372646490290504857648806638061514183455249728690170412704281217467899128355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (848681548703383362704975372646490290504857648806638061514183455249728690170412704281217467899128355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (286400962015975401034077685889420259548061691180179329131992333186039769399751363172570590616202369 : Int) * 848681548703383362704975372646490290504857648806638061514183455249728690170412704281217467899128355 = (286400962015975401034077685889420259548061691180179329131992333186039769399751363172570590616202369 : Int) * 848681548703383362704975372646490290504857648806638061514183455249728690170412704281217467899128355 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G034082F02LogY ^ 2) * q11EdgeS001G034082F02LogH2)) = q11EdgeS001G034082F02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G034082F02LogY ^ 2) 1 4 q11EdgeS001G034082F02LogH2 q11EdgeS001G034082F02LogH1 q11EdgeS001G034082F02LogH2_exact hBridge32
theorem q11EdgeS001G034082F02LogH0_exact : hsum (q11EdgeS001G034082F02LogY ^ 2) 0 6 = q11EdgeS001G034082F02LogH0 := by
  have hBridge1 : q11EdgeS001G034082F02LogY = N3.frac (-137300562309) (962211065467) := rfl
  have hInt2 : (962211065467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (962211065467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (925850134507139359928089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-137300562309 : Int) * (-137300562309 : Int) * (925850134507139359928089 : Int) = (18851444410367591411481 : Int) * 962211065467 * 962211065467 := rfl
  have hBridge6 : (q11EdgeS001G034082F02LogY * q11EdgeS001G034082F02LogY) = N3.frac (18851444410367591411481) (925850134507139359928089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G034082F02LogY ^ 2) = (q11EdgeS001G034082F02LogY * q11EdgeS001G034082F02LogY) := pow_two q11EdgeS001G034082F02LogY
  have hBridge8 : (q11EdgeS001G034082F02LogY ^ 2) = N3.frac (18851444410367591411481) (925850134507139359928089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G034082F02LogH0 = N3.frac (263716999278424930114794507151865329157127214931214139416665599966014315219836281812511135455090430114556322036942408954028) (261917308673584943335328393593164349465948829983005536989605122276051263344770228916755238761250008224522479726152860287865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G034082F02LogH1 = N3.frac (286400962015975401034077685889420259548061691180179329131992333186039769399751363172570590616202369) (848681548703383362704975372646490290504857648806638061514183455249728690170412704281217467899128355) := rfl
  have hInt19 : (925850134507139359928089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (848681548703383362704975372646490290504857648806638061514183455249728690170412704281217467899128355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (261917308673584943335328393593164349465948829983005536989605122276051263344770228916755238761250008224522479726152860287865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (18851444410367591411481 : Int) * (286400962015975401034077685889420259548061691180179329131992333186039769399751363172570590616202369 : Int) * (261917308673584943335328393593164349465948829983005536989605122276051263344770228916755238761250008224522479726152860287865 : Int) = (1799690604839986779466113558700979691178384948208602427060477689963051875066052895755896693840421890033842310789548666163 : Int) * 925850134507139359928089 * 848681548703383362704975372646490290504857648806638061514183455249728690170412704281217467899128355 := rfl
  have hBridge23 : ((q11EdgeS001G034082F02LogY ^ 2) * q11EdgeS001G034082F02LogH1) = N3.frac (1799690604839986779466113558700979691178384948208602427060477689963051875066052895755896693840421890033842310789548666163) (261917308673584943335328393593164349465948829983005536989605122276051263344770228916755238761250008224522479726152860287865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (261917308673584943335328393593164349465948829983005536989605122276051263344770228916755238761250008224522479726152860287865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (261917308673584943335328393593164349465948829983005536989605122276051263344770228916755238761250008224522479726152860287865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 261917308673584943335328393593164349465948829983005536989605122276051263344770228916755238761250008224522479726152860287865 + (1799690604839986779466113558700979691178384948208602427060477689963051875066052895755896693840421890033842310789548666163 : Int) * 1) * (261917308673584943335328393593164349465948829983005536989605122276051263344770228916755238761250008224522479726152860287865 : Int) = (263716999278424930114794507151865329157127214931214139416665599966014315219836281812511135455090430114556322036942408954028 : Int) * 1 * 261917308673584943335328393593164349465948829983005536989605122276051263344770228916755238761250008224522479726152860287865 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G034082F02LogY ^ 2) * q11EdgeS001G034082F02LogH1)) = N3.frac (263716999278424930114794507151865329157127214931214139416665599966014315219836281812511135455090430114556322036942408954028) (261917308673584943335328393593164349465948829983005536989605122276051263344770228916755238761250008224522479726152860287865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (261917308673584943335328393593164349465948829983005536989605122276051263344770228916755238761250008224522479726152860287865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (261917308673584943335328393593164349465948829983005536989605122276051263344770228916755238761250008224522479726152860287865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (263716999278424930114794507151865329157127214931214139416665599966014315219836281812511135455090430114556322036942408954028 : Int) * 261917308673584943335328393593164349465948829983005536989605122276051263344770228916755238761250008224522479726152860287865 = (263716999278424930114794507151865329157127214931214139416665599966014315219836281812511135455090430114556322036942408954028 : Int) * 261917308673584943335328393593164349465948829983005536989605122276051263344770228916755238761250008224522479726152860287865 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G034082F02LogY ^ 2) * q11EdgeS001G034082F02LogH1)) = q11EdgeS001G034082F02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G034082F02LogY ^ 2) 0 5 q11EdgeS001G034082F02LogH1 q11EdgeS001G034082F02LogH0 q11EdgeS001G034082F02LogH1_exact hBridge32
theorem q11EdgeS001G034082F02LogP0_exact : (q11EdgeS001G034082F02LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G034082F02LogP0 := by
  have hBridge1 : q11EdgeS001G034082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G034082F02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G034082F02LogP1_exact : (q11EdgeS001G034082F02LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G034082F02LogP1 := by
  have hBridge1 : q11EdgeS001G034082F02LogP1 = N3.frac (18851444410367591411481) (925850134507139359928089) := rfl
  have hBridge2 : q11EdgeS001G034082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G034082F02LogY = N3.frac (-137300562309) (962211065467) := rfl
  have hInt4 : (962211065467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (962211065467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (925850134507139359928089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-137300562309 : Int) * (-137300562309 : Int) * (925850134507139359928089 : Int) = (18851444410367591411481 : Int) * 962211065467 * 962211065467 := rfl
  have hBridge8 : (q11EdgeS001G034082F02LogY * q11EdgeS001G034082F02LogY) = N3.frac (18851444410367591411481) (925850134507139359928089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G034082F02LogY ^ 2) = (q11EdgeS001G034082F02LogY * q11EdgeS001G034082F02LogY) := pow_two q11EdgeS001G034082F02LogY
  have hBridge10 : (q11EdgeS001G034082F02LogY ^ 2) = N3.frac (18851444410367591411481) (925850134507139359928089) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (925850134507139359928089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (925850134507139359928089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (18851444410367591411481 : Int) * (925850134507139359928089 : Int) = (18851444410367591411481 : Int) * 1 * 925850134507139359928089 := rfl
  have hBridge15 : (q11EdgeS001G034082F02LogP0 * (q11EdgeS001G034082F02LogY ^ 2)) = N3.frac (18851444410367591411481) (925850134507139359928089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (925850134507139359928089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (925850134507139359928089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (18851444410367591411481 : Int) * 925850134507139359928089 = (18851444410367591411481 : Int) * 925850134507139359928089 := rfl
  have hBridge19 : (q11EdgeS001G034082F02LogP0 * (q11EdgeS001G034082F02LogY ^ 2)) = q11EdgeS001G034082F02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G034082F02LogY ^ 2) 0 q11EdgeS001G034082F02LogP0 q11EdgeS001G034082F02LogP1 q11EdgeS001G034082F02LogP0_exact hBridge19
theorem q11EdgeS001G034082F02LogP2_exact : (q11EdgeS001G034082F02LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G034082F02LogP2 := by
  have hBridge1 : q11EdgeS001G034082F02LogP2 = N3.frac (355376956357179506218390137988214593858613361) (857198471566888044949381192416123802971251191921) := rfl
  have hBridge2 : q11EdgeS001G034082F02LogP1 = N3.frac (18851444410367591411481) (925850134507139359928089) := rfl
  have hBridge3 : q11EdgeS001G034082F02LogY = N3.frac (-137300562309) (962211065467) := rfl
  have hInt4 : (962211065467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (962211065467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (925850134507139359928089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-137300562309 : Int) * (-137300562309 : Int) * (925850134507139359928089 : Int) = (18851444410367591411481 : Int) * 962211065467 * 962211065467 := rfl
  have hBridge8 : (q11EdgeS001G034082F02LogY * q11EdgeS001G034082F02LogY) = N3.frac (18851444410367591411481) (925850134507139359928089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G034082F02LogY ^ 2) = (q11EdgeS001G034082F02LogY * q11EdgeS001G034082F02LogY) := pow_two q11EdgeS001G034082F02LogY
  have hBridge10 : (q11EdgeS001G034082F02LogY ^ 2) = N3.frac (18851444410367591411481) (925850134507139359928089) := hBridge9.trans hBridge8
  have hInt11 : (925850134507139359928089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (925850134507139359928089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (857198471566888044949381192416123802971251191921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (18851444410367591411481 : Int) * (18851444410367591411481 : Int) * (857198471566888044949381192416123802971251191921 : Int) = (355376956357179506218390137988214593858613361 : Int) * 925850134507139359928089 * 925850134507139359928089 := rfl
  have hBridge15 : (q11EdgeS001G034082F02LogP1 * (q11EdgeS001G034082F02LogY ^ 2)) = N3.frac (355376956357179506218390137988214593858613361) (857198471566888044949381192416123802971251191921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (857198471566888044949381192416123802971251191921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (857198471566888044949381192416123802971251191921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (355376956357179506218390137988214593858613361 : Int) * 857198471566888044949381192416123802971251191921 = (355376956357179506218390137988214593858613361 : Int) * 857198471566888044949381192416123802971251191921 := rfl
  have hBridge19 : (q11EdgeS001G034082F02LogP1 * (q11EdgeS001G034082F02LogY ^ 2)) = q11EdgeS001G034082F02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G034082F02LogY ^ 2) 1 q11EdgeS001G034082F02LogP1 q11EdgeS001G034082F02LogP2 q11EdgeS001G034082F02LogP1_exact hBridge19
theorem q11EdgeS001G034082F02LogP3_exact : (q11EdgeS001G034082F02LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G034082F02LogP3 := by
  have hBridge1 : q11EdgeS001G034082F02LogP3 = N3.frac (6699368937492999082862388356655961298738995334874372849519435397641) (793637320199517570581150401233981930859117442379488116488587466097768969) := rfl
  have hBridge2 : q11EdgeS001G034082F02LogP2 = N3.frac (355376956357179506218390137988214593858613361) (857198471566888044949381192416123802971251191921) := rfl
  have hBridge3 : q11EdgeS001G034082F02LogY = N3.frac (-137300562309) (962211065467) := rfl
  have hInt4 : (962211065467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (962211065467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (925850134507139359928089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-137300562309 : Int) * (-137300562309 : Int) * (925850134507139359928089 : Int) = (18851444410367591411481 : Int) * 962211065467 * 962211065467 := rfl
  have hBridge8 : (q11EdgeS001G034082F02LogY * q11EdgeS001G034082F02LogY) = N3.frac (18851444410367591411481) (925850134507139359928089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G034082F02LogY ^ 2) = (q11EdgeS001G034082F02LogY * q11EdgeS001G034082F02LogY) := pow_two q11EdgeS001G034082F02LogY
  have hBridge10 : (q11EdgeS001G034082F02LogY ^ 2) = N3.frac (18851444410367591411481) (925850134507139359928089) := hBridge9.trans hBridge8
  have hInt11 : (857198471566888044949381192416123802971251191921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (925850134507139359928089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (793637320199517570581150401233981930859117442379488116488587466097768969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (355376956357179506218390137988214593858613361 : Int) * (18851444410367591411481 : Int) * (793637320199517570581150401233981930859117442379488116488587466097768969 : Int) = (6699368937492999082862388356655961298738995334874372849519435397641 : Int) * 857198471566888044949381192416123802971251191921 * 925850134507139359928089 := rfl
  have hBridge15 : (q11EdgeS001G034082F02LogP2 * (q11EdgeS001G034082F02LogY ^ 2)) = N3.frac (6699368937492999082862388356655961298738995334874372849519435397641) (793637320199517570581150401233981930859117442379488116488587466097768969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (793637320199517570581150401233981930859117442379488116488587466097768969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (793637320199517570581150401233981930859117442379488116488587466097768969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6699368937492999082862388356655961298738995334874372849519435397641 : Int) * 793637320199517570581150401233981930859117442379488116488587466097768969 = (6699368937492999082862388356655961298738995334874372849519435397641 : Int) * 793637320199517570581150401233981930859117442379488116488587466097768969 := rfl
  have hBridge19 : (q11EdgeS001G034082F02LogP2 * (q11EdgeS001G034082F02LogY ^ 2)) = q11EdgeS001G034082F02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G034082F02LogY ^ 2) 2 q11EdgeS001G034082F02LogP2 q11EdgeS001G034082F02LogP3 q11EdgeS001G034082F02LogP2_exact hBridge19
theorem q11EdgeS001G034082F02LogP4_exact : (q11EdgeS001G034082F02LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G034082F02LogP4 := by
  have hBridge1 : q11EdgeS001G034082F02LogP4 = N3.frac (126292781109692667458526316579756331731999518509549951306891276592785069907171049687716321) (734789219656608972038939716577047870566976319313106546765526801082016181965725285091963175670241) := rfl
  have hBridge2 : q11EdgeS001G034082F02LogP3 = N3.frac (6699368937492999082862388356655961298738995334874372849519435397641) (793637320199517570581150401233981930859117442379488116488587466097768969) := rfl
  have hBridge3 : q11EdgeS001G034082F02LogY = N3.frac (-137300562309) (962211065467) := rfl
  have hInt4 : (962211065467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (962211065467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (925850134507139359928089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-137300562309 : Int) * (-137300562309 : Int) * (925850134507139359928089 : Int) = (18851444410367591411481 : Int) * 962211065467 * 962211065467 := rfl
  have hBridge8 : (q11EdgeS001G034082F02LogY * q11EdgeS001G034082F02LogY) = N3.frac (18851444410367591411481) (925850134507139359928089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G034082F02LogY ^ 2) = (q11EdgeS001G034082F02LogY * q11EdgeS001G034082F02LogY) := pow_two q11EdgeS001G034082F02LogY
  have hBridge10 : (q11EdgeS001G034082F02LogY ^ 2) = N3.frac (18851444410367591411481) (925850134507139359928089) := hBridge9.trans hBridge8
  have hInt11 : (793637320199517570581150401233981930859117442379488116488587466097768969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (925850134507139359928089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (734789219656608972038939716577047870566976319313106546765526801082016181965725285091963175670241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6699368937492999082862388356655961298738995334874372849519435397641 : Int) * (18851444410367591411481 : Int) * (734789219656608972038939716577047870566976319313106546765526801082016181965725285091963175670241 : Int) = (126292781109692667458526316579756331731999518509549951306891276592785069907171049687716321 : Int) * 793637320199517570581150401233981930859117442379488116488587466097768969 * 925850134507139359928089 := rfl
  have hBridge15 : (q11EdgeS001G034082F02LogP3 * (q11EdgeS001G034082F02LogY ^ 2)) = N3.frac (126292781109692667458526316579756331731999518509549951306891276592785069907171049687716321) (734789219656608972038939716577047870566976319313106546765526801082016181965725285091963175670241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (734789219656608972038939716577047870566976319313106546765526801082016181965725285091963175670241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (734789219656608972038939716577047870566976319313106546765526801082016181965725285091963175670241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (126292781109692667458526316579756331731999518509549951306891276592785069907171049687716321 : Int) * 734789219656608972038939716577047870566976319313106546765526801082016181965725285091963175670241 = (126292781109692667458526316579756331731999518509549951306891276592785069907171049687716321 : Int) * 734789219656608972038939716577047870566976319313106546765526801082016181965725285091963175670241 := rfl
  have hBridge19 : (q11EdgeS001G034082F02LogP3 * (q11EdgeS001G034082F02LogY ^ 2)) = q11EdgeS001G034082F02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G034082F02LogY ^ 2) 3 q11EdgeS001G034082F02LogP3 q11EdgeS001G034082F02LogP4 q11EdgeS001G034082F02LogP3_exact hBridge19
theorem q11EdgeS001G034082F02LogP5_exact : (q11EdgeS001G034082F02LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G034082F02LogP5 := by
  have hBridge1 : q11EdgeS001G034082F02LogP5 = N3.frac (2380801342520093574446997738646533464731044423621959533603405602581796937397946743857372348979623636703910481401) (680304697853467385286567256086141167444022935020793602570402915002730554142260334848714905873376644739019427860137299449) := rfl
  have hBridge2 : q11EdgeS001G034082F02LogP4 = N3.frac (126292781109692667458526316579756331731999518509549951306891276592785069907171049687716321) (734789219656608972038939716577047870566976319313106546765526801082016181965725285091963175670241) := rfl
  have hBridge3 : q11EdgeS001G034082F02LogY = N3.frac (-137300562309) (962211065467) := rfl
  have hInt4 : (962211065467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (962211065467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (925850134507139359928089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-137300562309 : Int) * (-137300562309 : Int) * (925850134507139359928089 : Int) = (18851444410367591411481 : Int) * 962211065467 * 962211065467 := rfl
  have hBridge8 : (q11EdgeS001G034082F02LogY * q11EdgeS001G034082F02LogY) = N3.frac (18851444410367591411481) (925850134507139359928089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G034082F02LogY ^ 2) = (q11EdgeS001G034082F02LogY * q11EdgeS001G034082F02LogY) := pow_two q11EdgeS001G034082F02LogY
  have hBridge10 : (q11EdgeS001G034082F02LogY ^ 2) = N3.frac (18851444410367591411481) (925850134507139359928089) := hBridge9.trans hBridge8
  have hInt11 : (734789219656608972038939716577047870566976319313106546765526801082016181965725285091963175670241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (925850134507139359928089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (680304697853467385286567256086141167444022935020793602570402915002730554142260334848714905873376644739019427860137299449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (126292781109692667458526316579756331731999518509549951306891276592785069907171049687716321 : Int) * (18851444410367591411481 : Int) * (680304697853467385286567256086141167444022935020793602570402915002730554142260334848714905873376644739019427860137299449 : Int) = (2380801342520093574446997738646533464731044423621959533603405602581796937397946743857372348979623636703910481401 : Int) * 734789219656608972038939716577047870566976319313106546765526801082016181965725285091963175670241 * 925850134507139359928089 := rfl
  have hBridge15 : (q11EdgeS001G034082F02LogP4 * (q11EdgeS001G034082F02LogY ^ 2)) = N3.frac (2380801342520093574446997738646533464731044423621959533603405602581796937397946743857372348979623636703910481401) (680304697853467385286567256086141167444022935020793602570402915002730554142260334848714905873376644739019427860137299449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (680304697853467385286567256086141167444022935020793602570402915002730554142260334848714905873376644739019427860137299449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (680304697853467385286567256086141167444022935020793602570402915002730554142260334848714905873376644739019427860137299449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2380801342520093574446997738646533464731044423621959533603405602581796937397946743857372348979623636703910481401 : Int) * 680304697853467385286567256086141167444022935020793602570402915002730554142260334848714905873376644739019427860137299449 = (2380801342520093574446997738646533464731044423621959533603405602581796937397946743857372348979623636703910481401 : Int) * 680304697853467385286567256086141167444022935020793602570402915002730554142260334848714905873376644739019427860137299449 := rfl
  have hBridge19 : (q11EdgeS001G034082F02LogP4 * (q11EdgeS001G034082F02LogY ^ 2)) = q11EdgeS001G034082F02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G034082F02LogY ^ 2) 4 q11EdgeS001G034082F02LogP4 q11EdgeS001G034082F02LogP5 q11EdgeS001G034082F02LogP4_exact hBridge19
theorem q11EdgeS001G034082F02LogP6_exact : (q11EdgeS001G034082F02LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G034082F02LogP6 := by
  have hBridge1 : q11EdgeS001G034082F02LogP6 = N3.frac (44881544160646075452638595300126004702353873931998046954712637907057637758787229163943198044426294678355004432471431230740463788364881) (629860196013471580057677354875128557126104470462879179325850004308636894420684913541957463620302044811870067368544743725983349643843879299322961) := rfl
  have hBridge2 : q11EdgeS001G034082F02LogP5 = N3.frac (2380801342520093574446997738646533464731044423621959533603405602581796937397946743857372348979623636703910481401) (680304697853467385286567256086141167444022935020793602570402915002730554142260334848714905873376644739019427860137299449) := rfl
  have hBridge3 : q11EdgeS001G034082F02LogY = N3.frac (-137300562309) (962211065467) := rfl
  have hInt4 : (962211065467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (962211065467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (925850134507139359928089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-137300562309 : Int) * (-137300562309 : Int) * (925850134507139359928089 : Int) = (18851444410367591411481 : Int) * 962211065467 * 962211065467 := rfl
  have hBridge8 : (q11EdgeS001G034082F02LogY * q11EdgeS001G034082F02LogY) = N3.frac (18851444410367591411481) (925850134507139359928089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G034082F02LogY ^ 2) = (q11EdgeS001G034082F02LogY * q11EdgeS001G034082F02LogY) := pow_two q11EdgeS001G034082F02LogY
  have hBridge10 : (q11EdgeS001G034082F02LogY ^ 2) = N3.frac (18851444410367591411481) (925850134507139359928089) := hBridge9.trans hBridge8
  have hInt11 : (680304697853467385286567256086141167444022935020793602570402915002730554142260334848714905873376644739019427860137299449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (925850134507139359928089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (629860196013471580057677354875128557126104470462879179325850004308636894420684913541957463620302044811870067368544743725983349643843879299322961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2380801342520093574446997738646533464731044423621959533603405602581796937397946743857372348979623636703910481401 : Int) * (18851444410367591411481 : Int) * (629860196013471580057677354875128557126104470462879179325850004308636894420684913541957463620302044811870067368544743725983349643843879299322961 : Int) = (44881544160646075452638595300126004702353873931998046954712637907057637758787229163943198044426294678355004432471431230740463788364881 : Int) * 680304697853467385286567256086141167444022935020793602570402915002730554142260334848714905873376644739019427860137299449 * 925850134507139359928089 := rfl
  have hBridge15 : (q11EdgeS001G034082F02LogP5 * (q11EdgeS001G034082F02LogY ^ 2)) = N3.frac (44881544160646075452638595300126004702353873931998046954712637907057637758787229163943198044426294678355004432471431230740463788364881) (629860196013471580057677354875128557126104470462879179325850004308636894420684913541957463620302044811870067368544743725983349643843879299322961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (629860196013471580057677354875128557126104470462879179325850004308636894420684913541957463620302044811870067368544743725983349643843879299322961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (629860196013471580057677354875128557126104470462879179325850004308636894420684913541957463620302044811870067368544743725983349643843879299322961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (44881544160646075452638595300126004702353873931998046954712637907057637758787229163943198044426294678355004432471431230740463788364881 : Int) * 629860196013471580057677354875128557126104470462879179325850004308636894420684913541957463620302044811870067368544743725983349643843879299322961 = (44881544160646075452638595300126004702353873931998046954712637907057637758787229163943198044426294678355004432471431230740463788364881 : Int) * 629860196013471580057677354875128557126104470462879179325850004308636894420684913541957463620302044811870067368544743725983349643843879299322961 := rfl
  have hBridge19 : (q11EdgeS001G034082F02LogP5 * (q11EdgeS001G034082F02LogY ^ 2)) = q11EdgeS001G034082F02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G034082F02LogY ^ 2) 5 q11EdgeS001G034082F02LogP5 q11EdgeS001G034082F02LogP6 q11EdgeS001G034082F02LogP5_exact hBridge19
def q11EdgeS001G034082F02LogPositive : QI := ⟨((1747338060663 : Rat) / 549755813888), ((1747338060687 : Rat) / 549755813888)⟩
theorem q11EdgeS001G034082F02LogPositive_exact : logPos q11EdgeS001G034082F02LogArgument q11EdgeS001G034082F02LogK = q11EdgeS001G034082F02LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G034082F02LogArgument q11EdgeS001G034082F02LogK q11EdgeS001G034082F02LogDown q11EdgeS001G034082F02LogUp q11EdgeS001G034082F02LogY q11EdgeS001G034082F02LogH0 q11EdgeS001G034082F02LogP6 q11EdgeS001G034082F02LogPositive
    q11EdgeS001G034082F02LogDown_exact q11EdgeS001G034082F02LogUp_exact q11EdgeS001G034082F02LogY_exact q11EdgeS001G034082F02LogH0_exact q11EdgeS001G034082F02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G034082F02LogDown = N3.frac (412455251579) (549755813888) := rfl
  have hBridge5 : q11EdgeS001G034082F02LogUp = N3.frac (824910503159) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G034082F02LogY = N3.frac (-137300562309) (962211065467) := rfl
  have hBridge7 : q11EdgeS001G034082F02LogH0 = N3.frac (263716999278424930114794507151865329157127214931214139416665599966014315219836281812511135455090430114556322036942408954028) (261917308673584943335328393593164349465948829983005536989605122276051263344770228916755238761250008224522479726152860287865) := rfl
  have hBridge8 : q11EdgeS001G034082F02LogP6 = N3.frac (44881544160646075452638595300126004702353873931998046954712637907057637758787229163943198044426294678355004432471431230740463788364881) (629860196013471580057677354875128557126104470462879179325850004308636894420684913541957463620302044811870067368544743725983349643843879299322961) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (412455251579 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 412455251578 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G034082F02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (962211065467 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 962211065466 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-137300562309 : Int) * 1 < (0 : Int) * 962211065467 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137300562308 rfl
  have hBridge16 : q11EdgeS001G034082F02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G034082F02LogY) = N3.frac (137300562309) (962211065467) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-137300562309) (962211065467))
  have hInt18 : (962211065467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (261917308673584943335328393593164349465948829983005536989605122276051263344770228916755238761250008224522479726152860287865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (252019732643059288845215154261616205227670556134049793249728424408840102200482764128292551536916347646480288174594450082496173980657955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-137300562309 : Int) * (263716999278424930114794507151865329157127214931214139416665599966014315219836281812511135455090430114556322036942408954028 : Int) * (252019732643059288845215154261616205227670556134049793249728424408840102200482764128292551536916347646480288174594450082496173980657955 : Int) = (-36208492291369890156605313751935631751514939625102802097999708121150616769227098443777568609307982671173250301723081020437080930530652 : Int) * 962211065467 * 261917308673584943335328393593164349465948829983005536989605122276051263344770228916755238761250008224522479726152860287865 := rfl
  have hBridge22 : (q11EdgeS001G034082F02LogY * q11EdgeS001G034082F02LogH0) = N3.frac (-36208492291369890156605313751935631751514939625102802097999708121150616769227098443777568609307982671173250301723081020437080930530652) (252019732643059288845215154261616205227670556134049793249728424408840102200482764128292551536916347646480288174594450082496173980657955) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (252019732643059288845215154261616205227670556134049793249728424408840102200482764128292551536916347646480288174594450082496173980657955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (252019732643059288845215154261616205227670556134049793249728424408840102200482764128292551536916347646480288174594450082496173980657955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-36208492291369890156605313751935631751514939625102802097999708121150616769227098443777568609307982671173250301723081020437080930530652 : Int) * (252019732643059288845215154261616205227670556134049793249728424408840102200482764128292551536916347646480288174594450082496173980657955 : Int) = (-72416984582739780313210627503871263503029879250205604195999416242301233538454196887555137218615965342346500603446162040874161861061304 : Int) * 1 * 252019732643059288845215154261616205227670556134049793249728424408840102200482764128292551536916347646480288174594450082496173980657955 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G034082F02LogY * q11EdgeS001G034082F02LogH0)) = N3.frac (-72416984582739780313210627503871263503029879250205604195999416242301233538454196887555137218615965342346500603446162040874161861061304) (252019732643059288845215154261616205227670556134049793249728424408840102200482764128292551536916347646480288174594450082496173980657955) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (962211065467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (629860196013471580057677354875128557126104470462879179325850004308636894420684913541957463620302044811870067368544743725983349643843879299322961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (606058450301375954932821716947715715690907358003238805811616691421240046890953218383099667878883721670788277091452506821840902353104614078008091715547287787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (137300562309 : Int) * (44881544160646075452638595300126004702353873931998046954712637907057637758787229163943198044426294678355004432471431230740463788364881 : Int) * (606058450301375954932821716947715715690907358003238805811616691421240046890953218383099667878883721670788277091452506821840902353104614078008091715547287787 : Int) = (6162261250552921588381320832463185064186765066767828674771830242147722543954717070097445039235479422643476399702514926558689604581950532967870229 : Int) * 962211065467 * 629860196013471580057677354875128557126104470462879179325850004308636894420684913541957463620302044811870067368544743725983349643843879299322961 := rfl
  have hBridge32 : ((-q11EdgeS001G034082F02LogY) * q11EdgeS001G034082F02LogP6) = N3.frac (6162261250552921588381320832463185064186765066767828674771830242147722543954717070097445039235479422643476399702514926558689604581950532967870229) (606058450301375954932821716947715715690907358003238805811616691421240046890953218383099667878883721670788277091452506821840902353104614078008091715547287787) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (962211065467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (962211065467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (925850134507139359928089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-137300562309 : Int) * (-137300562309 : Int) * (925850134507139359928089 : Int) = (18851444410367591411481 : Int) * 962211065467 * 962211065467 := rfl
  have hBridge37 : (q11EdgeS001G034082F02LogY * q11EdgeS001G034082F02LogY) = N3.frac (18851444410367591411481) (925850134507139359928089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G034082F02LogY ^ 2) = (q11EdgeS001G034082F02LogY * q11EdgeS001G034082F02LogY) := pow_two q11EdgeS001G034082F02LogY
  have hBridge39 : (q11EdgeS001G034082F02LogY ^ 2) = N3.frac (18851444410367591411481) (925850134507139359928089) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (925850134507139359928089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (925850134507139359928089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 925850134507139359928089 - (18851444410367591411481 : Int) * 1) * (925850134507139359928089 : Int) = (906998690096771768516608 : Int) * 1 * 925850134507139359928089 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G034082F02LogY ^ 2)) = N3.frac (906998690096771768516608) (925850134507139359928089) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (606058450301375954932821716947715715690907358003238805811616691421240046890953218383099667878883721670788277091452506821840902353104614078008091715547287787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (925850134507139359928089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (593718356846216643646476176714476720348848289078629022496535579092706176250279215138139769445583020257635519946533699986629371587638028053612991055621259264 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (906998690096771768516608 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (6162261250552921588381320832463185064186765066767828674771830242147722543954717070097445039235479422643476399702514926558689604581950532967870229 : Int) * 925850134507139359928089 * (593718356846216643646476176714476720348848289078629022496535579092706176250279215138139769445583020257635519946533699986629371587638028053612991055621259264 : Int) = (6162261250552921588381320832463185064186765066767828674771830242147722543954717070097445039235479422643476399702514926558689604581950532967870229 : Int) * 606058450301375954932821716947715715690907358003238805811616691421240046890953218383099667878883721670788277091452506821840902353104614078008091715547287787 * (906998690096771768516608 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G034082F02LogY) * q11EdgeS001G034082F02LogP6) / ((1 : Rat) - (q11EdgeS001G034082F02LogY ^ 2))) = N3.frac (6162261250552921588381320832463185064186765066767828674771830242147722543954717070097445039235479422643476399702514926558689604581950532967870229) (593718356846216643646476176714476720348848289078629022496535579092706176250279215138139769445583020257635519946533699986629371587638028053612991055621259264) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (593718356846216643646476176714476720348848289078629022496535579092706176250279215138139769445583020257635519946533699986629371587638028053612991055621259264 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (296859178423108321823238088357238360174424144539314511248267789546353088125139607569069884722791510128817759973266849993314685793819014026806495527810629632 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (6162261250552921588381320832463185064186765066767828674771830242147722543954717070097445039235479422643476399702514926558689604581950532967870229 : Int) * (296859178423108321823238088357238360174424144539314511248267789546353088125139607569069884722791510128817759973266849993314685793819014026806495527810629632 : Int) = (6162261250552921588381320832463185064186765066767828674771830242147722543954717070097445039235479422643476399702514926558689604581950532967870229 : Int) * 1 * 593718356846216643646476176714476720348848289078629022496535579092706176250279215138139769445583020257635519946533699986629371587638028053612991055621259264 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G034082F02LogY) * q11EdgeS001G034082F02LogP6) / ((1 : Rat) - (q11EdgeS001G034082F02LogY ^ 2)))) = N3.frac (6162261250552921588381320832463185064186765066767828674771830242147722543954717070097445039235479422643476399702514926558689604581950532967870229) (296859178423108321823238088357238360174424144539314511248267789546353088125139607569069884722791510128817759973266849993314685793819014026806495527810629632) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge61 : (q11EdgeS001G034082F02LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS001G034082F02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS001G034082F02LogK : Rat) = N3.frac (5) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G034082F02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((824910503159 : Int) * 549755813888 - (412455251579 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS001G034082F02LogUp - q11EdgeS001G034082F02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (824910503158 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (412455251579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (824910503158 : Int) = (1 : Int) * 1099511627776 * (412455251579 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G034082F02LogUp - q11EdgeS001G034082F02LogDown) / q11EdgeS001G034082F02LogDown) = N3.frac (1) (824910503158) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (252019732643059288845215154261616205227670556134049793249728424408840102200482764128292551536916347646480288174594450082496173980657955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (296859178423108321823238088357238360174424144539314511248267789546353088125139607569069884722791510128817759973266849993314685793819014026806495527810629632 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (16327254813270957700278094859648109809593327949662298118654728425049419846882678416298843659753533057084976798529676749632307718660045771474357254029584629760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-72416984582739780313210627503871263503029879250205604195999416242301233538454196887555137218615965342346500603446162040874161861061304 : Int) * 296859178423108321823238088357238360174424144539314511248267789546353088125139607569069884722791510128817759973266849993314685793819014026806495527810629632 - (6162261250552921588381320832463185064186765066767828674771830242147722543954717070097445039235479422643476399702514926558689604581950532967870229 : Int) * 252019732643059288845215154261616205227670556134049793249728424408840102200482764128292551536916347646480288174594450082496173980657955) * (16327254813270957700278094859648109809593327949662298118654728425049419846882678416298843659753533057084976798529676749632307718660045771474357254029584629760 : Int) = (-4691579297289145584757660204235988683919694919808605343248812313810824964317002910361398798549465030758510752591836288568501480966839394403203833254992158083 : Int) * 252019732643059288845215154261616205227670556134049793249728424408840102200482764128292551536916347646480288174594450082496173980657955 * 296859178423108321823238088357238360174424144539314511248267789546353088125139607569069884722791510128817759973266849993314685793819014026806495527810629632 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G034082F02LogY * q11EdgeS001G034082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS001G034082F02LogY) * q11EdgeS001G034082F02LogP6) / ((1 : Rat) - (q11EdgeS001G034082F02LogY ^ 2))))) = N3.frac (-4691579297289145584757660204235988683919694919808605343248812313810824964317002910361398798549465030758510752591836288568501480966839394403203833254992158083) (16327254813270957700278094859648109809593327949662298118654728425049419846882678416298843659753533057084976798529676749632307718660045771474357254029584629760) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G034082F02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (16327254813270957700278094859648109809593327949662298118654728425049419846882678416298843659753533057084976798529676749632307718660045771474357254029584629760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (311417671456736711507379433815920063201777037614103281376928871632564923226979797674157021708555852071475540133088622086187509892655291966902871208755200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-4691579297289145584757660204235988683919694919808605343248812313810824964317002910361398798549465030758510752591836288568501480966839394403203833254992158083 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 16327254813270957700278094859648109809593327949662298118654728425049419846882678416298843659753533057084976798529676749632307718660045771474357254029584629760) * (311417671456736711507379433815920063201777037614103281376928871632564923226979797674157021708555852071475540133088622086187509892655291966902871208755200000000000000000000 : Int) = (989806631149743226742050513671161836929221274016743831475017324393854200591446136733168782140856883659699370895032080184980941211502991942652809184622119518440467108054217 : Int) * 16327254813270957700278094859648109809593327949662298118654728425049419846882678416298843659753533057084976798529676749632307718660045771474357254029584629760 * 200000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G034082F02LogY * q11EdgeS001G034082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS001G034082F02LogY) * q11EdgeS001G034082F02LogP6) / ((1 : Rat) - (q11EdgeS001G034082F02LogY ^ 2))))) + ((q11EdgeS001G034082F02LogK : Rat) * L2.lo)) = N3.frac (989806631149743226742050513671161836929221274016743831475017324393854200591446136733168782140856883659699370895032080184980941211502991942652809184622119518440467108054217) (311417671456736711507379433815920063201777037614103281376928871632564923226979797674157021708555852071475540133088622086187509892655291966902871208755200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (252019732643059288845215154261616205227670556134049793249728424408840102200482764128292551536916347646480288174594450082496173980657955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (296859178423108321823238088357238360174424144539314511248267789546353088125139607569069884722791510128817759973266849993314685793819014026806495527810629632 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (16327254813270957700278094859648109809593327949662298118654728425049419846882678416298843659753533057084976798529676749632307718660045771474357254029584629760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-72416984582739780313210627503871263503029879250205604195999416242301233538454196887555137218615965342346500603446162040874161861061304 : Int) * 296859178423108321823238088357238360174424144539314511248267789546353088125139607569069884722791510128817759973266849993314685793819014026806495527810629632 + (6162261250552921588381320832463185064186765066767828674771830242147722543954717070097445039235479422643476399702514926558689604581950532967870229 : Int) * 252019732643059288845215154261616205227670556134049793249728424408840102200482764128292551536916347646480288174594450082496173980657955) * (16327254813270957700278094859648109809593327949662298118654728425049419846882678416298843659753533057084976798529676749632307718660045771474357254029584629760 : Int) = (-4691579296611296847196838829514043392348744562748061185904351159585923637680753430526379920838746076442608016101053884601224839045383537899189274628526432893 : Int) * 252019732643059288845215154261616205227670556134049793249728424408840102200482764128292551536916347646480288174594450082496173980657955 * 296859178423108321823238088357238360174424144539314511248267789546353088125139607569069884722791510128817759973266849993314685793819014026806495527810629632 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G034082F02LogY * q11EdgeS001G034082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G034082F02LogY) * q11EdgeS001G034082F02LogP6) / ((1 : Rat) - (q11EdgeS001G034082F02LogY ^ 2))))) = N3.frac (-4691579296611296847196838829514043392348744562748061185904351159585923637680753430526379920838746076442608016101053884601224839045383537899189274628526432893) (16327254813270957700278094859648109809593327949662298118654728425049419846882678416298843659753533057084976798529676749632307718660045771474357254029584629760) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (16327254813270957700278094859648109809593327949662298118654728425049419846882678416298843659753533057084976798529676749632307718660045771474357254029584629760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (824910503158 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (16327254813270957700278094859648109809593327949662298118654728425049419846882678416298843659753533057084976798529676749632307718660045771474357254029584629760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-4691579296611296847196838829514043392348744562748061185904351159585923637680753430526379920838746076442608016101053884601224839045383537899189274628526432893 : Int) * 824910503158 + (1 : Int) * 16327254813270957700278094859648109809593327949662298118654728425049419846882678416298843659753533057084976798529676749632307718660045771474357254029584629760) * (16327254813270957700278094859648109809593327949662298118654728425049419846882678416298843659753533057084976798529676749632307718660045771474357254029584629760 : Int) = (-4691579296591504088163264369409280572807949378664742890629235711740563269338489176862482849161622447511472925818459152583514417081179184632134608511274050173 : Int) * 16327254813270957700278094859648109809593327949662298118654728425049419846882678416298843659753533057084976798529676749632307718660045771474357254029584629760 * 824910503158 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G034082F02LogY * q11EdgeS001G034082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G034082F02LogY) * q11EdgeS001G034082F02LogP6) / ((1 : Rat) - (q11EdgeS001G034082F02LogY ^ 2))))) + ((q11EdgeS001G034082F02LogUp - q11EdgeS001G034082F02LogDown) / q11EdgeS001G034082F02LogDown)) = N3.frac (-4691579296591504088163264369409280572807949378664742890629235711740563269338489176862482849161622447511472925818459152583514417081179184632134608511274050173) (16327254813270957700278094859648109809593327949662298118654728425049419846882678416298843659753533057084976798529676749632307718660045771474357254029584629760) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G034082F02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (16327254813270957700278094859648109809593327949662298118654728425049419846882678416298843659753533057084976798529676749632307718660045771474357254029584629760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (311417671456736711507379433815920063201777037614103281376928871632564923226979797674157021708555852071475540133088622086187509892655291966902871208755200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-4691579296591504088163264369409280572807949378664742890629235711740563269338489176862482849161622447511472925818459152583514417081179184632134608511274050173 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 16327254813270957700278094859648109809593327949662298118654728425049419846882678416298843659753533057084976798529676749632307718660045771474357254029584629760) * (311417671456736711507379433815920063201777037614103281376928871632564923226979797674157021708555852071475540133088622086187509892655291966902871208755200000000000000000000 : Int) = (989806631163049682290833474732507183372648093158934821954821234493237997008144351752855729937149302622722214161941580331282438630446561002391555128397646266475359882066743 : Int) * 16327254813270957700278094859648109809593327949662298118654728425049419846882678416298843659753533057084976798529676749632307718660045771474357254029584629760 * 100000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G034082F02LogY * q11EdgeS001G034082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G034082F02LogY) * q11EdgeS001G034082F02LogP6) / ((1 : Rat) - (q11EdgeS001G034082F02LogY ^ 2))))) + ((q11EdgeS001G034082F02LogUp - q11EdgeS001G034082F02LogDown) / q11EdgeS001G034082F02LogDown)) + ((q11EdgeS001G034082F02LogK : Rat) * L2.hi)) = N3.frac (989806631163049682290833474732507183372648093158934821954821234493237997008144351752855729937149302622722214161941580331282438630446561002391555128397646266475359882066743) (311417671456736711507379433815920063201777037614103281376928871632564923226979797674157021708555852071475540133088622086187509892655291966902871208755200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (311417671456736711507379433815920063201777037614103281376928871632564923226979797674157021708555852071475540133088622086187509892655291966902871208755200000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (3494676121326 : Int) * 311417671456736711507379433815920063201777037614103281376928871632564923226979797674157021708555852071475540133088622086187509892655291966902871208755200000000000000000000 ≤ (989806631149743226742050513671161836929221274016743831475017324393854200591446136733168782140856883659699370895032080184980941211502991942652809184622119518440467108054217 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 129770455781622960194642971127393574333679506408323683409129286975436888029778011097123562147548229616884851148164308585365820336191149417450350542304038926479413731131392 rfl
  have hInt115 : (989806631149743226742050513671161836929221274016743831475017324393854200591446136733168782140856883659699370895032080184980941211502991942652809184622119518440467108054217 : Int) * 1099511627776 < ((3494676121326 : Int)+1) * 311417671456736711507379433815920063201777037614103281376928871632564923226979797674157021708555852071475540133088622086187509892655291966902871208755200000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 181647215675113751312736462688526488868097531205779597967799584657128035197201786577033459561007622454590688984924313500821689556464142549452520666451161073520586268868607 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G034082F02LogY * q11EdgeS001G034082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS001G034082F02LogY) * q11EdgeS001G034082F02LogP6) / ((1 : Rat) - (q11EdgeS001G034082F02LogY ^ 2))))) + ((q11EdgeS001G034082F02LogK : Rat) * L2.lo))) = N3.frac (3494676121326) 1099511627776 := root129_rdn_cert (3494676121326 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (311417671456736711507379433815920063201777037614103281376928871632564923226979797674157021708555852071475540133088622086187509892655291966902871208755200000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((3494676121374 : Int)-1) * 311417671456736711507379433815920063201777037614103281376928871632564923226979797674157021708555852071475540133088622086187509892655291966902871208755200000000000000000000 < (989806631163049682290833474732507183372648093158934821954821234493237997008144351752855729937149302622722214161941580331282438630446561002391555128397646266475359882066743 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 123742497686338411640856042274024814414530680076385905356516252927335880011375377854357173567239536128920607631468643703459090541810764910562193614482402126611987004653567 rfl
  have hInt119 : (989806631163049682290833474732507183372648093158934821954821234493237997008144351752855729937149302622722214161941580331282438630446561002391555128397646266475359882066743 : Int) * 1099511627776 ≤ (3494676121374 : Int) * 311417671456736711507379433815920063201777037614103281376928871632564923226979797674157021708555852071475540133088622086187509892655291966902871208755200000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 187675173770398299866523391541895248787246357537717376020412618705229043215604419819799848141316315942554932501619978382728419350844527056340677594272797873388012995346432 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G034082F02LogY * q11EdgeS001G034082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G034082F02LogY) * q11EdgeS001G034082F02LogP6) / ((1 : Rat) - (q11EdgeS001G034082F02LogY ^ 2))))) + ((q11EdgeS001G034082F02LogUp - q11EdgeS001G034082F02LogDown) / q11EdgeS001G034082F02LogDown)) + ((q11EdgeS001G034082F02LogK : Rat) * L2.hi))) = N3.frac (3494676121374) 1099511627776 := root129_rup_cert (3494676121374 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G034082F02LogPositive.lo = N3.frac (1747338060663) (549755813888) := rfl
  have hBridge122 : q11EdgeS001G034082F02LogPositive.hi = N3.frac (1747338060687) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (3494676121326 : Int) * 549755813888 = (1747338060663 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G034082F02LogY * q11EdgeS001G034082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS001G034082F02LogY) * q11EdgeS001G034082F02LogP6) / ((1 : Rat) - (q11EdgeS001G034082F02LogY ^ 2))))) + ((q11EdgeS001G034082F02LogK : Rat) * L2.lo))) = q11EdgeS001G034082F02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (3494676121374 : Int) * 549755813888 = (1747338060687 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G034082F02LogY * q11EdgeS001G034082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G034082F02LogY) * q11EdgeS001G034082F02LogP6) / ((1 : Rat) - (q11EdgeS001G034082F02LogY ^ 2))))) + ((q11EdgeS001G034082F02LogUp - q11EdgeS001G034082F02LogDown) / q11EdgeS001G034082F02LogDown)) + ((q11EdgeS001G034082F02LogK : Rat) * L2.hi))) = q11EdgeS001G034082F02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G034082F02LogValue : QI := ⟨((1747338060663 : Rat) / 549755813888), ((1747338060687 : Rat) / 549755813888)⟩
theorem q11EdgeS001G034082F02LogValue_exact : logI q11EdgeS001G034082F02LogArgument = q11EdgeS001G034082F02LogValue := by
  refine q11LogI082_exact q11EdgeS001G034082F02LogArgument q11EdgeS001G034082F02LogK q11EdgeS001G034082F02LogPositive q11EdgeS001G034082F02LogValue q11EdgeS001G034082F02LogK_exact q11EdgeS001G034082F02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G034082F02LogArgument = N3.frac (966617211974100900773933143604038893728041) (40262203449071947362832730078226025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (40262203449071947362832730078226025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40262203449071947362832730078226024999999 rfl
  have hInt7 : (0 : Int) * 40262203449071947362832730078226025000000 < (966617211974100900773933143604038893728041 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 966617211974100900773933143604038893728040 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G034082F02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G034082F02LogPositive.lo = N3.frac (1747338060663) (549755813888) := rfl
  have hBridge10 : q11EdgeS001G034082F02LogPositive.hi = N3.frac (1747338060687) (549755813888) := rfl
  have hBridge11 : q11EdgeS001G034082F02LogValue.lo = N3.frac (1747338060663) (549755813888) := rfl
  have hBridge12 : q11EdgeS001G034082F02LogValue.hi = N3.frac (1747338060687) (549755813888) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1747338060663 : Int) * 549755813888 = (1747338060663 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS001G034082F02LogPositive.lo = q11EdgeS001G034082F02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1747338060687 : Int) * 549755813888 = (1747338060687 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS001G034082F02LogPositive.hi = q11EdgeS001G034082F02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G034082F02AtanMagnitude : Rat := ((982817798178046468429 : Rat) / 26198999190000000000)
def q11EdgeS001G034082F02AtanReduced : Rat := ((26198999190000000000 : Rat) / 982817798178046468429)
def q11EdgeS001G034082F02AtanRatio : Rat := ((26198999190000000000 : Rat) / 982817798178046468429)
def q11EdgeS001G034082F02AtanDown : Rat := ((29309709591 : Rat) / 1099511627776)
def q11EdgeS001G034082F02AtanUp : Rat := ((3663713699 : Rat) / 137438953472)
def q11EdgeS001G034082F02AtanIndex : Nat := 0
theorem q11EdgeS001G034082F02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G034082F02AtanArgument = q11EdgeS001G034082F02AtanMagnitude := by
  have hBridge1 : q11EdgeS001G034082F02AtanArgument = N3.frac (982817798178046468429) (26198999190000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (26198999190000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26198999189999999999 rfl
  have hInt5 : (0 : Int) * 26198999190000000000 ≤ (982817798178046468429 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 982817798178046468429 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G034082F02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G034082F02AtanMagnitude = N3.frac (982817798178046468429) (26198999190000000000) := rfl
  have hInt8 : (26198999190000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (26198999190000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (982817798178046468429 : Int) * 26198999190000000000 = (982817798178046468429 : Int) * 26198999190000000000 := rfl
  have hBridge11 : q11EdgeS001G034082F02AtanArgument = q11EdgeS001G034082F02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G034082F02AtanReduced_exact : q11AtanPArg082 q11EdgeS001G034082F02AtanMagnitude = q11EdgeS001G034082F02AtanReduced := by
  have hBridge1 : q11EdgeS001G034082F02AtanMagnitude = N3.frac (982817798178046468429) (26198999190000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (26198999190000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26198999189999999999 rfl
  have hInt5 : (1 : Int) * 26198999190000000000 < (982817798178046468429 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 956618798988046468428 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G034082F02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (26198999190000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (982817798178046468429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (982817798178046468429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 26198999190000000000 * (982817798178046468429 : Int) = (26198999190000000000 : Int) * 1 * (982817798178046468429 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G034082F02AtanMagnitude) = N3.frac (26198999190000000000) (982817798178046468429) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G034082F02AtanReduced = N3.frac (26198999190000000000) (982817798178046468429) := rfl
  have hInt14 : (982817798178046468429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (982817798178046468429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (26198999190000000000 : Int) * 982817798178046468429 = (26198999190000000000 : Int) * 982817798178046468429 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G034082F02AtanMagnitude) = q11EdgeS001G034082F02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G034082F02AtanIndex_exact : atIdx q11EdgeS001G034082F02AtanReduced = q11EdgeS001G034082F02AtanIndex := by
  have hBridge1 : q11EdgeS001G034082F02AtanReduced = N3.frac (26198999190000000000) (982817798178046468429) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (982817798178046468429 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 982817798178046468428 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (26198999190000000000 : Int) * 8 < (1 : Int) * 982817798178046468429 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 773225804658046468428 rfl
  have hBridge13 : q11EdgeS001G034082F02AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G034082F02AtanIndex]
theorem q11EdgeS001G034082F02AtanRatio_exact : (q11EdgeS001G034082F02AtanReduced - (q11EdgeS001G034082F02AtanIndex : Rat) / 4) / (1 + q11EdgeS001G034082F02AtanReduced * ((q11EdgeS001G034082F02AtanIndex : Rat) / 4)) = q11EdgeS001G034082F02AtanRatio := by
  have hBridge1 : q11EdgeS001G034082F02AtanReduced = N3.frac (26198999190000000000) (982817798178046468429) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G034082F02AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G034082F02AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G034082F02AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G034082F02AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (982817798178046468429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (982817798178046468429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((26198999190000000000 : Int) * 1 - (0 : Int) * 982817798178046468429) * (982817798178046468429 : Int) = (26198999190000000000 : Int) * 982817798178046468429 * 1 := rfl
  have hBridge16 : (q11EdgeS001G034082F02AtanReduced - ((q11EdgeS001G034082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (26198999190000000000) (982817798178046468429) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (982817798178046468429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (26198999190000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 982817798178046468429 * 1 := rfl
  have hBridge22 : (q11EdgeS001G034082F02AtanReduced * ((q11EdgeS001G034082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G034082F02AtanReduced * ((q11EdgeS001G034082F02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (982817798178046468429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (982817798178046468429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (26198999190000000000 : Int) * 1 * (982817798178046468429 : Int) = (26198999190000000000 : Int) * 982817798178046468429 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G034082F02AtanReduced - ((q11EdgeS001G034082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G034082F02AtanReduced * ((q11EdgeS001G034082F02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (26198999190000000000) (982817798178046468429) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G034082F02AtanRatio = N3.frac (26198999190000000000) (982817798178046468429) := rfl
  have hInt35 : (982817798178046468429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (982817798178046468429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (26198999190000000000 : Int) * 982817798178046468429 = (26198999190000000000 : Int) * 982817798178046468429 := rfl
  have hBridge38 : ((q11EdgeS001G034082F02AtanReduced - ((q11EdgeS001G034082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G034082F02AtanReduced * ((q11EdgeS001G034082F02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G034082F02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G034082F02AtanDown_exact : rdn q11EdgeS001G034082F02AtanRatio = q11EdgeS001G034082F02AtanDown := by
  have hBridge1 : q11EdgeS001G034082F02AtanRatio = N3.frac (26198999190000000000) (982817798178046468429) := rfl
  have hInt2 : 0 < (982817798178046468429 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (29309709591 : Int) * 982817798178046468429 ≤ (26198999190000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34414600082859997461 rfl
  have hInt4 : (26198999190000000000 : Int) * 1099511627776 < ((29309709591 : Int)+1) * 982817798178046468429 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 948403198095186470967 rfl
  have hBridge5 : (rdn q11EdgeS001G034082F02AtanRatio) = N3.frac (29309709591) 1099511627776 := root129_rdn_cert (29309709591 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G034082F02AtanDown = N3.frac (29309709591) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (29309709591 : Int) * 1099511627776 = (29309709591 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G034082F02AtanRatio) = q11EdgeS001G034082F02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G034082F02AtanUp_exact : rup q11EdgeS001G034082F02AtanRatio = q11EdgeS001G034082F02AtanUp := by
  have hBridge1 : q11EdgeS001G034082F02AtanRatio = N3.frac (26198999190000000000) (982817798178046468429) := rfl
  have hInt2 : 0 < (982817798178046468429 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((29309709592 : Int)-1) * 982817798178046468429 < (26198999190000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34414600082859997460 rfl
  have hInt4 : (26198999190000000000 : Int) * 1099511627776 ≤ (29309709592 : Int) * 982817798178046468429 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 948403198095186470968 rfl
  have hBridge5 : (rup q11EdgeS001G034082F02AtanRatio) = N3.frac (29309709592) 1099511627776 := root129_rup_cert (29309709592 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G034082F02AtanUp = N3.frac (3663713699) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (29309709592 : Int) * 137438953472 = (3663713699 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G034082F02AtanRatio) = q11EdgeS001G034082F02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G034082F02AtanH0 : Rat := ((993930819568236774565682577695828509432915493671435689889936445246452419817289160940688804426028974583174553030250213363437 : Rat) / (385 * 2 ^ 400))
def q11EdgeS001G034082F02AtanH1 : Rat := ((822004568886363028794206399179249940691242459987682407698272268119798074401172162707665747158446249 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS001G034082F02AtanH2 : Rat := ((135978208737067150007634553032994981673105108410336884072817542767171635277 : Rat) / (385 * 2 ^ 240))
def q11EdgeS001G034082F02AtanH3 : Rat := ((16067637900990725529316027465036184206693277521895 : Rat) / (77 * 2 ^ 160))
def q11EdgeS001G034082F02AtanH4 : Rat := ((13290452484074142105282407 : Rat) / (99 * 2 ^ 80))
def q11EdgeS001G034082F02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G034082F02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G034082F02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G034082F02AtanP1 : Rat := ((859059076308757387281 : Rat) / (1 * 2 ^ 80))
def q11EdgeS001G034082F02AtanP2 : Rat := ((737982496588455447746911148912589420572961 : Rat) / (1 * 2 ^ 160))
def q11EdgeS001G034082F02AtanP3 : Rat := ((633970561851309236714388773392554776881084300988425108393909041 : Rat) / (1 * 2 ^ 240))
def q11EdgeS001G034082F02AtanP4 : Rat := ((544618165270929656572405945912498530398414024972701851115563687080148693673524307521 : Rat) / (1 * 2 ^ 320))
def q11EdgeS001G034082F02AtanP5 : Rat := ((467859177998615002210912471257731634035471911847056647779504221140059373948210603582152689789428738040401 : Rat) / (1 * 2 ^ 400))
def q11EdgeS001G034082F02AtanP6 : Rat := ((401918673294064710493333111394794868522998879110741099138877509389081065869803852432148443148586770209823436940367188581539681 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS001G034082F02AtanH6_exact : hsum (-q11EdgeS001G034082F02AtanDown ^ 2) 6 0 = q11EdgeS001G034082F02AtanH6 := by
  have hBridge1 : q11EdgeS001G034082F02AtanDown = N3.frac (29309709591) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (29309709591 : Int) * (29309709591 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (859059076308757387281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G034082F02AtanDown * q11EdgeS001G034082F02AtanDown) = N3.frac (859059076308757387281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G034082F02AtanDown ^ 2) = (q11EdgeS001G034082F02AtanDown * q11EdgeS001G034082F02AtanDown) := pow_two q11EdgeS001G034082F02AtanDown
  have hBridge8 : (q11EdgeS001G034082F02AtanDown ^ 2) = N3.frac (859059076308757387281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G034082F02AtanDown ^ 2)) = N3.frac (-859059076308757387281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (859059076308757387281) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G034082F02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G034082F02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G034082F02AtanH5_exact : hsum (-q11EdgeS001G034082F02AtanDown ^ 2) 5 1 = q11EdgeS001G034082F02AtanH5 := by
  have hBridge1 : q11EdgeS001G034082F02AtanDown = N3.frac (29309709591) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (29309709591 : Int) * (29309709591 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (859059076308757387281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G034082F02AtanDown * q11EdgeS001G034082F02AtanDown) = N3.frac (859059076308757387281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G034082F02AtanDown ^ 2) = (q11EdgeS001G034082F02AtanDown * q11EdgeS001G034082F02AtanDown) := pow_two q11EdgeS001G034082F02AtanDown
  have hBridge8 : (q11EdgeS001G034082F02AtanDown ^ 2) = N3.frac (859059076308757387281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G034082F02AtanDown ^ 2)) = N3.frac (-859059076308757387281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (859059076308757387281) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G034082F02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G034082F02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-859059076308757387281 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G034082F02AtanDown ^ 2)) * q11EdgeS001G034082F02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G034082F02AtanDown ^ 2)) * q11EdgeS001G034082F02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G034082F02AtanDown ^ 2)) * q11EdgeS001G034082F02AtanH6)) = q11EdgeS001G034082F02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G034082F02AtanDown ^ 2) 5 0 q11EdgeS001G034082F02AtanH6 q11EdgeS001G034082F02AtanH5 q11EdgeS001G034082F02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_40447493f59e546f : q11EdgeS001G034082F02AtanH4 = N3.frac (13290452484074142105282407) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G034082F02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G034082F02AtanH4_exact : hsum (-q11EdgeS001G034082F02AtanDown ^ 2) 4 2 = q11EdgeS001G034082F02AtanH4 := by
  have hBridge1 : q11EdgeS001G034082F02AtanDown = N3.frac (29309709591) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (29309709591 : Int) * (29309709591 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (859059076308757387281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G034082F02AtanDown * q11EdgeS001G034082F02AtanDown) = N3.frac (859059076308757387281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G034082F02AtanDown ^ 2) = (q11EdgeS001G034082F02AtanDown * q11EdgeS001G034082F02AtanDown) := pow_two q11EdgeS001G034082F02AtanDown
  have hBridge8 : (q11EdgeS001G034082F02AtanDown ^ 2) = N3.frac (859059076308757387281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G034082F02AtanDown ^ 2)) = N3.frac (-859059076308757387281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (859059076308757387281) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G034082F02AtanH4 = N3.frac (13290452484074142105282407) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_40447493f59e546f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G034082F02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-859059076308757387281 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-859059076308757387281 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G034082F02AtanDown ^ 2)) * q11EdgeS001G034082F02AtanH5) = N3.frac (-859059076308757387281) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-859059076308757387281 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13290452484074142105282407 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G034082F02AtanDown ^ 2)) * q11EdgeS001G034082F02AtanH5)) = N3.frac (13290452484074142105282407) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13290452484074142105282407 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13290452484074142105282407 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G034082F02AtanDown ^ 2)) * q11EdgeS001G034082F02AtanH5)) = q11EdgeS001G034082F02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G034082F02AtanDown ^ 2) 4 1 q11EdgeS001G034082F02AtanH5 q11EdgeS001G034082F02AtanH4 q11EdgeS001G034082F02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_483fdc942319c068 : q11EdgeS001G034082F02AtanH3 = N3.frac (16067637900990725529316027465036184206693277521895) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G034082F02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G034082F02AtanH3_exact : hsum (-q11EdgeS001G034082F02AtanDown ^ 2) 3 3 = q11EdgeS001G034082F02AtanH3 := by
  have hBridge1 : q11EdgeS001G034082F02AtanDown = N3.frac (29309709591) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (29309709591 : Int) * (29309709591 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (859059076308757387281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G034082F02AtanDown * q11EdgeS001G034082F02AtanDown) = N3.frac (859059076308757387281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G034082F02AtanDown ^ 2) = (q11EdgeS001G034082F02AtanDown * q11EdgeS001G034082F02AtanDown) := pow_two q11EdgeS001G034082F02AtanDown
  have hBridge8 : (q11EdgeS001G034082F02AtanDown ^ 2) = N3.frac (859059076308757387281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G034082F02AtanDown ^ 2)) = N3.frac (-859059076308757387281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (859059076308757387281) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G034082F02AtanH3 = N3.frac (16067637900990725529316027465036184206693277521895) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_483fdc942319c068
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G034082F02AtanH4 = N3.frac (13290452484074142105282407) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_40447493f59e546f
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-859059076308757387281 : Int) * (13290452484074142105282407 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-1268587092743795846357956406132715645997207263 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G034082F02AtanDown ^ 2)) * q11EdgeS001G034082F02AtanH4) = N3.frac (-1268587092743795846357956406132715645997207263) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-1268587092743795846357956406132715645997207263 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16067637900990725529316027465036184206693277521895 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G034082F02AtanDown ^ 2)) * q11EdgeS001G034082F02AtanH4)) = N3.frac (16067637900990725529316027465036184206693277521895) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16067637900990725529316027465036184206693277521895 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16067637900990725529316027465036184206693277521895 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G034082F02AtanDown ^ 2)) * q11EdgeS001G034082F02AtanH4)) = q11EdgeS001G034082F02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G034082F02AtanDown ^ 2) 3 2 q11EdgeS001G034082F02AtanH4 q11EdgeS001G034082F02AtanH3 q11EdgeS001G034082F02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_501601475d48cc06 : q11EdgeS001G034082F02AtanH2 = N3.frac (135978208737067150007634553032994981673105108410336884072817542767171635277) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G034082F02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G034082F02AtanH2_exact : hsum (-q11EdgeS001G034082F02AtanDown ^ 2) 2 4 = q11EdgeS001G034082F02AtanH2 := by
  have hBridge1 : q11EdgeS001G034082F02AtanDown = N3.frac (29309709591) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (29309709591 : Int) * (29309709591 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (859059076308757387281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G034082F02AtanDown * q11EdgeS001G034082F02AtanDown) = N3.frac (859059076308757387281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G034082F02AtanDown ^ 2) = (q11EdgeS001G034082F02AtanDown * q11EdgeS001G034082F02AtanDown) := pow_two q11EdgeS001G034082F02AtanDown
  have hBridge8 : (q11EdgeS001G034082F02AtanDown ^ 2) = N3.frac (859059076308757387281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G034082F02AtanDown ^ 2)) = N3.frac (-859059076308757387281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (859059076308757387281) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G034082F02AtanH2 = N3.frac (135978208737067150007634553032994981673105108410336884072817542767171635277) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_501601475d48cc06
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G034082F02AtanH3 = N3.frac (16067637900990725529316027465036184206693277521895) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_483fdc942319c068
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-859059076308757387281 : Int) * (16067637900990725529316027465036184206693277521895 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-13803050173688674055870904841948809122230329817155140509226946472017495 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G034082F02AtanDown ^ 2)) * q11EdgeS001G034082F02AtanH3) = N3.frac (-13803050173688674055870904841948809122230329817155140509226946472017495) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-13803050173688674055870904841948809122230329817155140509226946472017495 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (135978208737067150007634553032994981673105108410336884072817542767171635277 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G034082F02AtanDown ^ 2)) * q11EdgeS001G034082F02AtanH3)) = N3.frac (135978208737067150007634553032994981673105108410336884072817542767171635277) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (135978208737067150007634553032994981673105108410336884072817542767171635277 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (135978208737067150007634553032994981673105108410336884072817542767171635277 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G034082F02AtanDown ^ 2)) * q11EdgeS001G034082F02AtanH3)) = q11EdgeS001G034082F02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G034082F02AtanDown ^ 2) 2 3 q11EdgeS001G034082F02AtanH3 q11EdgeS001G034082F02AtanH2 q11EdgeS001G034082F02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_999d735953a3eaf9 : q11EdgeS001G034082F02AtanH1 = N3.frac (822004568886363028794206399179249940691242459987682407698272268119798074401172162707665747158446249) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G034082F02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G034082F02AtanH1_exact : hsum (-q11EdgeS001G034082F02AtanDown ^ 2) 1 5 = q11EdgeS001G034082F02AtanH1 := by
  have hBridge1 : q11EdgeS001G034082F02AtanDown = N3.frac (29309709591) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (29309709591 : Int) * (29309709591 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (859059076308757387281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G034082F02AtanDown * q11EdgeS001G034082F02AtanDown) = N3.frac (859059076308757387281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G034082F02AtanDown ^ 2) = (q11EdgeS001G034082F02AtanDown * q11EdgeS001G034082F02AtanDown) := pow_two q11EdgeS001G034082F02AtanDown
  have hBridge8 : (q11EdgeS001G034082F02AtanDown ^ 2) = N3.frac (859059076308757387281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G034082F02AtanDown ^ 2)) = N3.frac (-859059076308757387281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (859059076308757387281) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G034082F02AtanH1 = N3.frac (822004568886363028794206399179249940691242459987682407698272268119798074401172162707665747158446249) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_999d735953a3eaf9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G034082F02AtanH2 = N3.frac (135978208737067150007634553032994981673105108410336884072817542767171635277) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_501601475d48cc06
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-859059076308757387281 : Int) * (135978208737067150007634553032994981673105108410336884072817542767171635277 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-116813314395784309292319232009207810266260373209636243779583630585506674791483017058218770711837 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G034082F02AtanDown ^ 2)) * q11EdgeS001G034082F02AtanH2) = N3.frac (-116813314395784309292319232009207810266260373209636243779583630585506674791483017058218770711837) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-116813314395784309292319232009207810266260373209636243779583630585506674791483017058218770711837 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (822004568886363028794206399179249940691242459987682407698272268119798074401172162707665747158446249 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G034082F02AtanDown ^ 2)) * q11EdgeS001G034082F02AtanH2)) = N3.frac (822004568886363028794206399179249940691242459987682407698272268119798074401172162707665747158446249) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (822004568886363028794206399179249940691242459987682407698272268119798074401172162707665747158446249 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (822004568886363028794206399179249940691242459987682407698272268119798074401172162707665747158446249 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G034082F02AtanDown ^ 2)) * q11EdgeS001G034082F02AtanH2)) = q11EdgeS001G034082F02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G034082F02AtanDown ^ 2) 1 4 q11EdgeS001G034082F02AtanH2 q11EdgeS001G034082F02AtanH1 q11EdgeS001G034082F02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_33e09ec3bdbbb6f0 : q11EdgeS001G034082F02AtanH0 = N3.frac (993930819568236774565682577695828509432915493671435689889936445246452419817289160940688804426028974583174553030250213363437) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G034082F02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G034082F02AtanH0_exact : hsum (-q11EdgeS001G034082F02AtanDown ^ 2) 0 6 = q11EdgeS001G034082F02AtanH0 := by
  have hBridge1 : q11EdgeS001G034082F02AtanDown = N3.frac (29309709591) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (29309709591 : Int) * (29309709591 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (859059076308757387281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G034082F02AtanDown * q11EdgeS001G034082F02AtanDown) = N3.frac (859059076308757387281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G034082F02AtanDown ^ 2) = (q11EdgeS001G034082F02AtanDown * q11EdgeS001G034082F02AtanDown) := pow_two q11EdgeS001G034082F02AtanDown
  have hBridge8 : (q11EdgeS001G034082F02AtanDown ^ 2) = N3.frac (859059076308757387281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G034082F02AtanDown ^ 2)) = N3.frac (-859059076308757387281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (859059076308757387281) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G034082F02AtanH0 = N3.frac (993930819568236774565682577695828509432915493671435689889936445246452419817289160940688804426028974583174553030250213363437) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_33e09ec3bdbbb6f0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G034082F02AtanH1 = N3.frac (822004568886363028794206399179249940691242459987682407698272268119798074401172162707665747158446249) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_999d735953a3eaf9
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-859059076308757387281 : Int) * (822004568886363028794206399179249940691242459987682407698272268119798074401172162707665747158446249 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-235383495223032451846303525331062184021236567815362549867407021696914659194698991724656586824090519648168179257571586323 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G034082F02AtanDown ^ 2)) * q11EdgeS001G034082F02AtanH1) = N3.frac (-235383495223032451846303525331062184021236567815362549867407021696914659194698991724656586824090519648168179257571586323) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-235383495223032451846303525331062184021236567815362549867407021696914659194698991724656586824090519648168179257571586323 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (993930819568236774565682577695828509432915493671435689889936445246452419817289160940688804426028974583174553030250213363437 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G034082F02AtanDown ^ 2)) * q11EdgeS001G034082F02AtanH1)) = N3.frac (993930819568236774565682577695828509432915493671435689889936445246452419817289160940688804426028974583174553030250213363437) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (993930819568236774565682577695828509432915493671435689889936445246452419817289160940688804426028974583174553030250213363437 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (993930819568236774565682577695828509432915493671435689889936445246452419817289160940688804426028974583174553030250213363437 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G034082F02AtanDown ^ 2)) * q11EdgeS001G034082F02AtanH1)) = q11EdgeS001G034082F02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G034082F02AtanDown ^ 2) 0 5 q11EdgeS001G034082F02AtanH1 q11EdgeS001G034082F02AtanH0 q11EdgeS001G034082F02AtanH1_exact hBridge33
theorem q11EdgeS001G034082F02AtanP0_exact : (q11EdgeS001G034082F02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G034082F02AtanP0 := by
  have hBridge1 : q11EdgeS001G034082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G034082F02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_258384f42c6e9e7f : q11EdgeS001G034082F02AtanP1 = N3.frac (859059076308757387281) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G034082F02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G034082F02AtanP1_exact : (q11EdgeS001G034082F02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G034082F02AtanP1 := by
  have hBridge1 : q11EdgeS001G034082F02AtanP1 = N3.frac (859059076308757387281) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_258384f42c6e9e7f
  have hBridge2 : q11EdgeS001G034082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G034082F02AtanDown = N3.frac (29309709591) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (29309709591 : Int) * (29309709591 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (859059076308757387281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G034082F02AtanDown * q11EdgeS001G034082F02AtanDown) = N3.frac (859059076308757387281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G034082F02AtanDown ^ 2) = (q11EdgeS001G034082F02AtanDown * q11EdgeS001G034082F02AtanDown) := pow_two q11EdgeS001G034082F02AtanDown
  have hBridge10 : (q11EdgeS001G034082F02AtanDown ^ 2) = N3.frac (859059076308757387281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (859059076308757387281 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (859059076308757387281 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G034082F02AtanP0 * (q11EdgeS001G034082F02AtanDown ^ 2)) = N3.frac (859059076308757387281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (859059076308757387281 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (859059076308757387281 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G034082F02AtanP0 * (q11EdgeS001G034082F02AtanDown ^ 2)) = q11EdgeS001G034082F02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G034082F02AtanDown ^ 2) 0 q11EdgeS001G034082F02AtanP0 q11EdgeS001G034082F02AtanP1 q11EdgeS001G034082F02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_f8c0de0f489e156a : q11EdgeS001G034082F02AtanP2 = N3.frac (737982496588455447746911148912589420572961) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G034082F02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G034082F02AtanP2_exact : (q11EdgeS001G034082F02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G034082F02AtanP2 := by
  have hBridge1 : q11EdgeS001G034082F02AtanP2 = N3.frac (737982496588455447746911148912589420572961) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_f8c0de0f489e156a
  have hBridge2 : q11EdgeS001G034082F02AtanP1 = N3.frac (859059076308757387281) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_258384f42c6e9e7f
  have hBridge3 : q11EdgeS001G034082F02AtanDown = N3.frac (29309709591) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (29309709591 : Int) * (29309709591 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (859059076308757387281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G034082F02AtanDown * q11EdgeS001G034082F02AtanDown) = N3.frac (859059076308757387281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G034082F02AtanDown ^ 2) = (q11EdgeS001G034082F02AtanDown * q11EdgeS001G034082F02AtanDown) := pow_two q11EdgeS001G034082F02AtanDown
  have hBridge10 : (q11EdgeS001G034082F02AtanDown ^ 2) = N3.frac (859059076308757387281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (859059076308757387281 : Int) * (859059076308757387281 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (737982496588455447746911148912589420572961 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G034082F02AtanP1 * (q11EdgeS001G034082F02AtanDown ^ 2)) = N3.frac (737982496588455447746911148912589420572961) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (737982496588455447746911148912589420572961 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (737982496588455447746911148912589420572961 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G034082F02AtanP1 * (q11EdgeS001G034082F02AtanDown ^ 2)) = q11EdgeS001G034082F02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G034082F02AtanDown ^ 2) 1 q11EdgeS001G034082F02AtanP1 q11EdgeS001G034082F02AtanP2 q11EdgeS001G034082F02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_1ed05e291763f624 : q11EdgeS001G034082F02AtanP3 = N3.frac (633970561851309236714388773392554776881084300988425108393909041) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G034082F02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G034082F02AtanP3_exact : (q11EdgeS001G034082F02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G034082F02AtanP3 := by
  have hBridge1 : q11EdgeS001G034082F02AtanP3 = N3.frac (633970561851309236714388773392554776881084300988425108393909041) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_1ed05e291763f624
  have hBridge2 : q11EdgeS001G034082F02AtanP2 = N3.frac (737982496588455447746911148912589420572961) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_f8c0de0f489e156a
  have hBridge3 : q11EdgeS001G034082F02AtanDown = N3.frac (29309709591) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (29309709591 : Int) * (29309709591 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (859059076308757387281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G034082F02AtanDown * q11EdgeS001G034082F02AtanDown) = N3.frac (859059076308757387281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G034082F02AtanDown ^ 2) = (q11EdgeS001G034082F02AtanDown * q11EdgeS001G034082F02AtanDown) := pow_two q11EdgeS001G034082F02AtanDown
  have hBridge10 : (q11EdgeS001G034082F02AtanDown ^ 2) = N3.frac (859059076308757387281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (737982496588455447746911148912589420572961 : Int) * (859059076308757387281 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (633970561851309236714388773392554776881084300988425108393909041 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G034082F02AtanP2 * (q11EdgeS001G034082F02AtanDown ^ 2)) = N3.frac (633970561851309236714388773392554776881084300988425108393909041) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (633970561851309236714388773392554776881084300988425108393909041 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (633970561851309236714388773392554776881084300988425108393909041 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G034082F02AtanP2 * (q11EdgeS001G034082F02AtanDown ^ 2)) = q11EdgeS001G034082F02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G034082F02AtanDown ^ 2) 2 q11EdgeS001G034082F02AtanP2 q11EdgeS001G034082F02AtanP3 q11EdgeS001G034082F02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_da90343e59286c1e : q11EdgeS001G034082F02AtanP4 = N3.frac (544618165270929656572405945912498530398414024972701851115563687080148693673524307521) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G034082F02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G034082F02AtanP4_exact : (q11EdgeS001G034082F02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G034082F02AtanP4 := by
  have hBridge1 : q11EdgeS001G034082F02AtanP4 = N3.frac (544618165270929656572405945912498530398414024972701851115563687080148693673524307521) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_da90343e59286c1e
  have hBridge2 : q11EdgeS001G034082F02AtanP3 = N3.frac (633970561851309236714388773392554776881084300988425108393909041) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_1ed05e291763f624
  have hBridge3 : q11EdgeS001G034082F02AtanDown = N3.frac (29309709591) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (29309709591 : Int) * (29309709591 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (859059076308757387281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G034082F02AtanDown * q11EdgeS001G034082F02AtanDown) = N3.frac (859059076308757387281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G034082F02AtanDown ^ 2) = (q11EdgeS001G034082F02AtanDown * q11EdgeS001G034082F02AtanDown) := pow_two q11EdgeS001G034082F02AtanDown
  have hBridge10 : (q11EdgeS001G034082F02AtanDown ^ 2) = N3.frac (859059076308757387281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (633970561851309236714388773392554776881084300988425108393909041 : Int) * (859059076308757387281 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (544618165270929656572405945912498530398414024972701851115563687080148693673524307521 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G034082F02AtanP3 * (q11EdgeS001G034082F02AtanDown ^ 2)) = N3.frac (544618165270929656572405945912498530398414024972701851115563687080148693673524307521) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (544618165270929656572405945912498530398414024972701851115563687080148693673524307521 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (544618165270929656572405945912498530398414024972701851115563687080148693673524307521 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G034082F02AtanP3 * (q11EdgeS001G034082F02AtanDown ^ 2)) = q11EdgeS001G034082F02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G034082F02AtanDown ^ 2) 3 q11EdgeS001G034082F02AtanP3 q11EdgeS001G034082F02AtanP4 q11EdgeS001G034082F02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_51710aee191b43f1 : q11EdgeS001G034082F02AtanP5 = N3.frac (467859177998615002210912471257731634035471911847056647779504221140059373948210603582152689789428738040401) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G034082F02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G034082F02AtanP5_exact : (q11EdgeS001G034082F02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G034082F02AtanP5 := by
  have hBridge1 : q11EdgeS001G034082F02AtanP5 = N3.frac (467859177998615002210912471257731634035471911847056647779504221140059373948210603582152689789428738040401) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_51710aee191b43f1
  have hBridge2 : q11EdgeS001G034082F02AtanP4 = N3.frac (544618165270929656572405945912498530398414024972701851115563687080148693673524307521) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_da90343e59286c1e
  have hBridge3 : q11EdgeS001G034082F02AtanDown = N3.frac (29309709591) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (29309709591 : Int) * (29309709591 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (859059076308757387281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G034082F02AtanDown * q11EdgeS001G034082F02AtanDown) = N3.frac (859059076308757387281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G034082F02AtanDown ^ 2) = (q11EdgeS001G034082F02AtanDown * q11EdgeS001G034082F02AtanDown) := pow_two q11EdgeS001G034082F02AtanDown
  have hBridge10 : (q11EdgeS001G034082F02AtanDown ^ 2) = N3.frac (859059076308757387281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (544618165270929656572405945912498530398414024972701851115563687080148693673524307521 : Int) * (859059076308757387281 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (467859177998615002210912471257731634035471911847056647779504221140059373948210603582152689789428738040401 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G034082F02AtanP4 * (q11EdgeS001G034082F02AtanDown ^ 2)) = N3.frac (467859177998615002210912471257731634035471911847056647779504221140059373948210603582152689789428738040401) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (467859177998615002210912471257731634035471911847056647779504221140059373948210603582152689789428738040401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (467859177998615002210912471257731634035471911847056647779504221140059373948210603582152689789428738040401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G034082F02AtanP4 * (q11EdgeS001G034082F02AtanDown ^ 2)) = q11EdgeS001G034082F02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G034082F02AtanDown ^ 2) 4 q11EdgeS001G034082F02AtanP4 q11EdgeS001G034082F02AtanP5 q11EdgeS001G034082F02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_4a102f805134d999 : q11EdgeS001G034082F02AtanP6 = N3.frac (401918673294064710493333111394794868522998879110741099138877509389081065869803852432148443148586770209823436940367188581539681) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS001G034082F02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G034082F02AtanP6_exact : (q11EdgeS001G034082F02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G034082F02AtanP6 := by
  have hBridge1 : q11EdgeS001G034082F02AtanP6 = N3.frac (401918673294064710493333111394794868522998879110741099138877509389081065869803852432148443148586770209823436940367188581539681) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_4a102f805134d999
  have hBridge2 : q11EdgeS001G034082F02AtanP5 = N3.frac (467859177998615002210912471257731634035471911847056647779504221140059373948210603582152689789428738040401) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_51710aee191b43f1
  have hBridge3 : q11EdgeS001G034082F02AtanDown = N3.frac (29309709591) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (29309709591 : Int) * (29309709591 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (859059076308757387281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G034082F02AtanDown * q11EdgeS001G034082F02AtanDown) = N3.frac (859059076308757387281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G034082F02AtanDown ^ 2) = (q11EdgeS001G034082F02AtanDown * q11EdgeS001G034082F02AtanDown) := pow_two q11EdgeS001G034082F02AtanDown
  have hBridge10 : (q11EdgeS001G034082F02AtanDown ^ 2) = N3.frac (859059076308757387281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (467859177998615002210912471257731634035471911847056647779504221140059373948210603582152689789428738040401 : Int) * (859059076308757387281 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (401918673294064710493333111394794868522998879110741099138877509389081065869803852432148443148586770209823436940367188581539681 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G034082F02AtanP5 * (q11EdgeS001G034082F02AtanDown ^ 2)) = N3.frac (401918673294064710493333111394794868522998879110741099138877509389081065869803852432148443148586770209823436940367188581539681) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (401918673294064710493333111394794868522998879110741099138877509389081065869803852432148443148586770209823436940367188581539681 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (401918673294064710493333111394794868522998879110741099138877509389081065869803852432148443148586770209823436940367188581539681 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G034082F02AtanP5 * (q11EdgeS001G034082F02AtanDown ^ 2)) = q11EdgeS001G034082F02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G034082F02AtanDown ^ 2) 5 q11EdgeS001G034082F02AtanP5 q11EdgeS001G034082F02AtanP6 q11EdgeS001G034082F02AtanP5_exact hBridge19
def q11EdgeS001G034082F02AtanSeries : QI := ⟨((457836779572595819780177717279440888269130399017753283040838314630764518462330621421285021061162450520004954248004425496109588384892437167765414225179500367561 : Rat) / (5005 * 2 ^ 520)), ((457836779588220171283579950484461546290806430932211552464854610914203439262558059757072761227455115968645584787343005246996451338007055475357397733927123661111 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS001G034082F02AtanShifted : QI := ⟨((457836779572595819780177717279440888269130399017753283040838314630764518462330621421285021061162450520004954248004425496109588384892437167765414225179500367561 : Rat) / (5005 * 2 ^ 520)), ((457836779588220171283579950484461546290806430932211552464854610914203439262558059757072761227455115968645584787343005246996451338007055475357397733927123661111 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS001G034082F02AtanPositive : QI := ⟨((505964633743133457495119594923582557269446291488276448252897688360220233275733003961867355878843677840777770427892814246326101168011510462141621628776417464684358028688531173 : Rat) / (95462799072265625 * 2 ^ 520)), ((505964633743431468351543888707293130696272521836157082599956940249954158708611034021087609808907990523898958745060383022839015502297256512857668389022581363138162665243107611 : Rat) / (95462799072265625 * 2 ^ 520))⟩
def q11EdgeS001G034082F02AtanValue : QI := ⟨((424451514023 : Rat) / 274877906944), ((848903028047 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_620b557693476d7b : q11EdgeS001G034082F02AtanSeries.lo = N3.frac (457836779572595819780177717279440888269130399017753283040838314630764518462330621421285021061162450520004954248004425496109588384892437167765414225179500367561) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G034082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a0df059c6e85ab4e : q11EdgeS001G034082F02AtanSeries.hi = N3.frac (457836779588220171283579950484461546290806430932211552464854610914203439262558059757072761227455115968645584787343005246996451338007055475357397733927123661111) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G034082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G034082F02AtanSeries_exact : atser q11EdgeS001G034082F02AtanRatio = q11EdgeS001G034082F02AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G034082F02AtanRatio q11EdgeS001G034082F02AtanDown q11EdgeS001G034082F02AtanUp q11EdgeS001G034082F02AtanH0 q11EdgeS001G034082F02AtanP6 q11EdgeS001G034082F02AtanSeries
    q11EdgeS001G034082F02AtanDown_exact q11EdgeS001G034082F02AtanUp_exact q11EdgeS001G034082F02AtanH0_exact q11EdgeS001G034082F02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G034082F02AtanDown = N3.frac (29309709591) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G034082F02AtanUp = N3.frac (3663713699) (137438953472) := rfl
  have hBridge6 : q11EdgeS001G034082F02AtanH0 = N3.frac (993930819568236774565682577695828509432915493671435689889936445246452419817289160940688804426028974583174553030250213363437) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_33e09ec3bdbbb6f0
  have hBridge7 : q11EdgeS001G034082F02AtanP6 = N3.frac (401918673294064710493333111394794868522998879110741099138877509389081065869803852432148443148586770209823436940367188581539681) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_4a102f805134d999
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (29309709591 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29309709591 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G034082F02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (29309709591 : Int) * (993930819568236774565682577695828509432915493671435689889936445246452419817289160940688804426028974583174553030250213363437 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (29131823675089639870446691506953027543617157215954178442706771963620392847843958588043649233231904686384366424177862791748125807624267 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G034082F02AtanDown * q11EdgeS001G034082F02AtanH0) = N3.frac (29131823675089639870446691506953027543617157215954178442706771963620392847843958588043649233231904686384366424177862791748125807624267) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (29309709591 : Int) * (401918673294064710493333111394794868522998879110741099138877509389081065869803852432148443148586770209823436940367188581539681 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (11780119593449044008521083836605890545426124251154337944548639977915341867000692730919289900887851896914575072107663882230059273752780471 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G034082F02AtanDown * q11EdgeS001G034082F02AtanP6) = N3.frac (11780119593449044008521083836605890545426124251154337944548639977915341867000692730919289900887851896914575072107663882230059273752780471) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11780119593449044008521083836605890545426124251154337944548639977915341867000692730919289900887851896914575072107663882230059273752780471 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (11780119593449044008521083836605890545426124251154337944548639977915341867000692730919289900887851896914575072107663882230059273752780471 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G034082F02AtanDown * q11EdgeS001G034082F02AtanP6) / (13 : Rat)) = N3.frac (11780119593449044008521083836605890545426124251154337944548639977915341867000692730919289900887851896914575072107663882230059273752780471) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((29131823675089639870446691506953027543617157215954178442706771963620392847843958588043649233231904686384366424177862791748125807624267 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (11780119593449044008521083836605890545426124251154337944548639977915341867000692730919289900887851896914575072107663882230059273752780471 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (457836779572595819780177717279440888269130399017753283040838314630764518462330621421285021061162450520004954248004425496109588384892437167765414225179500367561 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G034082F02AtanDown * q11EdgeS001G034082F02AtanH0) - ((q11EdgeS001G034082F02AtanDown * q11EdgeS001G034082F02AtanP6) / (13 : Rat))) = N3.frac (457836779572595819780177717279440888269130399017753283040838314630764518462330621421285021061162450520004954248004425496109588384892437167765414225179500367561) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((29131823675089639870446691506953027543617157215954178442706771963620392847843958588043649233231904686384366424177862791748125807624267 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (11780119593449044008521083836605890545426124251154337944548639977915341867000692730919289900887851896914575072107663882230059273752780471 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (457836779572595819789248409366396652155691633571939818760816430304153358679633074204279834298752983922812807471688071456733811190415338357082559865969141330231 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G034082F02AtanDown * q11EdgeS001G034082F02AtanH0) + ((q11EdgeS001G034082F02AtanDown * q11EdgeS001G034082F02AtanP6) / (13 : Rat))) = N3.frac (457836779572595819789248409366396652155691633571939818760816430304153358679633074204279834298752983922812807471688071456733811190415338357082559865969141330231) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((3663713699 : Int) * 1099511627776 - (29309709591 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS001G034082F02AtanUp - q11EdgeS001G034082F02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((457836779572595819789248409366396652155691633571939818760816430304153358679633074204279834298752983922812807471688071456733811190415338357082559865969141330231 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (457836779588220171283579950484461546290806430932211552464854610914203439262558059757072761227455115968645584787343005246996451338007055475357397733927123661111 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G034082F02AtanDown * q11EdgeS001G034082F02AtanH0) + ((q11EdgeS001G034082F02AtanDown * q11EdgeS001G034082F02AtanP6) / (13 : Rat))) + (q11EdgeS001G034082F02AtanUp - q11EdgeS001G034082F02AtanDown)) = N3.frac (457836779588220171283579950484461546290806430932211552464854610914203439262558059757072761227455115968645584787343005246996451338007055475357397733927123661111) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G034082F02AtanSeries.lo = N3.frac (457836779572595819780177717279440888269130399017753283040838314630764518462330621421285021061162450520004954248004425496109588384892437167765414225179500367561) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_620b557693476d7b
  have hBridge52 : q11EdgeS001G034082F02AtanSeries.hi = N3.frac (457836779588220171283579950484461546290806430932211552464854610914203439262558059757072761227455115968645584787343005246996451338007055475357397733927123661111) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a0df059c6e85ab4e
  have hInt53 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (457836779572595819780177717279440888269130399017753283040838314630764518462330621421285021061162450520004954248004425496109588384892437167765414225179500367561 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (457836779572595819780177717279440888269130399017753283040838314630764518462330621421285021061162450520004954248004425496109588384892437167765414225179500367561 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G034082F02AtanDown * q11EdgeS001G034082F02AtanH0) - ((q11EdgeS001G034082F02AtanDown * q11EdgeS001G034082F02AtanP6) / (13 : Rat))) = q11EdgeS001G034082F02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (457836779588220171283579950484461546290806430932211552464854610914203439262558059757072761227455115968645584787343005246996451338007055475357397733927123661111 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (457836779588220171283579950484461546290806430932211552464854610914203439262558059757072761227455115968645584787343005246996451338007055475357397733927123661111 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G034082F02AtanDown * q11EdgeS001G034082F02AtanH0) + ((q11EdgeS001G034082F02AtanDown * q11EdgeS001G034082F02AtanP6) / (13 : Rat))) + (q11EdgeS001G034082F02AtanUp - q11EdgeS001G034082F02AtanDown)) = q11EdgeS001G034082F02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_4597eb3a29b6bcb0 : q11EdgeS001G034082F02AtanShifted.lo = N3.frac (457836779572595819780177717279440888269130399017753283040838314630764518462330621421285021061162450520004954248004425496109588384892437167765414225179500367561) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G034082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_5981b20afbe9041b : q11EdgeS001G034082F02AtanShifted.hi = N3.frac (457836779588220171283579950484461546290806430932211552464854610914203439262558059757072761227455115968645584787343005246996451338007055475357397733927123661111) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G034082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G034082F02AtanShifted_exact : atanS q11EdgeS001G034082F02AtanReduced = q11EdgeS001G034082F02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G034082F02AtanReduced q11EdgeS001G034082F02AtanRatio q11EdgeS001G034082F02AtanIndex q11EdgeS001G034082F02AtanSeries q11EdgeS001G034082F02AtanShifted
    q11EdgeS001G034082F02AtanIndex_exact q11EdgeS001G034082F02AtanRatio_exact q11EdgeS001G034082F02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G034082F02AtanSeries.lo = N3.frac (457836779572595819780177717279440888269130399017753283040838314630764518462330621421285021061162450520004954248004425496109588384892437167765414225179500367561) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_620b557693476d7b
  have hBridge5 : q11EdgeS001G034082F02AtanSeries.hi = N3.frac (457836779588220171283579950484461546290806430932211552464854610914203439262558059757072761227455115968645584787343005246996451338007055475357397733927123661111) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a0df059c6e85ab4e
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (457836779572595819780177717279440888269130399017753283040838314630764518462330621421285021061162450520004954248004425496109588384892437167765414225179500367561 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (457836779572595819780177717279440888269130399017753283040838314630764518462330621421285021061162450520004954248004425496109588384892437167765414225179500367561 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G034082F02AtanSeries.lo) = N3.frac (457836779572595819780177717279440888269130399017753283040838314630764518462330621421285021061162450520004954248004425496109588384892437167765414225179500367561) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (457836779588220171283579950484461546290806430932211552464854610914203439262558059757072761227455115968645584787343005246996451338007055475357397733927123661111 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (457836779588220171283579950484461546290806430932211552464854610914203439262558059757072761227455115968645584787343005246996451338007055475357397733927123661111 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G034082F02AtanSeries.hi) = N3.frac (457836779588220171283579950484461546290806430932211552464854610914203439262558059757072761227455115968645584787343005246996451338007055475357397733927123661111) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G034082F02AtanShifted.lo = N3.frac (457836779572595819780177717279440888269130399017753283040838314630764518462330621421285021061162450520004954248004425496109588384892437167765414225179500367561) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4597eb3a29b6bcb0
  have hBridge17 : q11EdgeS001G034082F02AtanShifted.hi = N3.frac (457836779588220171283579950484461546290806430932211552464854610914203439262558059757072761227455115968645584787343005246996451338007055475357397733927123661111) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5981b20afbe9041b
  have hInt18 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (457836779572595819780177717279440888269130399017753283040838314630764518462330621421285021061162450520004954248004425496109588384892437167765414225179500367561 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (457836779572595819780177717279440888269130399017753283040838314630764518462330621421285021061162450520004954248004425496109588384892437167765414225179500367561 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G034082F02AtanSeries.lo) = q11EdgeS001G034082F02AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (457836779588220171283579950484461546290806430932211552464854610914203439262558059757072761227455115968645584787343005246996451338007055475357397733927123661111 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (457836779588220171283579950484461546290806430932211552464854610914203439262558059757072761227455115968645584787343005246996451338007055475357397733927123661111 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G034082F02AtanSeries.hi) = q11EdgeS001G034082F02AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G034082F02AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_4f39fb7f7e5c4945 : q11EdgeS001G034082F02AtanPositive.lo = N3.frac (505964633743133457495119594923582557269446291488276448252897688360220233275733003961867355878843677840777770427892814246326101168011510462141621628776417464684358028688531173) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G034082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_55a62ab58f99a905 : q11EdgeS001G034082F02AtanPositive.hi = N3.frac (505964633743431468351543888707293130696272521836157082599956940249954158708611034021087609808907990523898958745060383022839015502297256512857668389022581363138162665243107611) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G034082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G034082F02AtanPositive_exact : atanP q11EdgeS001G034082F02AtanMagnitude = q11EdgeS001G034082F02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G034082F02AtanMagnitude q11EdgeS001G034082F02AtanReduced q11EdgeS001G034082F02AtanShifted q11EdgeS001G034082F02AtanPositive
    q11EdgeS001G034082F02AtanReduced_exact q11EdgeS001G034082F02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G034082F02AtanMagnitude = N3.frac (982817798178046468429) (26198999190000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (26198999190000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26198999189999999999 rfl
  have hInt7 : (1 : Int) * 26198999190000000000 < (982817798178046468429 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 956618798988046468428 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G034082F02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G034082F02AtanShifted.lo = N3.frac (457836779572595819780177717279440888269130399017753283040838314630764518462330621421285021061162450520004954248004425496109588384892437167765414225179500367561) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4597eb3a29b6bcb0
  have hBridge24 : q11EdgeS001G034082F02AtanShifted.hi = N3.frac (457836779588220171283579950484461546290806430932211552464854610914203439262558059757072761227455115968645584787343005246996451338007055475357397733927123661111) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5981b20afbe9041b
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (457836779588220171283579950484461546290806430932211552464854610914203439262558059757072761227455115968645584787343005246996451338007055475357397733927123661111 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (505964633743133457495119594923582557269446291488276448252897688360220233275733003961867355878843677840777770427892814246326101168011510462141621628776417464684358028688531173 : Int) * 100000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G034082F02AtanShifted.hi) = N3.frac (505964633743133457495119594923582557269446291488276448252897688360220233275733003961867355878843677840777770427892814246326101168011510462141621628776417464684358028688531173) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (457836779572595819780177717279440888269130399017753283040838314630764518462330621421285021061162450520004954248004425496109588384892437167765414225179500367561 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (505964633743431468351543888707293130696272521836157082599956940249954158708611034021087609808907990523898958745060383022839015502297256512857668389022581363138162665243107611 : Int) * 200000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G034082F02AtanShifted.lo) = N3.frac (505964633743431468351543888707293130696272521836157082599956940249954158708611034021087609808907990523898958745060383022839015502297256512857668389022581363138162665243107611) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G034082F02AtanPositive.lo = N3.frac (505964633743133457495119594923582557269446291488276448252897688360220233275733003961867355878843677840777770427892814246326101168011510462141621628776417464684358028688531173) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4f39fb7f7e5c4945
  have hBridge46 : q11EdgeS001G034082F02AtanPositive.hi = N3.frac (505964633743431468351543888707293130696272521836157082599956940249954158708611034021087609808907990523898958745060383022839015502297256512857668389022581363138162665243107611) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_55a62ab58f99a905
  have hInt47 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (505964633743133457495119594923582557269446291488276448252897688360220233275733003961867355878843677840777770427892814246326101168011510462141621628776417464684358028688531173 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (505964633743133457495119594923582557269446291488276448252897688360220233275733003961867355878843677840777770427892814246326101168011510462141621628776417464684358028688531173 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G034082F02AtanShifted.hi) = q11EdgeS001G034082F02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (505964633743431468351543888707293130696272521836157082599956940249954158708611034021087609808907990523898958745060383022839015502297256512857668389022581363138162665243107611 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (505964633743431468351543888707293130696272521836157082599956940249954158708611034021087609808907990523898958745060383022839015502297256512857668389022581363138162665243107611 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G034082F02AtanShifted.lo) = q11EdgeS001G034082F02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G034082F02AtanValue_exact : atanI q11EdgeS001G034082F02AtanArgument = q11EdgeS001G034082F02AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G034082F02AtanArgument q11EdgeS001G034082F02AtanMagnitude q11EdgeS001G034082F02AtanPositive q11EdgeS001G034082F02AtanValue
    q11EdgeS001G034082F02AtanMagnitude_exact q11EdgeS001G034082F02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G034082F02AtanArgument = N3.frac (982817798178046468429) (26198999190000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (26198999190000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26198999189999999999 rfl
  have hInt7 : (0 : Int) * 26198999190000000000 ≤ (982817798178046468429 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 982817798178046468429 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G034082F02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G034082F02AtanPositive.lo = N3.frac (505964633743133457495119594923582557269446291488276448252897688360220233275733003961867355878843677840777770427892814246326101168011510462141621628776417464684358028688531173) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4f39fb7f7e5c4945
  have hBridge10 : q11EdgeS001G034082F02AtanPositive.hi = N3.frac (505964633743431468351543888707293130696272521836157082599956940249954158708611034021087609808907990523898958745060383022839015502297256512857668389022581363138162665243107611) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_55a62ab58f99a905
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1697806056092 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) ≤ (505964633743133457495119594923582557269446291488276448252897688360220233275733003961867355878843677840777770427892814246326101168011510462141621628776417464684358028688531173 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 121947224078521139111284276579450627297673046659347102253060980595759120238078967070104040108643829053309011333855009688589963342481997999088121969026430968901416527748661248 rfl
  have hInt13 : (505964633743133457495119594923582557269446291488276448252897688360220233275733003961867355878843677840777770427892814246326101168011510462141621628776417464684358028688531173 : Int) * 1099511627776 < ((1697806056092 : Int)+1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 205719175771882662077036012072992047839212822149563683174216485350663872782028955873711296133179177077494745747313753419432684037761129845550063642670106631098583472251338751 rfl
  have hBridge14 : (rdn q11EdgeS001G034082F02AtanPositive.lo) = N3.frac (1697806056092) 1099511627776 := root129_rdn_cert (1697806056092 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1697806056094 : Int)-1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) < (505964633743431468351543888707293130696272521836157082599956940249954158708611034021087609808907990523898958745060383022839015502297256512857668389022581363138162665243107611 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 121947226070112422961814649719086907452954200533009280827935930883264386099490120079362406452040669806852965472833443356731362499602893876440810805958598847319828135344603135 rfl
  have hInt17 : (505964633743431468351543888707293130696272521836157082599956940249954158708611034021087609808907990523898958745060383022839015502297256512857668389022581363138162665243107611 : Int) * 1099511627776 ≤ (1697806056094 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 205719173780291378226505638933355767683931668275901504599341535063158606920617802864452929789782336323950791608335319751291284880640233968197374805737938752680171864655396864 rfl
  have hBridge18 : (rup q11EdgeS001G034082F02AtanPositive.hi) = N3.frac (1697806056094) 1099511627776 := root129_rup_cert (1697806056094 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G034082F02AtanValue.lo = N3.frac (424451514023) (274877906944) := rfl
  have hBridge20 : q11EdgeS001G034082F02AtanValue.hi = N3.frac (848903028047) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1697806056092 : Int) * 274877906944 = (424451514023 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G034082F02AtanPositive.lo) = q11EdgeS001G034082F02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1697806056094 : Int) * 549755813888 = (848903028047 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G034082F02AtanPositive.hi) = q11EdgeS001G034082F02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G034082F02 : EV := ⟨⟨((848693125091 : Rat) / 274877906944), ((3394772500483 : Rat) / 1099511627776)⟩, ⟨((1747338060663 : Rat) / 1099511627776), ((1747338060687 : Rat) / 1099511627776)⟩, ⟨((424451514023 : Rat) / 274877906944), ((848903028047 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS001G034082F02AtU_exact : edge q11EdgeS001G034082F02U q11EdgeS001G034082Y = q11EdgeS001G034082F02 := by
  refine q11Edge082_exact q11EdgeS001G034082F02U q11EdgeS001G034082Y q11EdgeS001G034082F02LogArgument q11EdgeS001G034082F02AtanArgument q11EdgeS001G034082F02LogValue q11EdgeS001G034082F02AtanValue q11EdgeS001G034082F02
    q11EdgeS001G034082F02LogArgument_exact q11EdgeS001G034082F02AtanArgument_exact q11EdgeS001G034082F02LogValue_exact q11EdgeS001G034082F02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G034082F02U = N3.frac (982817798178046468429) (200654437900266605000) := rfl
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
  have hInt18 : (0 : Int) * 200654437900266605000 ≤ (982817798178046468429 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 982817798178046468429 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G034082F02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (40130887580053321 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40130887580053320 rfl
  have hInt22 : (0 : Int) * 40130887580053321 ≤ (5239799838000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5239799838000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G034082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G034082F02LogValue.lo = N3.frac (1747338060663) (549755813888) := rfl
  have hBridge25 : q11EdgeS001G034082F02LogValue.hi = N3.frac (1747338060687) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1747338060663 : Int) * (1099511627776 : Int) = (1747338060663 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G034082F02LogValue.lo) = N3.frac (1747338060663) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1747338060687 : Int) * (1099511627776 : Int) = (1747338060687 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G034082F02LogValue.hi) = N3.frac (1747338060687) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G034082F02AtanValue.lo = N3.frac (424451514023) (274877906944) := rfl
  have hBridge37 : q11EdgeS001G034082F02AtanValue.hi = N3.frac (848903028047) (549755813888) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1747338060663 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (647826432887 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G034082F02LogValue.lo) - (1 : Rat)) = N3.frac (647826432887) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (200654437900266605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (220621887636200442407923220480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (982817798178046468429 : Int) * (647826432887 : Int) * (220621887636200442407923220480000 : Int) = (636695348371539331356486932824523 : Int) * 200654437900266605000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS001G034082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G034082F02LogValue.lo) - (1 : Rat))) = N3.frac (636695348371539331356486932824523) (220621887636200442407923220480000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (40130887580053321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (86180424857890797815595008 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (5239799838000000 : Int) * (424451514023 : Int) * (86180424857890797815595008 : Int) = (17375320112629454127140625 : Int) * 40130887580053321 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS001G034082Y * q11EdgeS001G034082F02AtanValue.lo) = N3.frac (17375320112629454127140625) (86180424857890797815595008) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (220621887636200442407923220480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (86180424857890797815595008 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (220621887636200442407923220480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((636695348371539331356486932824523 : Int) * 86180424857890797815595008 + (17375320112629454127140625 : Int) * 220621887636200442407923220480000) * (220621887636200442407923220480000 : Int) = (681176167859870733921966932824523 : Int) * 220621887636200442407923220480000 * 86180424857890797815595008 := rfl
  have hBridge57 : ((q11EdgeS001G034082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G034082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS001G034082Y * q11EdgeS001G034082F02AtanValue.lo)) = N3.frac (681176167859870733921966932824523) (220621887636200442407923220480000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1747338060687 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (647826432911 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G034082F02LogValue.hi) - (1 : Rat)) = N3.frac (647826432911) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (200654437900266605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (220621887636200442407923220480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (982817798178046468429 : Int) * (647826432911 : Int) * (220621887636200442407923220480000 : Int) = (636695348395126958512760048066819 : Int) * 200654437900266605000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS001G034082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G034082F02LogValue.hi) - (1 : Rat))) = N3.frac (636695348395126958512760048066819) (220621887636200442407923220480000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (40130887580053321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (172360849715781595631190016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (5239799838000000 : Int) * (848903028047 : Int) * (172360849715781595631190016 : Int) = (34750640225299844190515625 : Int) * 40130887580053321 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS001G034082Y * q11EdgeS001G034082F02AtanValue.hi) = N3.frac (34750640225299844190515625) (172360849715781595631190016) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (220621887636200442407923220480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (172360849715781595631190016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (220621887636200442407923220480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((636695348395126958512760048066819 : Int) * 172360849715781595631190016 + (34750640225299844190515625 : Int) * 220621887636200442407923220480000) * (220621887636200442407923220480000 : Int) = (681176167883510759076620048066819 : Int) * 220621887636200442407923220480000 * 172360849715781595631190016 := rfl
  have hBridge77 : ((q11EdgeS001G034082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G034082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS001G034082Y * q11EdgeS001G034082F02AtanValue.hi)) = N3.frac (681176167883510759076620048066819) (220621887636200442407923220480000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (220621887636200442407923220480000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (3394772500364 : Int) * 220621887636200442407923220480000 ≤ (681176167859870733921966932824523 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 54651449657150840112476846030848 rfl
  have hInt80 : (681176167859870733921966932824523 : Int) * 1099511627776 < ((3394772500364 : Int)+1) * 220621887636200442407923220480000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 165970437979049602295446374449151 rfl
  have hBridge81 : (rdn ((q11EdgeS001G034082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G034082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS001G034082Y * q11EdgeS001G034082F02AtanValue.lo))) = N3.frac (3394772500364) 1099511627776 := root129_rdn_cert (3394772500364 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (220621887636200442407923220480000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((3394772500483 : Int)-1) * 220621887636200442407923220480000 < (681176167883510759076620048066819 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13751247043731516663728433004543 rfl
  have hInt84 : (681176167883510759076620048066819 : Int) * 1099511627776 ≤ (3394772500483 : Int) * 220621887636200442407923220480000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 206870640592468925744194787475456 rfl
  have hBridge85 : (rup ((q11EdgeS001G034082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G034082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS001G034082Y * q11EdgeS001G034082F02AtanValue.hi))) = N3.frac (3394772500483) 1099511627776 := root129_rup_cert (3394772500483 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G034082F02.g.lo = N3.frac (848693125091) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (3394772500364 : Int) * 274877906944 = (848693125091 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G034082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G034082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS001G034082Y * q11EdgeS001G034082F02AtanValue.lo))) = q11EdgeS001G034082F02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G034082F02.g.hi = N3.frac (3394772500483) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3394772500483 : Int) * 1099511627776 = (3394772500483 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G034082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G034082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS001G034082Y * q11EdgeS001G034082F02AtanValue.hi))) = q11EdgeS001G034082F02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G034082F02.l.lo = N3.frac (1747338060663) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1747338060663 : Int) * 1099511627776 = (1747338060663 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G034082F02LogValue.lo) = q11EdgeS001G034082F02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G034082F02.l.hi = N3.frac (1747338060687) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1747338060687 : Int) * 1099511627776 = (1747338060687 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G034082F02LogValue.hi) = q11EdgeS001G034082F02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G034082F02.a.lo = N3.frac (424451514023) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (424451514023 : Int) * 274877906944 = (424451514023 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS001G034082F02AtanValue.lo = q11EdgeS001G034082F02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G034082F02.a.hi = N3.frac (848903028047) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (848903028047 : Int) * 549755813888 = (848903028047 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS001G034082F02AtanValue.hi = q11EdgeS001G034082F02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G034082F02_exact : edge (q11EdgeS001G034082X + frequencyEdge 2) q11EdgeS001G034082Y = q11EdgeS001G034082F02 := by
  rw [q11EdgeS001G034082F02U_exact]
  exact q11EdgeS001G034082F02AtU_exact

end Li2Lean.P0.Q11Data
end
