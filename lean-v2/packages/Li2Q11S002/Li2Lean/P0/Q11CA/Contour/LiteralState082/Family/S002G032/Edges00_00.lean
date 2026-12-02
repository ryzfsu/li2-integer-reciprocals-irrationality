/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S002G032.Coordinates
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
def q11EdgeS002G032082P00U : Rat := ((10767027601300985134791 : Rat) / 5037412290602236045000)
def q11EdgeS002G032082P00LogArgument : Rat := ((116909852332913175926583896784147156438613681 : Rat) / 25375522585510466609490674353897242025000000)
def q11EdgeS002G032082P00AtanArgument : Rat := ((10767027601300985134791 : Rat) / 990438774350000000000)
theorem q11EdgeS002G032082P00U_exact : q11EdgeS002G032082X - pinnedEdge 0 = q11EdgeS002G032082P00U := by
  have hBridge1 : q11EdgeS002G032082X = N3.frac (12026380673951544146041) (5037412290602236045000) := rfl
  have hBridge2 : pinnedEdge 0 = N3.frac (8) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5037412290602236045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5037412290602236045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12026380673951544146041 : Int) * 32 - (8 : Int) * 5037412290602236045000) * (5037412290602236045000 : Int) = (10767027601300985134791 : Int) * 5037412290602236045000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G032082X - pinnedEdge 0) = N3.frac (10767027601300985134791) (5037412290602236045000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G032082P00U = N3.frac (10767027601300985134791) (5037412290602236045000) := rfl
  have hInt9 : (5037412290602236045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5037412290602236045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (10767027601300985134791 : Int) * 5037412290602236045000 = (10767027601300985134791 : Int) * 5037412290602236045000 := rfl
  have hBridge12 : (q11EdgeS002G032082X - pinnedEdge 0) = q11EdgeS002G032082P00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G032082P00LogArgument_exact : q11EdgeS002G032082P00U ^ 2 + q11EdgeS002G032082Y ^ 2 = q11EdgeS002G032082P00LogArgument := by
  have hBridge1 : q11EdgeS002G032082P00U = N3.frac (10767027601300985134791) (5037412290602236045000) := rfl
  have hInt2 : (5037412290602236045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5037412290602236045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25375522585510466609490674353897242025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (10767027601300985134791 : Int) * (10767027601300985134791 : Int) * (25375522585510466609490674353897242025000000 : Int) = (115928883367177245708661396784147156438613681 : Int) * 5037412290602236045000 * 5037412290602236045000 := rfl
  have hBridge6 : (q11EdgeS002G032082P00U * q11EdgeS002G032082P00U) = N3.frac (115928883367177245708661396784147156438613681) (25375522585510466609490674353897242025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G032082P00U ^ 2) = (q11EdgeS002G032082P00U * q11EdgeS002G032082P00U) := pow_two q11EdgeS002G032082P00U
  have hBridge8 : (q11EdgeS002G032082P00U ^ 2) = N3.frac (115928883367177245708661396784147156438613681) (25375522585510466609490674353897242025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G032082Y = N3.frac (198087754870000000) (1007482458120447209) := rfl
  have hInt10 : (1007482458120447209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1007482458120447209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1015020903420418664379626974155889681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (198087754870000000 : Int) * (198087754870000000 : Int) * (1015020903420418664379626974155889681 : Int) = (39238758629437208716900000000000000 : Int) * 1007482458120447209 * 1007482458120447209 := rfl
  have hBridge14 : (q11EdgeS002G032082Y * q11EdgeS002G032082Y) = N3.frac (39238758629437208716900000000000000) (1015020903420418664379626974155889681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G032082Y ^ 2) = (q11EdgeS002G032082Y * q11EdgeS002G032082Y) := pow_two q11EdgeS002G032082Y
  have hBridge16 : (q11EdgeS002G032082Y ^ 2) = N3.frac (39238758629437208716900000000000000) (1015020903420418664379626974155889681) := hBridge15.trans hBridge14
  have hInt17 : (25375522585510466609490674353897242025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1015020903420418664379626974155889681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25375522585510466609490674353897242025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((115928883367177245708661396784147156438613681 : Int) * 1015020903420418664379626974155889681 + (39238758629437208716900000000000000 : Int) * 25375522585510466609490674353897242025000000) * (25375522585510466609490674353897242025000000 : Int) = (116909852332913175926583896784147156438613681 : Int) * 25375522585510466609490674353897242025000000 * 1015020903420418664379626974155889681 := rfl
  have hBridge21 : ((q11EdgeS002G032082P00U ^ 2) + (q11EdgeS002G032082Y ^ 2)) = N3.frac (116909852332913175926583896784147156438613681) (25375522585510466609490674353897242025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G032082P00LogArgument = N3.frac (116909852332913175926583896784147156438613681) (25375522585510466609490674353897242025000000) := rfl
  have hInt23 : (25375522585510466609490674353897242025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25375522585510466609490674353897242025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (116909852332913175926583896784147156438613681 : Int) * 25375522585510466609490674353897242025000000 = (116909852332913175926583896784147156438613681 : Int) * 25375522585510466609490674353897242025000000 := rfl
  have hBridge26 : ((q11EdgeS002G032082P00U ^ 2) + (q11EdgeS002G032082Y ^ 2)) = q11EdgeS002G032082P00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G032082P00AtanArgument_exact : q11EdgeS002G032082P00U / q11EdgeS002G032082Y = q11EdgeS002G032082P00AtanArgument := by
  have hBridge1 : q11EdgeS002G032082P00U = N3.frac (10767027601300985134791) (5037412290602236045000) := rfl
  have hBridge2 : q11EdgeS002G032082Y = N3.frac (198087754870000000) (1007482458120447209) := rfl
  have hInt3 : (5037412290602236045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1007482458120447209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (990438774350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (198087754870000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (10767027601300985134791 : Int) * 1007482458120447209 * (990438774350000000000 : Int) = (10767027601300985134791 : Int) * 5037412290602236045000 * (198087754870000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G032082P00U / q11EdgeS002G032082Y) = N3.frac (10767027601300985134791) (990438774350000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G032082P00AtanArgument = N3.frac (10767027601300985134791) (990438774350000000000) := rfl
  have hInt10 : (990438774350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (990438774350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (10767027601300985134791 : Int) * 990438774350000000000 = (10767027601300985134791 : Int) * 990438774350000000000 := rfl
  have hBridge13 : (q11EdgeS002G032082P00U / q11EdgeS002G032082Y) = q11EdgeS002G032082P00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G032082P00LogK : Int := 2
def q11EdgeS002G032082P00LogDown : Rat := ((633207363555 : Rat) / 549755813888)
def q11EdgeS002G032082P00LogUp : Rat := ((1266414727111 : Rat) / 1099511627776)
def q11EdgeS002G032082P00LogY : Rat := ((83451549667 : Rat) / 1182963177443)
theorem q11EdgeS002G032082P00LogK_exact : logRed q11EdgeS002G032082P00LogArgument = q11EdgeS002G032082P00LogK := by
  have hBridge1 : q11EdgeS002G032082P00LogArgument = N3.frac (116909852332913175926583896784147156438613681) (25375522585510466609490674353897242025000000) := rfl
  have hInt2 : (25375522585510466609490674353897242025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-11274505966359540344386365104221972083543279 : Int) * 116909852332913175926583896784147156438613681 + (51943790446557491384206073531847717311983645 : Int) * 25375522585510466609490674353897242025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G032082P00LogArgument.num = (116909852332913175926583896784147156438613681 : Int) ∧ q11EdgeS002G032082P00LogArgument.den = (25375522585510466609490674353897242025000000 : Nat) := N3.canonical hInt2 (-11274505966359540344386365104221972083543279) (51943790446557491384206073531847717311983645) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 146 ≤ 116909852332913175926583896784147156438613681 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (116909852332913175926583896784147156438613681 : Nat) < 2 ^ (146 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 116909852332913175926583896784147156438613681 = 146 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25375522585510466609490674353897242025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25375522585510466609490674353897242025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25375522585510466609490674353897242025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (25375522585510466609490674353897242025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (101502090342041866437962697415588968100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (116909852332913175926583896784147156438613681 : Int) * 1 * (101502090342041866437962697415588968100000000 : Int) = (116909852332913175926583896784147156438613681 : Int) * 25375522585510466609490674353897242025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS002G032082P00LogArgument / pow2z (2 : Int)) = N3.frac (116909852332913175926583896784147156438613681) (101502090342041866437962697415588968100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (101502090342041866437962697415588968100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 101502090342041866437962697415588968099999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (116909852332913175926583896784147156438613681 : Int) * 3 ≤ (4 : Int) * 101502090342041866437962697415588968100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 55278804369427937972099099309914403084158957 rfl
  have hBridge42 : (q11EdgeS002G032082P00LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (101502090342041866437962697415588968100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 101502090342041866437962697415588968099999999 rfl
  have hInt45 : (2 : Int) * 101502090342041866437962697415588968100000000 ≤ (116909852332913175926583896784147156438613681 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 147725376314655794903826295521263533115841043 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G032082P00LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (146 : Int) - 144 = 2 := rfl
  have he : (Nat.log2 q11EdgeS002G032082P00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G032082P00LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 116909852332913175926583896784147156438613681 : Int) - (Nat.log2 25375522585510466609490674353897242025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G032082P00LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS002G032082P00LogDown_exact : rdn (q11EdgeS002G032082P00LogArgument / pow2z q11EdgeS002G032082P00LogK) = q11EdgeS002G032082P00LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G032082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G032082P00LogK]
  have hBridge8 : pow2z q11EdgeS002G032082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G032082P00LogArgument = N3.frac (116909852332913175926583896784147156438613681) (25375522585510466609490674353897242025000000) := rfl
  have hInt10 : (25375522585510466609490674353897242025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (101502090342041866437962697415588968100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (116909852332913175926583896784147156438613681 : Int) * 1 * (101502090342041866437962697415588968100000000 : Int) = (116909852332913175926583896784147156438613681 : Int) * 25375522585510466609490674353897242025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G032082P00LogArgument / pow2z q11EdgeS002G032082P00LogK) = N3.frac (116909852332913175926583896784147156438613681) (101502090342041866437962697415588968100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (101502090342041866437962697415588968100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1266414727110 : Int) * 101502090342041866437962697415588968100000000 ≤ (116909852332913175926583896784147156438613681 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1640277888520232244206391453852226133203456 rfl
  have hInt18 : (116909852332913175926583896784147156438613681 : Int) * 1099511627776 < ((1266414727110 : Int)+1) * 101502090342041866437962697415588968100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 99861812453521634193756305961736741966796543 rfl
  have hBridge19 : (rdn (q11EdgeS002G032082P00LogArgument / pow2z q11EdgeS002G032082P00LogK)) = N3.frac (1266414727110) 1099511627776 := root129_rdn_cert (1266414727110 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G032082P00LogDown = N3.frac (633207363555) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1266414727110 : Int) * 549755813888 = (633207363555 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G032082P00LogArgument / pow2z q11EdgeS002G032082P00LogK)) = q11EdgeS002G032082P00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G032082P00LogUp_exact : rup (q11EdgeS002G032082P00LogArgument / pow2z q11EdgeS002G032082P00LogK) = q11EdgeS002G032082P00LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G032082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G032082P00LogK]
  have hBridge8 : pow2z q11EdgeS002G032082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G032082P00LogArgument = N3.frac (116909852332913175926583896784147156438613681) (25375522585510466609490674353897242025000000) := rfl
  have hInt10 : (25375522585510466609490674353897242025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (101502090342041866437962697415588968100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (116909852332913175926583896784147156438613681 : Int) * 1 * (101502090342041866437962697415588968100000000 : Int) = (116909852332913175926583896784147156438613681 : Int) * 25375522585510466609490674353897242025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G032082P00LogArgument / pow2z q11EdgeS002G032082P00LogK) = N3.frac (116909852332913175926583896784147156438613681) (101502090342041866437962697415588968100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (101502090342041866437962697415588968100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1266414727111 : Int)-1) * 101502090342041866437962697415588968100000000 < (116909852332913175926583896784147156438613681 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1640277888520232244206391453852226133203455 rfl
  have hInt18 : (116909852332913175926583896784147156438613681 : Int) * 1099511627776 ≤ (1266414727111 : Int) * 101502090342041866437962697415588968100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 99861812453521634193756305961736741966796544 rfl
  have hBridge19 : (rup (q11EdgeS002G032082P00LogArgument / pow2z q11EdgeS002G032082P00LogK)) = N3.frac (1266414727111) 1099511627776 := root129_rup_cert (1266414727111 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G032082P00LogUp = N3.frac (1266414727111) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1266414727111 : Int) * 1099511627776 = (1266414727111 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G032082P00LogArgument / pow2z q11EdgeS002G032082P00LogK)) = q11EdgeS002G032082P00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G032082P00LogY_exact : logCoordinate q11EdgeS002G032082P00LogDown = q11EdgeS002G032082P00LogY := by
  have hBridge1 : q11EdgeS002G032082P00LogDown = N3.frac (633207363555) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((633207363555 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (83451549667 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS002G032082P00LogDown - (1 : Rat)) = N3.frac (83451549667) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((633207363555 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1182963177443 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS002G032082P00LogDown + (1 : Rat)) = N3.frac (1182963177443) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1182963177443 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1182963177443 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (83451549667 : Int) * 549755813888 * (1182963177443 : Int) = (83451549667 : Int) * 549755813888 * (1182963177443 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G032082P00LogDown - (1 : Rat)) / (q11EdgeS002G032082P00LogDown + (1 : Rat))) = N3.frac (83451549667) (1182963177443) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G032082P00LogDown = ((q11EdgeS002G032082P00LogDown - (1 : Rat)) / (q11EdgeS002G032082P00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G032082P00LogDown = N3.frac (83451549667) (1182963177443) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G032082P00LogY = N3.frac (83451549667) (1182963177443) := rfl
  have hInt23 : (1182963177443 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1182963177443 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (83451549667 : Int) * 1182963177443 = (83451549667 : Int) * 1182963177443 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G032082P00LogDown = q11EdgeS002G032082P00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G032082P00LogH0 : Rat := ((18626767220536409517475625387140661126534170237830555565401541694612352322032878287759347934071848226155963903662462444505932 : Rat) / 18595827238635951673502261247046212986619740420689742380951716608235202494461094641581366668117480653298968797385892438052785)
def q11EdgeS002G032082P00LogH1 : Rat := ((4442743536568326924057312749197365024189274925198019755686542695719933756491692804377630609479824323 : Rat) / 13288410938430498508752343399696532918754943252788195959950613504877123768629524693218902992770183465)
def q11EdgeS002G032082P00LogH2 : Rat := ((1905932888090061543605368337326497365034555733394666577355073346915919292512 : Rat) / 9495778972484798339382200719817413544631133612603235417575922780569600642785)
def q11EdgeS002G032082P00LogH3 : Rat := ((194627707633057353049322656560756035502326439033119 : Rat) / 1357119654292305610227214433012564438036915043018693)
def q11EdgeS002G032082P00LogH4 : Rat := ((15456098121322839654498740 : Rat) / 138540786039417831697806651)
def q11EdgeS002G032082P00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G032082P00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G032082P00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G032082P00LogP1 : Rat := ((6964161141823767810889 : Rat) / 1399401879186038704018249)
def q11EdgeS002G032082P00LogP2 : Rat := ((48499540409288125437278214334954855266970321 : Rat) / 1958325619469416464974335401172531656618925026001)
def q11EdgeS002G032082P00LogP3 : Rat := ((337758614714675958875108447251690871536670590424410233997503625369 : Rat) / 2740484551943664744410447538186843735824280984878278619791031105503492249)
def q11EdgeS002G032082P00LogP4 : Rat := ((2352205419912171789857354118494618890645101600000712101209555382690423390990062294843041 : Rat) / 3835039231870273739899666204818624218976895599650273004314751372258910178536659363122338526052001)
def q11EdgeS002G032082P00LogP5 : Rat := ((16381137582939605521363294251073027831605125496394945813615622622474557459018338070895634569446372558425673449 : Rat) / 5366761107831443484416237012134549202487659573070632721775387188523867963769435682996065416484121400663483058408626966249)
def q11EdgeS002G032082P00LogP6 : Rat := ((114080881813976919168316982680902136406159893514536341981219931752203742775073821489846864018643317827656177537417484578298300386161 : Rat) / 7510255579441868908650893312637290897220637997356862381934812159140879653037715327404499129181568340713511418365217186131925347424314734803078001)
theorem q11EdgeS002G032082P00LogH6_exact : hsum (q11EdgeS002G032082P00LogY ^ 2) 6 0 = q11EdgeS002G032082P00LogH6 := by
  have hBridge1 : q11EdgeS002G032082P00LogY = N3.frac (83451549667) (1182963177443) := rfl
  have hInt2 : (1182963177443 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1182963177443 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1399401879186038704018249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (83451549667 : Int) * (83451549667 : Int) * (1399401879186038704018249 : Int) = (6964161141823767810889 : Int) * 1182963177443 * 1182963177443 := rfl
  have hBridge6 : (q11EdgeS002G032082P00LogY * q11EdgeS002G032082P00LogY) = N3.frac (6964161141823767810889) (1399401879186038704018249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G032082P00LogY ^ 2) = (q11EdgeS002G032082P00LogY * q11EdgeS002G032082P00LogY) := pow_two q11EdgeS002G032082P00LogY
  have hBridge8 : (q11EdgeS002G032082P00LogY ^ 2) = N3.frac (6964161141823767810889) (1399401879186038704018249) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G032082P00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G032082P00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G032082P00LogH5_exact : hsum (q11EdgeS002G032082P00LogY ^ 2) 5 1 = q11EdgeS002G032082P00LogH5 := by
  have hBridge1 : q11EdgeS002G032082P00LogY = N3.frac (83451549667) (1182963177443) := rfl
  have hInt2 : (1182963177443 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1182963177443 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1399401879186038704018249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (83451549667 : Int) * (83451549667 : Int) * (1399401879186038704018249 : Int) = (6964161141823767810889 : Int) * 1182963177443 * 1182963177443 := rfl
  have hBridge6 : (q11EdgeS002G032082P00LogY * q11EdgeS002G032082P00LogY) = N3.frac (6964161141823767810889) (1399401879186038704018249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G032082P00LogY ^ 2) = (q11EdgeS002G032082P00LogY * q11EdgeS002G032082P00LogY) := pow_two q11EdgeS002G032082P00LogY
  have hBridge8 : (q11EdgeS002G032082P00LogY ^ 2) = N3.frac (6964161141823767810889) (1399401879186038704018249) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G032082P00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G032082P00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1399401879186038704018249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (6964161141823767810889 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1399401879186038704018249 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G032082P00LogY ^ 2) * q11EdgeS002G032082P00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G032082P00LogY ^ 2) * q11EdgeS002G032082P00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G032082P00LogY ^ 2) * q11EdgeS002G032082P00LogH6)) = q11EdgeS002G032082P00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G032082P00LogY ^ 2) 5 0 q11EdgeS002G032082P00LogH6 q11EdgeS002G032082P00LogH5 q11EdgeS002G032082P00LogH6_exact hBridge32
theorem q11EdgeS002G032082P00LogH4_exact : hsum (q11EdgeS002G032082P00LogY ^ 2) 4 2 = q11EdgeS002G032082P00LogH4 := by
  have hBridge1 : q11EdgeS002G032082P00LogY = N3.frac (83451549667) (1182963177443) := rfl
  have hInt2 : (1182963177443 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1182963177443 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1399401879186038704018249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (83451549667 : Int) * (83451549667 : Int) * (1399401879186038704018249 : Int) = (6964161141823767810889 : Int) * 1182963177443 * 1182963177443 := rfl
  have hBridge6 : (q11EdgeS002G032082P00LogY * q11EdgeS002G032082P00LogY) = N3.frac (6964161141823767810889) (1399401879186038704018249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G032082P00LogY ^ 2) = (q11EdgeS002G032082P00LogY * q11EdgeS002G032082P00LogY) := pow_two q11EdgeS002G032082P00LogY
  have hBridge8 : (q11EdgeS002G032082P00LogY ^ 2) = N3.frac (6964161141823767810889) (1399401879186038704018249) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G032082P00LogH4 = N3.frac (15456098121322839654498740) (138540786039417831697806651) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G032082P00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1399401879186038704018249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (15393420671046425744200739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (6964161141823767810889 : Int) * (1 : Int) * (15393420671046425744200739 : Int) = (6964161141823767810889 : Int) * 1399401879186038704018249 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G032082P00LogY ^ 2) * q11EdgeS002G032082P00LogH5) = N3.frac (6964161141823767810889) (15393420671046425744200739) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (15393420671046425744200739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (138540786039417831697806651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 15393420671046425744200739 + (6964161141823767810889 : Int) * 9) * (138540786039417831697806651 : Int) = (15456098121322839654498740 : Int) * 9 * 15393420671046425744200739 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G032082P00LogY ^ 2) * q11EdgeS002G032082P00LogH5)) = N3.frac (15456098121322839654498740) (138540786039417831697806651) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (138540786039417831697806651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (138540786039417831697806651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (15456098121322839654498740 : Int) * 138540786039417831697806651 = (15456098121322839654498740 : Int) * 138540786039417831697806651 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G032082P00LogY ^ 2) * q11EdgeS002G032082P00LogH5)) = q11EdgeS002G032082P00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G032082P00LogY ^ 2) 4 1 q11EdgeS002G032082P00LogH5 q11EdgeS002G032082P00LogH4 q11EdgeS002G032082P00LogH5_exact hBridge32
theorem q11EdgeS002G032082P00LogH3_exact : hsum (q11EdgeS002G032082P00LogY ^ 2) 3 3 = q11EdgeS002G032082P00LogH3 := by
  have hBridge1 : q11EdgeS002G032082P00LogY = N3.frac (83451549667) (1182963177443) := rfl
  have hInt2 : (1182963177443 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1182963177443 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1399401879186038704018249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (83451549667 : Int) * (83451549667 : Int) * (1399401879186038704018249 : Int) = (6964161141823767810889 : Int) * 1182963177443 * 1182963177443 := rfl
  have hBridge6 : (q11EdgeS002G032082P00LogY * q11EdgeS002G032082P00LogY) = N3.frac (6964161141823767810889) (1399401879186038704018249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G032082P00LogY ^ 2) = (q11EdgeS002G032082P00LogY * q11EdgeS002G032082P00LogY) := pow_two q11EdgeS002G032082P00LogY
  have hBridge8 : (q11EdgeS002G032082P00LogY ^ 2) = N3.frac (6964161141823767810889) (1399401879186038704018249) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G032082P00LogH3 = N3.frac (194627707633057353049322656560756035502326439033119) (1357119654292305610227214433012564438036915043018693) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G032082P00LogH4 = N3.frac (15456098121322839654498740) (138540786039417831697806651) := rfl
  have hInt19 : (1399401879186038704018249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (138540786039417831697806651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (193874236327472230032459204716080634005273577574099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (6964161141823767810889 : Int) * (15456098121322839654498740 : Int) * (193874236327472230032459204716080634005273577574099 : Int) = (107638757940731859551921692096485928150408779860 : Int) * 1399401879186038704018249 * 138540786039417831697806651 := rfl
  have hBridge23 : ((q11EdgeS002G032082P00LogY ^ 2) * q11EdgeS002G032082P00LogH4) = N3.frac (107638757940731859551921692096485928150408779860) (193874236327472230032459204716080634005273577574099) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (193874236327472230032459204716080634005273577574099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1357119654292305610227214433012564438036915043018693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 193874236327472230032459204716080634005273577574099 + (107638757940731859551921692096485928150408779860 : Int) * 7) * (1357119654292305610227214433012564438036915043018693 : Int) = (194627707633057353049322656560756035502326439033119 : Int) * 7 * 193874236327472230032459204716080634005273577574099 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G032082P00LogY ^ 2) * q11EdgeS002G032082P00LogH4)) = N3.frac (194627707633057353049322656560756035502326439033119) (1357119654292305610227214433012564438036915043018693) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1357119654292305610227214433012564438036915043018693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1357119654292305610227214433012564438036915043018693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (194627707633057353049322656560756035502326439033119 : Int) * 1357119654292305610227214433012564438036915043018693 = (194627707633057353049322656560756035502326439033119 : Int) * 1357119654292305610227214433012564438036915043018693 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G032082P00LogY ^ 2) * q11EdgeS002G032082P00LogH4)) = q11EdgeS002G032082P00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G032082P00LogY ^ 2) 3 2 q11EdgeS002G032082P00LogH4 q11EdgeS002G032082P00LogH3 q11EdgeS002G032082P00LogH4_exact hBridge32
theorem q11EdgeS002G032082P00LogH2_exact : hsum (q11EdgeS002G032082P00LogY ^ 2) 2 4 = q11EdgeS002G032082P00LogH2 := by
  have hBridge1 : q11EdgeS002G032082P00LogY = N3.frac (83451549667) (1182963177443) := rfl
  have hInt2 : (1182963177443 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1182963177443 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1399401879186038704018249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (83451549667 : Int) * (83451549667 : Int) * (1399401879186038704018249 : Int) = (6964161141823767810889 : Int) * 1182963177443 * 1182963177443 := rfl
  have hBridge6 : (q11EdgeS002G032082P00LogY * q11EdgeS002G032082P00LogY) = N3.frac (6964161141823767810889) (1399401879186038704018249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G032082P00LogY ^ 2) = (q11EdgeS002G032082P00LogY * q11EdgeS002G032082P00LogY) := pow_two q11EdgeS002G032082P00LogY
  have hBridge8 : (q11EdgeS002G032082P00LogY ^ 2) = N3.frac (6964161141823767810889) (1399401879186038704018249) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G032082P00LogH2 = N3.frac (1905932888090061543605368337326497365034555733394666577355073346915919292512) (9495778972484798339382200719817413544631133612603235417575922780569600642785) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G032082P00LogH3 = N3.frac (194627707633057353049322656560756035502326439033119) (1357119654292305610227214433012564438036915043018693) := rfl
  have hInt19 : (1399401879186038704018249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1357119654292305610227214433012564438036915043018693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1899155794496959667876440143963482708926226722520647083515184556113920128557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (6964161141823767810889 : Int) * (194627707633057353049322656560756035502326439033119 : Int) * (1899155794496959667876440143963482708926226722520647083515184556113920128557 : Int) = (1355418718620375145785638672602931221665802174803898767977758160399832791 : Int) * 1399401879186038704018249 * 1357119654292305610227214433012564438036915043018693 := rfl
  have hBridge23 : ((q11EdgeS002G032082P00LogY ^ 2) * q11EdgeS002G032082P00LogH3) = N3.frac (1355418718620375145785638672602931221665802174803898767977758160399832791) (1899155794496959667876440143963482708926226722520647083515184556113920128557) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1899155794496959667876440143963482708926226722520647083515184556113920128557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (9495778972484798339382200719817413544631133612603235417575922780569600642785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1899155794496959667876440143963482708926226722520647083515184556113920128557 + (1355418718620375145785638672602931221665802174803898767977758160399832791 : Int) * 5) * (9495778972484798339382200719817413544631133612603235417575922780569600642785 : Int) = (1905932888090061543605368337326497365034555733394666577355073346915919292512 : Int) * 5 * 1899155794496959667876440143963482708926226722520647083515184556113920128557 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G032082P00LogY ^ 2) * q11EdgeS002G032082P00LogH3)) = N3.frac (1905932888090061543605368337326497365034555733394666577355073346915919292512) (9495778972484798339382200719817413544631133612603235417575922780569600642785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (9495778972484798339382200719817413544631133612603235417575922780569600642785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9495778972484798339382200719817413544631133612603235417575922780569600642785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1905932888090061543605368337326497365034555733394666577355073346915919292512 : Int) * 9495778972484798339382200719817413544631133612603235417575922780569600642785 = (1905932888090061543605368337326497365034555733394666577355073346915919292512 : Int) * 9495778972484798339382200719817413544631133612603235417575922780569600642785 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G032082P00LogY ^ 2) * q11EdgeS002G032082P00LogH3)) = q11EdgeS002G032082P00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G032082P00LogY ^ 2) 2 3 q11EdgeS002G032082P00LogH3 q11EdgeS002G032082P00LogH2 q11EdgeS002G032082P00LogH3_exact hBridge32
theorem q11EdgeS002G032082P00LogH1_exact : hsum (q11EdgeS002G032082P00LogY ^ 2) 1 5 = q11EdgeS002G032082P00LogH1 := by
  have hBridge1 : q11EdgeS002G032082P00LogY = N3.frac (83451549667) (1182963177443) := rfl
  have hInt2 : (1182963177443 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1182963177443 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1399401879186038704018249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (83451549667 : Int) * (83451549667 : Int) * (1399401879186038704018249 : Int) = (6964161141823767810889 : Int) * 1182963177443 * 1182963177443 := rfl
  have hBridge6 : (q11EdgeS002G032082P00LogY * q11EdgeS002G032082P00LogY) = N3.frac (6964161141823767810889) (1399401879186038704018249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G032082P00LogY ^ 2) = (q11EdgeS002G032082P00LogY * q11EdgeS002G032082P00LogY) := pow_two q11EdgeS002G032082P00LogY
  have hBridge8 : (q11EdgeS002G032082P00LogY ^ 2) = N3.frac (6964161141823767810889) (1399401879186038704018249) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G032082P00LogH1 = N3.frac (4442743536568326924057312749197365024189274925198019755686542695719933756491692804377630609479824323) (13288410938430498508752343399696532918754943252788195959950613504877123768629524693218902992770183465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G032082P00LogH2 = N3.frac (1905932888090061543605368337326497365034555733394666577355073346915919292512) (9495778972484798339382200719817413544631133612603235417575922780569600642785) := rfl
  have hInt19 : (1399401879186038704018249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (9495778972484798339382200719817413544631133612603235417575922780569600642785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (13288410938430498508752343399696532918754943252788195959950613504877123768629524693218902992770183465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (6964161141823767810889 : Int) * (1905932888090061543605368337326497365034555733394666577355073346915919292512 : Int) * (13288410938430498508752343399696532918754943252788195959950613504877123768629524693218902992770183465 : Int) = (13273223758160754473198282631854051270960507601954435703004860760892500281851239971329611889763168 : Int) * 1399401879186038704018249 * 9495778972484798339382200719817413544631133612603235417575922780569600642785 := rfl
  have hBridge23 : ((q11EdgeS002G032082P00LogY ^ 2) * q11EdgeS002G032082P00LogH2) = N3.frac (13273223758160754473198282631854051270960507601954435703004860760892500281851239971329611889763168) (13288410938430498508752343399696532918754943252788195959950613504877123768629524693218902992770183465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (13288410938430498508752343399696532918754943252788195959950613504877123768629524693218902992770183465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (13288410938430498508752343399696532918754943252788195959950613504877123768629524693218902992770183465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 13288410938430498508752343399696532918754943252788195959950613504877123768629524693218902992770183465 + (13273223758160754473198282631854051270960507601954435703004860760892500281851239971329611889763168 : Int) * 3) * (13288410938430498508752343399696532918754943252788195959950613504877123768629524693218902992770183465 : Int) = (4442743536568326924057312749197365024189274925198019755686542695719933756491692804377630609479824323 : Int) * 3 * 13288410938430498508752343399696532918754943252788195959950613504877123768629524693218902992770183465 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G032082P00LogY ^ 2) * q11EdgeS002G032082P00LogH2)) = N3.frac (4442743536568326924057312749197365024189274925198019755686542695719933756491692804377630609479824323) (13288410938430498508752343399696532918754943252788195959950613504877123768629524693218902992770183465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (13288410938430498508752343399696532918754943252788195959950613504877123768629524693218902992770183465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (13288410938430498508752343399696532918754943252788195959950613504877123768629524693218902992770183465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4442743536568326924057312749197365024189274925198019755686542695719933756491692804377630609479824323 : Int) * 13288410938430498508752343399696532918754943252788195959950613504877123768629524693218902992770183465 = (4442743536568326924057312749197365024189274925198019755686542695719933756491692804377630609479824323 : Int) * 13288410938430498508752343399696532918754943252788195959950613504877123768629524693218902992770183465 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G032082P00LogY ^ 2) * q11EdgeS002G032082P00LogH2)) = q11EdgeS002G032082P00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G032082P00LogY ^ 2) 1 4 q11EdgeS002G032082P00LogH2 q11EdgeS002G032082P00LogH1 q11EdgeS002G032082P00LogH2_exact hBridge32
theorem q11EdgeS002G032082P00LogH0_exact : hsum (q11EdgeS002G032082P00LogY ^ 2) 0 6 = q11EdgeS002G032082P00LogH0 := by
  have hBridge1 : q11EdgeS002G032082P00LogY = N3.frac (83451549667) (1182963177443) := rfl
  have hInt2 : (1182963177443 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1182963177443 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1399401879186038704018249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (83451549667 : Int) * (83451549667 : Int) * (1399401879186038704018249 : Int) = (6964161141823767810889 : Int) * 1182963177443 * 1182963177443 := rfl
  have hBridge6 : (q11EdgeS002G032082P00LogY * q11EdgeS002G032082P00LogY) = N3.frac (6964161141823767810889) (1399401879186038704018249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G032082P00LogY ^ 2) = (q11EdgeS002G032082P00LogY * q11EdgeS002G032082P00LogY) := pow_two q11EdgeS002G032082P00LogY
  have hBridge8 : (q11EdgeS002G032082P00LogY ^ 2) = N3.frac (6964161141823767810889) (1399401879186038704018249) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G032082P00LogH0 = N3.frac (18626767220536409517475625387140661126534170237830555565401541694612352322032878287759347934071848226155963903662462444505932) (18595827238635951673502261247046212986619740420689742380951716608235202494461094641581366668117480653298968797385892438052785) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G032082P00LogH1 = N3.frac (4442743536568326924057312749197365024189274925198019755686542695719933756491692804377630609479824323) (13288410938430498508752343399696532918754943252788195959950613504877123768629524693218902992770183465) := rfl
  have hInt19 : (1399401879186038704018249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (13288410938430498508752343399696532918754943252788195959950613504877123768629524693218902992770183465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (18595827238635951673502261247046212986619740420689742380951716608235202494461094641581366668117480653298968797385892438052785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (6964161141823767810889 : Int) * (4442743536568326924057312749197365024189274925198019755686542695719933756491692804377630609479824323 : Int) * (18595827238635951673502261247046212986619740420689742380951716608235202494461094641581366668117480653298968797385892438052785 : Int) = (30939981900457843973364140094448139914429817140813184449825086377149827571783646177981265954367572856995106276570006453147 : Int) * 1399401879186038704018249 * 13288410938430498508752343399696532918754943252788195959950613504877123768629524693218902992770183465 := rfl
  have hBridge23 : ((q11EdgeS002G032082P00LogY ^ 2) * q11EdgeS002G032082P00LogH1) = N3.frac (30939981900457843973364140094448139914429817140813184449825086377149827571783646177981265954367572856995106276570006453147) (18595827238635951673502261247046212986619740420689742380951716608235202494461094641581366668117480653298968797385892438052785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (18595827238635951673502261247046212986619740420689742380951716608235202494461094641581366668117480653298968797385892438052785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (18595827238635951673502261247046212986619740420689742380951716608235202494461094641581366668117480653298968797385892438052785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 18595827238635951673502261247046212986619740420689742380951716608235202494461094641581366668117480653298968797385892438052785 + (30939981900457843973364140094448139914429817140813184449825086377149827571783646177981265954367572856995106276570006453147 : Int) * 1) * (18595827238635951673502261247046212986619740420689742380951716608235202494461094641581366668117480653298968797385892438052785 : Int) = (18626767220536409517475625387140661126534170237830555565401541694612352322032878287759347934071848226155963903662462444505932 : Int) * 1 * 18595827238635951673502261247046212986619740420689742380951716608235202494461094641581366668117480653298968797385892438052785 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G032082P00LogY ^ 2) * q11EdgeS002G032082P00LogH1)) = N3.frac (18626767220536409517475625387140661126534170237830555565401541694612352322032878287759347934071848226155963903662462444505932) (18595827238635951673502261247046212986619740420689742380951716608235202494461094641581366668117480653298968797385892438052785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (18595827238635951673502261247046212986619740420689742380951716608235202494461094641581366668117480653298968797385892438052785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (18595827238635951673502261247046212986619740420689742380951716608235202494461094641581366668117480653298968797385892438052785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (18626767220536409517475625387140661126534170237830555565401541694612352322032878287759347934071848226155963903662462444505932 : Int) * 18595827238635951673502261247046212986619740420689742380951716608235202494461094641581366668117480653298968797385892438052785 = (18626767220536409517475625387140661126534170237830555565401541694612352322032878287759347934071848226155963903662462444505932 : Int) * 18595827238635951673502261247046212986619740420689742380951716608235202494461094641581366668117480653298968797385892438052785 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G032082P00LogY ^ 2) * q11EdgeS002G032082P00LogH1)) = q11EdgeS002G032082P00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G032082P00LogY ^ 2) 0 5 q11EdgeS002G032082P00LogH1 q11EdgeS002G032082P00LogH0 q11EdgeS002G032082P00LogH1_exact hBridge32
theorem q11EdgeS002G032082P00LogP0_exact : (q11EdgeS002G032082P00LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G032082P00LogP0 := by
  have hBridge1 : q11EdgeS002G032082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G032082P00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G032082P00LogP1_exact : (q11EdgeS002G032082P00LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G032082P00LogP1 := by
  have hBridge1 : q11EdgeS002G032082P00LogP1 = N3.frac (6964161141823767810889) (1399401879186038704018249) := rfl
  have hBridge2 : q11EdgeS002G032082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G032082P00LogY = N3.frac (83451549667) (1182963177443) := rfl
  have hInt4 : (1182963177443 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1182963177443 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1399401879186038704018249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (83451549667 : Int) * (83451549667 : Int) * (1399401879186038704018249 : Int) = (6964161141823767810889 : Int) * 1182963177443 * 1182963177443 := rfl
  have hBridge8 : (q11EdgeS002G032082P00LogY * q11EdgeS002G032082P00LogY) = N3.frac (6964161141823767810889) (1399401879186038704018249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G032082P00LogY ^ 2) = (q11EdgeS002G032082P00LogY * q11EdgeS002G032082P00LogY) := pow_two q11EdgeS002G032082P00LogY
  have hBridge10 : (q11EdgeS002G032082P00LogY ^ 2) = N3.frac (6964161141823767810889) (1399401879186038704018249) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1399401879186038704018249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1399401879186038704018249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (6964161141823767810889 : Int) * (1399401879186038704018249 : Int) = (6964161141823767810889 : Int) * 1 * 1399401879186038704018249 := rfl
  have hBridge15 : (q11EdgeS002G032082P00LogP0 * (q11EdgeS002G032082P00LogY ^ 2)) = N3.frac (6964161141823767810889) (1399401879186038704018249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1399401879186038704018249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1399401879186038704018249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6964161141823767810889 : Int) * 1399401879186038704018249 = (6964161141823767810889 : Int) * 1399401879186038704018249 := rfl
  have hBridge19 : (q11EdgeS002G032082P00LogP0 * (q11EdgeS002G032082P00LogY ^ 2)) = q11EdgeS002G032082P00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G032082P00LogY ^ 2) 0 q11EdgeS002G032082P00LogP0 q11EdgeS002G032082P00LogP1 q11EdgeS002G032082P00LogP0_exact hBridge19
theorem q11EdgeS002G032082P00LogP2_exact : (q11EdgeS002G032082P00LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G032082P00LogP2 := by
  have hBridge1 : q11EdgeS002G032082P00LogP2 = N3.frac (48499540409288125437278214334954855266970321) (1958325619469416464974335401172531656618925026001) := rfl
  have hBridge2 : q11EdgeS002G032082P00LogP1 = N3.frac (6964161141823767810889) (1399401879186038704018249) := rfl
  have hBridge3 : q11EdgeS002G032082P00LogY = N3.frac (83451549667) (1182963177443) := rfl
  have hInt4 : (1182963177443 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1182963177443 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1399401879186038704018249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (83451549667 : Int) * (83451549667 : Int) * (1399401879186038704018249 : Int) = (6964161141823767810889 : Int) * 1182963177443 * 1182963177443 := rfl
  have hBridge8 : (q11EdgeS002G032082P00LogY * q11EdgeS002G032082P00LogY) = N3.frac (6964161141823767810889) (1399401879186038704018249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G032082P00LogY ^ 2) = (q11EdgeS002G032082P00LogY * q11EdgeS002G032082P00LogY) := pow_two q11EdgeS002G032082P00LogY
  have hBridge10 : (q11EdgeS002G032082P00LogY ^ 2) = N3.frac (6964161141823767810889) (1399401879186038704018249) := hBridge9.trans hBridge8
  have hInt11 : (1399401879186038704018249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1399401879186038704018249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1958325619469416464974335401172531656618925026001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6964161141823767810889 : Int) * (6964161141823767810889 : Int) * (1958325619469416464974335401172531656618925026001 : Int) = (48499540409288125437278214334954855266970321 : Int) * 1399401879186038704018249 * 1399401879186038704018249 := rfl
  have hBridge15 : (q11EdgeS002G032082P00LogP1 * (q11EdgeS002G032082P00LogY ^ 2)) = N3.frac (48499540409288125437278214334954855266970321) (1958325619469416464974335401172531656618925026001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1958325619469416464974335401172531656618925026001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1958325619469416464974335401172531656618925026001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (48499540409288125437278214334954855266970321 : Int) * 1958325619469416464974335401172531656618925026001 = (48499540409288125437278214334954855266970321 : Int) * 1958325619469416464974335401172531656618925026001 := rfl
  have hBridge19 : (q11EdgeS002G032082P00LogP1 * (q11EdgeS002G032082P00LogY ^ 2)) = q11EdgeS002G032082P00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G032082P00LogY ^ 2) 1 q11EdgeS002G032082P00LogP1 q11EdgeS002G032082P00LogP2 q11EdgeS002G032082P00LogP1_exact hBridge19
theorem q11EdgeS002G032082P00LogP3_exact : (q11EdgeS002G032082P00LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G032082P00LogP3 := by
  have hBridge1 : q11EdgeS002G032082P00LogP3 = N3.frac (337758614714675958875108447251690871536670590424410233997503625369) (2740484551943664744410447538186843735824280984878278619791031105503492249) := rfl
  have hBridge2 : q11EdgeS002G032082P00LogP2 = N3.frac (48499540409288125437278214334954855266970321) (1958325619469416464974335401172531656618925026001) := rfl
  have hBridge3 : q11EdgeS002G032082P00LogY = N3.frac (83451549667) (1182963177443) := rfl
  have hInt4 : (1182963177443 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1182963177443 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1399401879186038704018249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (83451549667 : Int) * (83451549667 : Int) * (1399401879186038704018249 : Int) = (6964161141823767810889 : Int) * 1182963177443 * 1182963177443 := rfl
  have hBridge8 : (q11EdgeS002G032082P00LogY * q11EdgeS002G032082P00LogY) = N3.frac (6964161141823767810889) (1399401879186038704018249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G032082P00LogY ^ 2) = (q11EdgeS002G032082P00LogY * q11EdgeS002G032082P00LogY) := pow_two q11EdgeS002G032082P00LogY
  have hBridge10 : (q11EdgeS002G032082P00LogY ^ 2) = N3.frac (6964161141823767810889) (1399401879186038704018249) := hBridge9.trans hBridge8
  have hInt11 : (1958325619469416464974335401172531656618925026001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1399401879186038704018249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2740484551943664744410447538186843735824280984878278619791031105503492249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (48499540409288125437278214334954855266970321 : Int) * (6964161141823767810889 : Int) * (2740484551943664744410447538186843735824280984878278619791031105503492249 : Int) = (337758614714675958875108447251690871536670590424410233997503625369 : Int) * 1958325619469416464974335401172531656618925026001 * 1399401879186038704018249 := rfl
  have hBridge15 : (q11EdgeS002G032082P00LogP2 * (q11EdgeS002G032082P00LogY ^ 2)) = N3.frac (337758614714675958875108447251690871536670590424410233997503625369) (2740484551943664744410447538186843735824280984878278619791031105503492249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2740484551943664744410447538186843735824280984878278619791031105503492249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2740484551943664744410447538186843735824280984878278619791031105503492249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (337758614714675958875108447251690871536670590424410233997503625369 : Int) * 2740484551943664744410447538186843735824280984878278619791031105503492249 = (337758614714675958875108447251690871536670590424410233997503625369 : Int) * 2740484551943664744410447538186843735824280984878278619791031105503492249 := rfl
  have hBridge19 : (q11EdgeS002G032082P00LogP2 * (q11EdgeS002G032082P00LogY ^ 2)) = q11EdgeS002G032082P00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G032082P00LogY ^ 2) 2 q11EdgeS002G032082P00LogP2 q11EdgeS002G032082P00LogP3 q11EdgeS002G032082P00LogP2_exact hBridge19
theorem q11EdgeS002G032082P00LogP4_exact : (q11EdgeS002G032082P00LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G032082P00LogP4 := by
  have hBridge1 : q11EdgeS002G032082P00LogP4 = N3.frac (2352205419912171789857354118494618890645101600000712101209555382690423390990062294843041) (3835039231870273739899666204818624218976895599650273004314751372258910178536659363122338526052001) := rfl
  have hBridge2 : q11EdgeS002G032082P00LogP3 = N3.frac (337758614714675958875108447251690871536670590424410233997503625369) (2740484551943664744410447538186843735824280984878278619791031105503492249) := rfl
  have hBridge3 : q11EdgeS002G032082P00LogY = N3.frac (83451549667) (1182963177443) := rfl
  have hInt4 : (1182963177443 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1182963177443 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1399401879186038704018249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (83451549667 : Int) * (83451549667 : Int) * (1399401879186038704018249 : Int) = (6964161141823767810889 : Int) * 1182963177443 * 1182963177443 := rfl
  have hBridge8 : (q11EdgeS002G032082P00LogY * q11EdgeS002G032082P00LogY) = N3.frac (6964161141823767810889) (1399401879186038704018249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G032082P00LogY ^ 2) = (q11EdgeS002G032082P00LogY * q11EdgeS002G032082P00LogY) := pow_two q11EdgeS002G032082P00LogY
  have hBridge10 : (q11EdgeS002G032082P00LogY ^ 2) = N3.frac (6964161141823767810889) (1399401879186038704018249) := hBridge9.trans hBridge8
  have hInt11 : (2740484551943664744410447538186843735824280984878278619791031105503492249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1399401879186038704018249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3835039231870273739899666204818624218976895599650273004314751372258910178536659363122338526052001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (337758614714675958875108447251690871536670590424410233997503625369 : Int) * (6964161141823767810889 : Int) * (3835039231870273739899666204818624218976895599650273004314751372258910178536659363122338526052001 : Int) = (2352205419912171789857354118494618890645101600000712101209555382690423390990062294843041 : Int) * 2740484551943664744410447538186843735824280984878278619791031105503492249 * 1399401879186038704018249 := rfl
  have hBridge15 : (q11EdgeS002G032082P00LogP3 * (q11EdgeS002G032082P00LogY ^ 2)) = N3.frac (2352205419912171789857354118494618890645101600000712101209555382690423390990062294843041) (3835039231870273739899666204818624218976895599650273004314751372258910178536659363122338526052001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3835039231870273739899666204818624218976895599650273004314751372258910178536659363122338526052001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3835039231870273739899666204818624218976895599650273004314751372258910178536659363122338526052001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2352205419912171789857354118494618890645101600000712101209555382690423390990062294843041 : Int) * 3835039231870273739899666204818624218976895599650273004314751372258910178536659363122338526052001 = (2352205419912171789857354118494618890645101600000712101209555382690423390990062294843041 : Int) * 3835039231870273739899666204818624218976895599650273004314751372258910178536659363122338526052001 := rfl
  have hBridge19 : (q11EdgeS002G032082P00LogP3 * (q11EdgeS002G032082P00LogY ^ 2)) = q11EdgeS002G032082P00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G032082P00LogY ^ 2) 3 q11EdgeS002G032082P00LogP3 q11EdgeS002G032082P00LogP4 q11EdgeS002G032082P00LogP3_exact hBridge19
theorem q11EdgeS002G032082P00LogP5_exact : (q11EdgeS002G032082P00LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G032082P00LogP5 := by
  have hBridge1 : q11EdgeS002G032082P00LogP5 = N3.frac (16381137582939605521363294251073027831605125496394945813615622622474557459018338070895634569446372558425673449) (5366761107831443484416237012134549202487659573070632721775387188523867963769435682996065416484121400663483058408626966249) := rfl
  have hBridge2 : q11EdgeS002G032082P00LogP4 = N3.frac (2352205419912171789857354118494618890645101600000712101209555382690423390990062294843041) (3835039231870273739899666204818624218976895599650273004314751372258910178536659363122338526052001) := rfl
  have hBridge3 : q11EdgeS002G032082P00LogY = N3.frac (83451549667) (1182963177443) := rfl
  have hInt4 : (1182963177443 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1182963177443 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1399401879186038704018249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (83451549667 : Int) * (83451549667 : Int) * (1399401879186038704018249 : Int) = (6964161141823767810889 : Int) * 1182963177443 * 1182963177443 := rfl
  have hBridge8 : (q11EdgeS002G032082P00LogY * q11EdgeS002G032082P00LogY) = N3.frac (6964161141823767810889) (1399401879186038704018249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G032082P00LogY ^ 2) = (q11EdgeS002G032082P00LogY * q11EdgeS002G032082P00LogY) := pow_two q11EdgeS002G032082P00LogY
  have hBridge10 : (q11EdgeS002G032082P00LogY ^ 2) = N3.frac (6964161141823767810889) (1399401879186038704018249) := hBridge9.trans hBridge8
  have hInt11 : (3835039231870273739899666204818624218976895599650273004314751372258910178536659363122338526052001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1399401879186038704018249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5366761107831443484416237012134549202487659573070632721775387188523867963769435682996065416484121400663483058408626966249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2352205419912171789857354118494618890645101600000712101209555382690423390990062294843041 : Int) * (6964161141823767810889 : Int) * (5366761107831443484416237012134549202487659573070632721775387188523867963769435682996065416484121400663483058408626966249 : Int) = (16381137582939605521363294251073027831605125496394945813615622622474557459018338070895634569446372558425673449 : Int) * 3835039231870273739899666204818624218976895599650273004314751372258910178536659363122338526052001 * 1399401879186038704018249 := rfl
  have hBridge15 : (q11EdgeS002G032082P00LogP4 * (q11EdgeS002G032082P00LogY ^ 2)) = N3.frac (16381137582939605521363294251073027831605125496394945813615622622474557459018338070895634569446372558425673449) (5366761107831443484416237012134549202487659573070632721775387188523867963769435682996065416484121400663483058408626966249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5366761107831443484416237012134549202487659573070632721775387188523867963769435682996065416484121400663483058408626966249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5366761107831443484416237012134549202487659573070632721775387188523867963769435682996065416484121400663483058408626966249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (16381137582939605521363294251073027831605125496394945813615622622474557459018338070895634569446372558425673449 : Int) * 5366761107831443484416237012134549202487659573070632721775387188523867963769435682996065416484121400663483058408626966249 = (16381137582939605521363294251073027831605125496394945813615622622474557459018338070895634569446372558425673449 : Int) * 5366761107831443484416237012134549202487659573070632721775387188523867963769435682996065416484121400663483058408626966249 := rfl
  have hBridge19 : (q11EdgeS002G032082P00LogP4 * (q11EdgeS002G032082P00LogY ^ 2)) = q11EdgeS002G032082P00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G032082P00LogY ^ 2) 4 q11EdgeS002G032082P00LogP4 q11EdgeS002G032082P00LogP5 q11EdgeS002G032082P00LogP4_exact hBridge19
theorem q11EdgeS002G032082P00LogP6_exact : (q11EdgeS002G032082P00LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G032082P00LogP6 := by
  have hBridge1 : q11EdgeS002G032082P00LogP6 = N3.frac (114080881813976919168316982680902136406159893514536341981219931752203742775073821489846864018643317827656177537417484578298300386161) (7510255579441868908650893312637290897220637997356862381934812159140879653037715327404499129181568340713511418365217186131925347424314734803078001) := rfl
  have hBridge2 : q11EdgeS002G032082P00LogP5 = N3.frac (16381137582939605521363294251073027831605125496394945813615622622474557459018338070895634569446372558425673449) (5366761107831443484416237012134549202487659573070632721775387188523867963769435682996065416484121400663483058408626966249) := rfl
  have hBridge3 : q11EdgeS002G032082P00LogY = N3.frac (83451549667) (1182963177443) := rfl
  have hInt4 : (1182963177443 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1182963177443 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1399401879186038704018249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (83451549667 : Int) * (83451549667 : Int) * (1399401879186038704018249 : Int) = (6964161141823767810889 : Int) * 1182963177443 * 1182963177443 := rfl
  have hBridge8 : (q11EdgeS002G032082P00LogY * q11EdgeS002G032082P00LogY) = N3.frac (6964161141823767810889) (1399401879186038704018249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G032082P00LogY ^ 2) = (q11EdgeS002G032082P00LogY * q11EdgeS002G032082P00LogY) := pow_two q11EdgeS002G032082P00LogY
  have hBridge10 : (q11EdgeS002G032082P00LogY ^ 2) = N3.frac (6964161141823767810889) (1399401879186038704018249) := hBridge9.trans hBridge8
  have hInt11 : (5366761107831443484416237012134549202487659573070632721775387188523867963769435682996065416484121400663483058408626966249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1399401879186038704018249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (7510255579441868908650893312637290897220637997356862381934812159140879653037715327404499129181568340713511418365217186131925347424314734803078001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (16381137582939605521363294251073027831605125496394945813615622622474557459018338070895634569446372558425673449 : Int) * (6964161141823767810889 : Int) * (7510255579441868908650893312637290897220637997356862381934812159140879653037715327404499129181568340713511418365217186131925347424314734803078001 : Int) = (114080881813976919168316982680902136406159893514536341981219931752203742775073821489846864018643317827656177537417484578298300386161 : Int) * 5366761107831443484416237012134549202487659573070632721775387188523867963769435682996065416484121400663483058408626966249 * 1399401879186038704018249 := rfl
  have hBridge15 : (q11EdgeS002G032082P00LogP5 * (q11EdgeS002G032082P00LogY ^ 2)) = N3.frac (114080881813976919168316982680902136406159893514536341981219931752203742775073821489846864018643317827656177537417484578298300386161) (7510255579441868908650893312637290897220637997356862381934812159140879653037715327404499129181568340713511418365217186131925347424314734803078001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (7510255579441868908650893312637290897220637997356862381934812159140879653037715327404499129181568340713511418365217186131925347424314734803078001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (7510255579441868908650893312637290897220637997356862381934812159140879653037715327404499129181568340713511418365217186131925347424314734803078001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (114080881813976919168316982680902136406159893514536341981219931752203742775073821489846864018643317827656177537417484578298300386161 : Int) * 7510255579441868908650893312637290897220637997356862381934812159140879653037715327404499129181568340713511418365217186131925347424314734803078001 = (114080881813976919168316982680902136406159893514536341981219931752203742775073821489846864018643317827656177537417484578298300386161 : Int) * 7510255579441868908650893312637290897220637997356862381934812159140879653037715327404499129181568340713511418365217186131925347424314734803078001 := rfl
  have hBridge19 : (q11EdgeS002G032082P00LogP5 * (q11EdgeS002G032082P00LogY ^ 2)) = q11EdgeS002G032082P00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G032082P00LogY ^ 2) 5 q11EdgeS002G032082P00LogP5 q11EdgeS002G032082P00LogP6 q11EdgeS002G032082P00LogP5_exact hBridge19
def q11EdgeS002G032082P00LogPositive : QI := ⟨((839816939177 : Rat) / 549755813888), ((419908469589 : Rat) / 274877906944)⟩
theorem q11EdgeS002G032082P00LogPositive_exact : logPos q11EdgeS002G032082P00LogArgument q11EdgeS002G032082P00LogK = q11EdgeS002G032082P00LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G032082P00LogArgument q11EdgeS002G032082P00LogK q11EdgeS002G032082P00LogDown q11EdgeS002G032082P00LogUp q11EdgeS002G032082P00LogY q11EdgeS002G032082P00LogH0 q11EdgeS002G032082P00LogP6 q11EdgeS002G032082P00LogPositive
    q11EdgeS002G032082P00LogDown_exact q11EdgeS002G032082P00LogUp_exact q11EdgeS002G032082P00LogY_exact q11EdgeS002G032082P00LogH0_exact q11EdgeS002G032082P00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G032082P00LogDown = N3.frac (633207363555) (549755813888) := rfl
  have hBridge5 : q11EdgeS002G032082P00LogUp = N3.frac (1266414727111) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G032082P00LogY = N3.frac (83451549667) (1182963177443) := rfl
  have hBridge7 : q11EdgeS002G032082P00LogH0 = N3.frac (18626767220536409517475625387140661126534170237830555565401541694612352322032878287759347934071848226155963903662462444505932) (18595827238635951673502261247046212986619740420689742380951716608235202494461094641581366668117480653298968797385892438052785) := rfl
  have hBridge8 : q11EdgeS002G032082P00LogP6 = N3.frac (114080881813976919168316982680902136406159893514536341981219931752203742775073821489846864018643317827656177537417484578298300386161) (7510255579441868908650893312637290897220637997356862381934812159140879653037715327404499129181568340713511418365217186131925347424314734803078001) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (633207363555 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 633207363554 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G032082P00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (1182963177443 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1182963177442 rfl
  have hInt15 : (0 : Int) * 1182963177443 ≤ (83451549667 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 83451549667 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS002G032082P00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (1182963177443 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (18595827238635951673502261247046212986619740420689742380951716608235202494461094641581366668117480653298968797385892438052785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (21998178877397874004820428272851271712911818972046999184647742837243189963534216125149034743938704956838627588790927790741148587355328755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (83451549667 : Int) * (18626767220536409517475625387140661126534170237830555565401541694612352322032878287759347934071848226155963903662462444505932 : Int) * (21998178877397874004820428272851271712911818972046999184647742837243189963534216125149034743938704956838627588790927790741148587355328755 : Int) = (1554432589840241721229468656456854985116182479174949810096310023526314066113829520837915142263730683791540270194747187891209015574124644 : Int) * 1182963177443 * 18595827238635951673502261247046212986619740420689742380951716608235202494461094641581366668117480653298968797385892438052785 := rfl
  have hBridge21 : (q11EdgeS002G032082P00LogY * q11EdgeS002G032082P00LogH0) = N3.frac (1554432589840241721229468656456854985116182479174949810096310023526314066113829520837915142263730683791540270194747187891209015574124644) (21998178877397874004820428272851271712911818972046999184647742837243189963534216125149034743938704956838627588790927790741148587355328755) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (21998178877397874004820428272851271712911818972046999184647742837243189963534216125149034743938704956838627588790927790741148587355328755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (21998178877397874004820428272851271712911818972046999184647742837243189963534216125149034743938704956838627588790927790741148587355328755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (1554432589840241721229468656456854985116182479174949810096310023526314066113829520837915142263730683791540270194747187891209015574124644 : Int) * (21998178877397874004820428272851271712911818972046999184647742837243189963534216125149034743938704956838627588790927790741148587355328755 : Int) = (3108865179680483442458937312913709970232364958349899620192620047052628132227659041675830284527461367583080540389494375782418031148249288 : Int) * 1 * 21998178877397874004820428272851271712911818972046999184647742837243189963534216125149034743938704956838627588790927790741148587355328755 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS002G032082P00LogY * q11EdgeS002G032082P00LogH0)) = N3.frac (3108865179680483442458937312913709970232364958349899620192620047052628132227659041675830284527461367583080540389494375782418031148249288) (21998178877397874004820428272851271712911818972046999184647742837243189963534216125149034743938704956838627588790927790741148587355328755) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (1182963177443 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (7510255579441868908650893312637290897220637997356862381934812159140879653037715327404499129181568340713511418365217186131925347424314734803078001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (8884355803665572352687931463537809625947626262788934158914482833872646371431563110823729343990554608400508689231179027137413963572339054639533048959532731443 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (83451549667 : Int) * (114080881813976919168316982680902136406159893514536341981219931752203742775073821489846864018643317827656177537417484578298300386161 : Int) * (8884355803665572352687931463537809625947626262788934158914482833872646371431563110823729343990554608400508689231179027137413963572339054639533048959532731443 : Int) = (9520226374754251924766449012994883448665061238371760729322272315869380976897365423651447508876008051652316045963164965200067165017399970958387 : Int) * 1182963177443 * 7510255579441868908650893312637290897220637997356862381934812159140879653037715327404499129181568340713511418365217186131925347424314734803078001 := rfl
  have hBridge31 : (q11EdgeS002G032082P00LogY * q11EdgeS002G032082P00LogP6) = N3.frac (9520226374754251924766449012994883448665061238371760729322272315869380976897365423651447508876008051652316045963164965200067165017399970958387) (8884355803665572352687931463537809625947626262788934158914482833872646371431563110823729343990554608400508689231179027137413963572339054639533048959532731443) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (1182963177443 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1182963177443 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1399401879186038704018249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (83451549667 : Int) * (83451549667 : Int) * (1399401879186038704018249 : Int) = (6964161141823767810889 : Int) * 1182963177443 * 1182963177443 := rfl
  have hBridge36 : (q11EdgeS002G032082P00LogY * q11EdgeS002G032082P00LogY) = N3.frac (6964161141823767810889) (1399401879186038704018249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS002G032082P00LogY ^ 2) = (q11EdgeS002G032082P00LogY * q11EdgeS002G032082P00LogY) := pow_two q11EdgeS002G032082P00LogY
  have hBridge38 : (q11EdgeS002G032082P00LogY ^ 2) = N3.frac (6964161141823767810889) (1399401879186038704018249) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1399401879186038704018249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1399401879186038704018249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 1399401879186038704018249 - (6964161141823767810889 : Int) * 1) * (1399401879186038704018249 : Int) = (1392437718044214936207360 : Int) * 1 * 1399401879186038704018249 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS002G032082P00LogY ^ 2)) = N3.frac (1392437718044214936207360) (1399401879186038704018249) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (8884355803665572352687931463537809625947626262788934158914482833872646371431563110823729343990554608400508689231179027137413963572339054639533048959532731443 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1399401879186038704018249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (8840142567726506647349471677260643064514042674640598985656797203499760671539916055303197667929238753059624001754838214446946457182079564443426242780746219520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1392437718044214936207360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (9520226374754251924766449012994883448665061238371760729322272315869380976897365423651447508876008051652316045963164965200067165017399970958387 : Int) * 1399401879186038704018249 * (8840142567726506647349471677260643064514042674640598985656797203499760671539916055303197667929238753059624001754838214446946457182079564443426242780746219520 : Int) = (9520226374754251924766449012994883448665061238371760729322272315869380976897365423651447508876008051652316045963164965200067165017399970958387 : Int) * 8884355803665572352687931463537809625947626262788934158914482833872646371431563110823729343990554608400508689231179027137413963572339054639533048959532731443 * (1392437718044214936207360 : Int) := rfl
  have hBridge49 : ((q11EdgeS002G032082P00LogY * q11EdgeS002G032082P00LogP6) / ((1 : Rat) - (q11EdgeS002G032082P00LogY ^ 2))) = N3.frac (9520226374754251924766449012994883448665061238371760729322272315869380976897365423651447508876008051652316045963164965200067165017399970958387) (8840142567726506647349471677260643064514042674640598985656797203499760671539916055303197667929238753059624001754838214446946457182079564443426242780746219520) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (8840142567726506647349471677260643064514042674640598985656797203499760671539916055303197667929238753059624001754838214446946457182079564443426242780746219520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (4420071283863253323674735838630321532257021337320299492828398601749880335769958027651598833964619376529812000877419107223473228591039782221713121390373109760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (9520226374754251924766449012994883448665061238371760729322272315869380976897365423651447508876008051652316045963164965200067165017399970958387 : Int) * (4420071283863253323674735838630321532257021337320299492828398601749880335769958027651598833964619376529812000877419107223473228591039782221713121390373109760 : Int) = (9520226374754251924766449012994883448665061238371760729322272315869380976897365423651447508876008051652316045963164965200067165017399970958387 : Int) * 1 * 8840142567726506647349471677260643064514042674640598985656797203499760671539916055303197667929238753059624001754838214446946457182079564443426242780746219520 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS002G032082P00LogY * q11EdgeS002G032082P00LogP6) / ((1 : Rat) - (q11EdgeS002G032082P00LogY ^ 2)))) = N3.frac (9520226374754251924766449012994883448665061238371760729322272315869380976897365423651447508876008051652316045963164965200067165017399970958387) (4420071283863253323674735838630321532257021337320299492828398601749880335769958027651598833964619376529812000877419107223473228591039782221713121390373109760) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS002G032082P00LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS002G032082P00LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS002G032082P00LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS002G032082P00LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1266414727111 : Int) * 549755813888 - (633207363555 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge70 : (q11EdgeS002G032082P00LogUp - q11EdgeS002G032082P00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1266414727110 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (633207363555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 549755813888 * (1266414727110 : Int) = (1 : Int) * 1099511627776 * (633207363555 : Int) := rfl
  have hBridge76 : ((q11EdgeS002G032082P00LogUp - q11EdgeS002G032082P00LogDown) / q11EdgeS002G032082P00LogDown) = N3.frac (1) (1266414727110) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (21998178877397874004820428272851271712911818972046999184647742837243189963534216125149034743938704956838627588790927790741148587355328755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (4420071283863253323674735838630321532257021337320299492828398601749880335769958027651598833964619376529812000877419107223473228591039782221713121390373109760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1021036466572411517768863978723604273951371928920989182843360077004222357562860304387519330645827075978386572202683813768622315804530189693215731041176188354560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((3108865179680483442458937312913709970232364958349899620192620047052628132227659041675830284527461367583080540389494375782418031148249288 : Int) * 4420071283863253323674735838630321532257021337320299492828398601749880335769958027651598833964619376529812000877419107223473228591039782221713121390373109760 - (9520226374754251924766449012994883448665061238371760729322272315869380976897365423651447508876008051652316045963164965200067165017399970958387 : Int) * 21998178877397874004820428272851271712911818972046999184647742837243189963534216125149034743938704956838627588790927790741148587355328755) * (1021036466572411517768863978723604273951371928920989182843360077004222357562860304387519330645827075978386572202683813768622315804530189693215731041176188354560 : Int) = (144296704550044821139412843108290208430643967962259094832838777917794537576347515737268952328552288604615033158137639973210019761121914624903308837935593291259 : Int) * 21998178877397874004820428272851271712911818972046999184647742837243189963534216125149034743938704956838627588790927790741148587355328755 * 4420071283863253323674735838630321532257021337320299492828398601749880335769958027651598833964619376529812000877419107223473228591039782221713121390373109760 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS002G032082P00LogY * q11EdgeS002G032082P00LogH0)) - ((2 : Rat) * ((q11EdgeS002G032082P00LogY * q11EdgeS002G032082P00LogP6) / ((1 : Rat) - (q11EdgeS002G032082P00LogY ^ 2))))) = N3.frac (144296704550044821139412843108290208430643967962259094832838777917794537576347515737268952328552288604615033158137639973210019761121914624903308837935593291259) (1021036466572411517768863978723604273951371928920989182843360077004222357562860304387519330645827075978386572202683813768622315804530189693215731041176188354560) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS002G032082P00LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (1021036466572411517768863978723604273951371928920989182843360077004222357562860304387519330645827075978386572202683813768622315804530189693215731041176188354560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (97373625428429748322378538009987285037171547786806982311569221210882411724363356055023129524786670301283509464519864441740256863072413415261815170400256000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((144296704550044821139412843108290208430643967962259094832838777917794537576347515737268952328552288604615033158137639973210019761121914624903308837935593291259 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 1021036466572411517768863978723604273951371928920989182843360077004222357562860304387519330645827075978386572202683813768622315804530189693215731041176188354560) * (97373625428429748322378538009987285037171547786806982311569221210882411724363356055023129524786670301283509464519864441740256863072413415261815170400256000000000000000000000 : Int) = (148749713960376415273979897492014415778281630238158842137548489950540941274241692544897108185717597018417030820812135907829387646489966772489156700111946546616526889153818379 : Int) * 1021036466572411517768863978723604273951371928920989182843360077004222357562860304387519330645827075978386572202683813768622315804530189693215731041176188354560 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS002G032082P00LogY * q11EdgeS002G032082P00LogH0)) - ((2 : Rat) * ((q11EdgeS002G032082P00LogY * q11EdgeS002G032082P00LogP6) / ((1 : Rat) - (q11EdgeS002G032082P00LogY ^ 2))))) + ((q11EdgeS002G032082P00LogK : Rat) * L2.lo)) = N3.frac (148749713960376415273979897492014415778281630238158842137548489950540941274241692544897108185717597018417030820812135907829387646489966772489156700111946546616526889153818379) (97373625428429748322378538009987285037171547786806982311569221210882411724363356055023129524786670301283509464519864441740256863072413415261815170400256000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (21998178877397874004820428272851271712911818972046999184647742837243189963534216125149034743938704956838627588790927790741148587355328755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (4420071283863253323674735838630321532257021337320299492828398601749880335769958027651598833964619376529812000877419107223473228591039782221713121390373109760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1021036466572411517768863978723604273951371928920989182843360077004222357562860304387519330645827075978386572202683813768622315804530189693215731041176188354560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((3108865179680483442458937312913709970232364958349899620192620047052628132227659041675830284527461367583080540389494375782418031148249288 : Int) * 4420071283863253323674735838630321532257021337320299492828398601749880335769958027651598833964619376529812000877419107223473228591039782221713121390373109760 + (9520226374754251924766449012994883448665061238371760729322272315869380976897365423651447508876008051652316045963164965200067165017399970958387 : Int) * 21998178877397874004820428272851271712911818972046999184647742837243189963534216125149034743938704956838627588790927790741148587355328755) * (1021036466572411517768863978723604273951371928920989182843360077004222357562860304387519330645827075978386572202683813768622315804530189693215731041176188354560 : Int) = (144296704550049219483997979572679450530087971598412378091130905671251484466157447391280278911378015573364133873857503343223254743335837055933546876722176066053 : Int) * 21998178877397874004820428272851271712911818972046999184647742837243189963534216125149034743938704956838627588790927790741148587355328755 * 4420071283863253323674735838630321532257021337320299492828398601749880335769958027651598833964619376529812000877419107223473228591039782221713121390373109760 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS002G032082P00LogY * q11EdgeS002G032082P00LogH0)) + ((2 : Rat) * ((q11EdgeS002G032082P00LogY * q11EdgeS002G032082P00LogP6) / ((1 : Rat) - (q11EdgeS002G032082P00LogY ^ 2))))) = N3.frac (144296704550049219483997979572679450530087971598412378091130905671251484466157447391280278911378015573364133873857503343223254743335837055933546876722176066053) (1021036466572411517768863978723604273951371928920989182843360077004222357562860304387519330645827075978386572202683813768622315804530189693215731041176188354560) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (1021036466572411517768863978723604273951371928920989182843360077004222357562860304387519330645827075978386572202683813768622315804530189693215731041176188354560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1266414727110 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1021036466572411517768863978723604273951371928920989182843360077004222357562860304387519330645827075978386572202683813768622315804530189693215731041176188354560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((144296704550049219483997979572679450530087971598412378091130905671251484466157447391280278911378015573364133873857503343223254743335837055933546876722176066053 : Int) * 1266414727110 + (1 : Int) * 1021036466572411517768863978723604273951371928920989182843360077004222357562860304387519330645827075978386572202683813768622315804530189693215731041176188354560) * (1021036466572411517768863978723604273951371928920989182843360077004222357562860304387519330645827075978386572202683813768622315804530189693215731041176188354560 : Int) = (144296704550855461266184491465420846035449976732739556018954386841794423950028830872386155313165842324094241368412937984660100576233806248758444891732765049349 : Int) * 1021036466572411517768863978723604273951371928920989182843360077004222357562860304387519330645827075978386572202683813768622315804530189693215731041176188354560 * 1266414727110 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS002G032082P00LogY * q11EdgeS002G032082P00LogH0)) + ((2 : Rat) * ((q11EdgeS002G032082P00LogY * q11EdgeS002G032082P00LogP6) / ((1 : Rat) - (q11EdgeS002G032082P00LogY ^ 2))))) + ((q11EdgeS002G032082P00LogUp - q11EdgeS002G032082P00LogDown) / q11EdgeS002G032082P00LogDown)) = N3.frac (144296704550855461266184491465420846035449976732739556018954386841794423950028830872386155313165842324094241368412937984660100576233806248758444891732765049349) (1021036466572411517768863978723604273951371928920989182843360077004222357562860304387519330645827075978386572202683813768622315804530189693215731041176188354560) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS002G032082P00LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (1021036466572411517768863978723604273951371928920989182843360077004222357562860304387519330645827075978386572202683813768622315804530189693215731041176188354560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (97373625428429748322378538009987285037171547786806982311569221210882411724363356055023129524786670301283509464519864441740256863072413415261815170400256000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((144296704550855461266184491465420846035449976732739556018954386841794423950028830872386155313165842324094241368412937984660100576233806248758444891732765049349 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 1021036466572411517768863978723604273951371928920989182843360077004222357562860304387519330645827075978386572202683813768622315804530189693215731041176188354560) * (97373625428429748322378538009987285037171547786806982311569221210882411724363356055023129524786670301283509464519864441740256863072413415261815170400256000000000000000000000 : Int) = (148749713960453723941049687501539281943475544339561856295226936985552410613552151232596011050148909038552361676331139982250970246083821605271175426976401973545660443811025141 : Int) * 1021036466572411517768863978723604273951371928920989182843360077004222357562860304387519330645827075978386572202683813768622315804530189693215731041176188354560 * 250000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS002G032082P00LogY * q11EdgeS002G032082P00LogH0)) + ((2 : Rat) * ((q11EdgeS002G032082P00LogY * q11EdgeS002G032082P00LogP6) / ((1 : Rat) - (q11EdgeS002G032082P00LogY ^ 2))))) + ((q11EdgeS002G032082P00LogUp - q11EdgeS002G032082P00LogDown) / q11EdgeS002G032082P00LogDown)) + ((q11EdgeS002G032082P00LogK : Rat) * L2.hi)) = N3.frac (148749713960453723941049687501539281943475544339561856295226936985552410613552151232596011050148909038552361676331139982250970246083821605271175426976401973545660443811025141) (97373625428429748322378538009987285037171547786806982311569221210882411724363356055023129524786670301283509464519864441740256863072413415261815170400256000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (97373625428429748322378538009987285037171547786806982311569221210882411724363356055023129524786670301283509464519864441740256863072413415261815170400256000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1679633878354 : Int) * 97373625428429748322378538009987285037171547786806982311569221210882411724363356055023129524786670301283509464519864441740256863072413415261815170400256000000000000000000000 ≤ (148749713960376415273979897492014415778281630238158842137548489950540941274241692544897108185717597018417030820812135907829387646489966772489156700111946546616526889153818379 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 44730896628597221539041500424773307741314213915272449480262756935242427867234916821609199740183142596347259558304798067005349848644389668327661099780721157188365140155695104 rfl
  have hInt114 : (148749713960376415273979897492014415778281630238158842137548489950540941274241692544897108185717597018417030820812135907829387646489966772489156700111946546616526889153818379 : Int) * 1099511627776 < ((1679633878354 : Int)+1) * 97373625428429748322378538009987285037171547786806982311569221210882411724363356055023129524786670301283509464519864441740256863072413415261815170400256000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 52642728799832526783337037585213977295857333871534532831306464275639983857128439233413929784603527704936249906215066374734907014428023746934154070619534842811634859844304895 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS002G032082P00LogY * q11EdgeS002G032082P00LogH0)) - ((2 : Rat) * ((q11EdgeS002G032082P00LogY * q11EdgeS002G032082P00LogP6) / ((1 : Rat) - (q11EdgeS002G032082P00LogY ^ 2))))) + ((q11EdgeS002G032082P00LogK : Rat) * L2.lo))) = N3.frac (1679633878354) 1099511627776 := root129_rdn_cert (1679633878354 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (97373625428429748322378538009987285037171547786806982311569221210882411724363356055023129524786670301283509464519864441740256863072413415261815170400256000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1679633878356 : Int)-1) * 97373625428429748322378538009987285037171547786806982311569221210882411724363356055023129524786670301283509464519864441740256863072413415261815170400256000000000000000000000 < (148749713960453723941049687501539281943475544339561856295226936985552410613552151232596011050148909038552361676331139982250970246083821605271175426976401973545660443811025141 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 32359049571265134783851104055693431026491088030268295825955051819117713275893077006767002017748989055082593263435463370742056664373673211118372908029124835634837716169916415 rfl
  have hInt118 : (148749713960453723941049687501539281943475544339561856295226936985552410613552151232596011050148909038552361676331139982250970246083821605271175426976401973545660443811025141 : Int) * 1099511627776 ≤ (1679633878356 : Int) * 97373625428429748322378538009987285037171547786806982311569221210882411724363356055023129524786670301283509464519864441740256863072413415261815170400256000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 65014575857164613538527433954293854010680459756538686485614169391764698448470279048256127507037681246200916201084401070998200198698740204143442262371131164365162283830083584 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS002G032082P00LogY * q11EdgeS002G032082P00LogH0)) + ((2 : Rat) * ((q11EdgeS002G032082P00LogY * q11EdgeS002G032082P00LogP6) / ((1 : Rat) - (q11EdgeS002G032082P00LogY ^ 2))))) + ((q11EdgeS002G032082P00LogUp - q11EdgeS002G032082P00LogDown) / q11EdgeS002G032082P00LogDown)) + ((q11EdgeS002G032082P00LogK : Rat) * L2.hi))) = N3.frac (1679633878356) 1099511627776 := root129_rup_cert (1679633878356 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS002G032082P00LogPositive.lo = N3.frac (839816939177) (549755813888) := rfl
  have hBridge121 : q11EdgeS002G032082P00LogPositive.hi = N3.frac (419908469589) (274877906944) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1679633878354 : Int) * 549755813888 = (839816939177 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS002G032082P00LogY * q11EdgeS002G032082P00LogH0)) - ((2 : Rat) * ((q11EdgeS002G032082P00LogY * q11EdgeS002G032082P00LogP6) / ((1 : Rat) - (q11EdgeS002G032082P00LogY ^ 2))))) + ((q11EdgeS002G032082P00LogK : Rat) * L2.lo))) = q11EdgeS002G032082P00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1679633878356 : Int) * 274877906944 = (419908469589 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS002G032082P00LogY * q11EdgeS002G032082P00LogH0)) + ((2 : Rat) * ((q11EdgeS002G032082P00LogY * q11EdgeS002G032082P00LogP6) / ((1 : Rat) - (q11EdgeS002G032082P00LogY ^ 2))))) + ((q11EdgeS002G032082P00LogUp - q11EdgeS002G032082P00LogDown) / q11EdgeS002G032082P00LogDown)) + ((q11EdgeS002G032082P00LogK : Rat) * L2.hi))) = q11EdgeS002G032082P00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS002G032082P00LogValue : QI := ⟨((839816939177 : Rat) / 549755813888), ((419908469589 : Rat) / 274877906944)⟩
theorem q11EdgeS002G032082P00LogValue_exact : logI q11EdgeS002G032082P00LogArgument = q11EdgeS002G032082P00LogValue := by
  refine q11LogI082_exact q11EdgeS002G032082P00LogArgument q11EdgeS002G032082P00LogK q11EdgeS002G032082P00LogPositive q11EdgeS002G032082P00LogValue q11EdgeS002G032082P00LogK_exact q11EdgeS002G032082P00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G032082P00LogArgument = N3.frac (116909852332913175926583896784147156438613681) (25375522585510466609490674353897242025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25375522585510466609490674353897242025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25375522585510466609490674353897242024999999 rfl
  have hInt7 : (0 : Int) * 25375522585510466609490674353897242025000000 < (116909852332913175926583896784147156438613681 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 116909852332913175926583896784147156438613680 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G032082P00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G032082P00LogPositive.lo = N3.frac (839816939177) (549755813888) := rfl
  have hBridge10 : q11EdgeS002G032082P00LogPositive.hi = N3.frac (419908469589) (274877906944) := rfl
  have hBridge11 : q11EdgeS002G032082P00LogValue.lo = N3.frac (839816939177) (549755813888) := rfl
  have hBridge12 : q11EdgeS002G032082P00LogValue.hi = N3.frac (419908469589) (274877906944) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (839816939177 : Int) * 549755813888 = (839816939177 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS002G032082P00LogPositive.lo = q11EdgeS002G032082P00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (419908469589 : Int) * 274877906944 = (419908469589 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS002G032082P00LogPositive.hi = q11EdgeS002G032082P00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G032082P00AtanMagnitude : Rat := ((10767027601300985134791 : Rat) / 990438774350000000000)
def q11EdgeS002G032082P00AtanReduced : Rat := ((990438774350000000000 : Rat) / 10767027601300985134791)
def q11EdgeS002G032082P00AtanRatio : Rat := ((990438774350000000000 : Rat) / 10767027601300985134791)
def q11EdgeS002G032082P00AtanDown : Rat := ((101142022601 : Rat) / 1099511627776)
def q11EdgeS002G032082P00AtanUp : Rat := ((50571011301 : Rat) / 549755813888)
def q11EdgeS002G032082P00AtanIndex : Nat := 0
theorem q11EdgeS002G032082P00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G032082P00AtanArgument = q11EdgeS002G032082P00AtanMagnitude := by
  have hBridge1 : q11EdgeS002G032082P00AtanArgument = N3.frac (10767027601300985134791) (990438774350000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (990438774350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 990438774349999999999 rfl
  have hInt5 : (0 : Int) * 990438774350000000000 ≤ (10767027601300985134791 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10767027601300985134791 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G032082P00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G032082P00AtanMagnitude = N3.frac (10767027601300985134791) (990438774350000000000) := rfl
  have hInt8 : (990438774350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (990438774350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (10767027601300985134791 : Int) * 990438774350000000000 = (10767027601300985134791 : Int) * 990438774350000000000 := rfl
  have hBridge11 : q11EdgeS002G032082P00AtanArgument = q11EdgeS002G032082P00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G032082P00AtanReduced_exact : q11AtanPArg082 q11EdgeS002G032082P00AtanMagnitude = q11EdgeS002G032082P00AtanReduced := by
  have hBridge1 : q11EdgeS002G032082P00AtanMagnitude = N3.frac (10767027601300985134791) (990438774350000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (990438774350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 990438774349999999999 rfl
  have hInt5 : (1 : Int) * 990438774350000000000 < (10767027601300985134791 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9776588826950985134790 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G032082P00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (990438774350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (10767027601300985134791 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (10767027601300985134791 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 990438774350000000000 * (10767027601300985134791 : Int) = (990438774350000000000 : Int) * 1 * (10767027601300985134791 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G032082P00AtanMagnitude) = N3.frac (990438774350000000000) (10767027601300985134791) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G032082P00AtanReduced = N3.frac (990438774350000000000) (10767027601300985134791) := rfl
  have hInt14 : (10767027601300985134791 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (10767027601300985134791 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (990438774350000000000 : Int) * 10767027601300985134791 = (990438774350000000000 : Int) * 10767027601300985134791 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G032082P00AtanMagnitude) = q11EdgeS002G032082P00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G032082P00AtanIndex_exact : atIdx q11EdgeS002G032082P00AtanReduced = q11EdgeS002G032082P00AtanIndex := by
  have hBridge1 : q11EdgeS002G032082P00AtanReduced = N3.frac (990438774350000000000) (10767027601300985134791) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (10767027601300985134791 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10767027601300985134790 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (990438774350000000000 : Int) * 8 < (1 : Int) * 10767027601300985134791 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2843517406500985134790 rfl
  have hBridge13 : q11EdgeS002G032082P00AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G032082P00AtanIndex]
theorem q11EdgeS002G032082P00AtanRatio_exact : (q11EdgeS002G032082P00AtanReduced - (q11EdgeS002G032082P00AtanIndex : Rat) / 4) / (1 + q11EdgeS002G032082P00AtanReduced * ((q11EdgeS002G032082P00AtanIndex : Rat) / 4)) = q11EdgeS002G032082P00AtanRatio := by
  have hBridge1 : q11EdgeS002G032082P00AtanReduced = N3.frac (990438774350000000000) (10767027601300985134791) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G032082P00AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G032082P00AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G032082P00AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G032082P00AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (10767027601300985134791 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (10767027601300985134791 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((990438774350000000000 : Int) * 1 - (0 : Int) * 10767027601300985134791) * (10767027601300985134791 : Int) = (990438774350000000000 : Int) * 10767027601300985134791 * 1 := rfl
  have hBridge16 : (q11EdgeS002G032082P00AtanReduced - ((q11EdgeS002G032082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (990438774350000000000) (10767027601300985134791) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (10767027601300985134791 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (990438774350000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 10767027601300985134791 * 1 := rfl
  have hBridge22 : (q11EdgeS002G032082P00AtanReduced * ((q11EdgeS002G032082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G032082P00AtanReduced * ((q11EdgeS002G032082P00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (10767027601300985134791 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (10767027601300985134791 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (990438774350000000000 : Int) * 1 * (10767027601300985134791 : Int) = (990438774350000000000 : Int) * 10767027601300985134791 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G032082P00AtanReduced - ((q11EdgeS002G032082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G032082P00AtanReduced * ((q11EdgeS002G032082P00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (990438774350000000000) (10767027601300985134791) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G032082P00AtanRatio = N3.frac (990438774350000000000) (10767027601300985134791) := rfl
  have hInt35 : (10767027601300985134791 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (10767027601300985134791 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (990438774350000000000 : Int) * 10767027601300985134791 = (990438774350000000000 : Int) * 10767027601300985134791 := rfl
  have hBridge38 : ((q11EdgeS002G032082P00AtanReduced - ((q11EdgeS002G032082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G032082P00AtanReduced * ((q11EdgeS002G032082P00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G032082P00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G032082P00AtanDown_exact : rdn q11EdgeS002G032082P00AtanRatio = q11EdgeS002G032082P00AtanDown := by
  have hBridge1 : q11EdgeS002G032082P00AtanRatio = N3.frac (990438774350000000000) (10767027601300985134791) := rfl
  have hInt2 : 0 < (10767027601300985134791 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (101142022601 : Int) * 10767027601300985134791 ≤ (990438774350000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1659800839003646588609 rfl
  have hInt4 : (990438774350000000000 : Int) * 1099511627776 < ((101142022601 : Int)+1) * 10767027601300985134791 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9107226762297338546181 rfl
  have hBridge5 : (rdn q11EdgeS002G032082P00AtanRatio) = N3.frac (101142022601) 1099511627776 := root129_rdn_cert (101142022601 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G032082P00AtanDown = N3.frac (101142022601) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (101142022601 : Int) * 1099511627776 = (101142022601 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G032082P00AtanRatio) = q11EdgeS002G032082P00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G032082P00AtanUp_exact : rup q11EdgeS002G032082P00AtanRatio = q11EdgeS002G032082P00AtanUp := by
  have hBridge1 : q11EdgeS002G032082P00AtanRatio = N3.frac (990438774350000000000) (10767027601300985134791) := rfl
  have hInt2 : 0 < (10767027601300985134791 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((101142022602 : Int)-1) * 10767027601300985134791 < (990438774350000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1659800839003646588608 rfl
  have hInt4 : (990438774350000000000 : Int) * 1099511627776 ≤ (101142022602 : Int) * 10767027601300985134791 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9107226762297338546182 rfl
  have hBridge5 : (rup q11EdgeS002G032082P00AtanRatio) = N3.frac (101142022602) 1099511627776 := root129_rup_cert (101142022602 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G032082P00AtanUp = N3.frac (50571011301) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (101142022602 : Int) * 549755813888 = (50571011301 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G032082P00AtanRatio) = q11EdgeS002G032082P00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G032082P00AtanH0 : Rat := ((8922385833860050517903824568876359323274619917308147469644210408783218393431586534739566719057737574532927621306644735608853 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS002G032082P00AtanH1 : Rat := ((2454614726532781227982515862649628957764084406399865730233481781930126202034833624603788769531086587 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS002G032082P00AtanH2 : Rat := ((1217072770828060467430172394364634388349396463570382450632273705204133775093 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS002G032082P00AtanH3 : Rat := ((143742999008654921409219850651197877350814195883935 : Rat) / (693 * 2 ^ 160))
def q11EdgeS002G032082P00AtanH4 : Rat := ((13206116637138530168521127 : Rat) / (99 * 2 ^ 80))
def q11EdgeS002G032082P00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G032082P00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G032082P00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G032082P00AtanP1 : Rat := ((10229708735821194805201 : Rat) / (1 * 2 ^ 80))
def q11EdgeS002G032082P00AtanP2 : Rat := ((104646940819736467569476947169559108336650401 : Rat) / (1 * 2 ^ 160))
def q11EdgeS002G032082P00AtanP3 : Rat := ((1070507724680621726874866609583444812214610188038523616178033535601 : Rat) / (1 * 2 ^ 240))
def q11EdgeS002G032082P00AtanP4 : Rat := ((10950982222929426547077876106956174418861968817518788391692662355531441516138108493460801 : Rat) / (1 * 2 ^ 320))
def q11EdgeS002G032082P00AtanP5 : Rat := ((112025358511723761750501582325475626240244519064811104500324707283259258794491359842609404471896881059524426001 : Rat) / (1 * 2 ^ 400))
def q11EdgeS002G032082P00AtanP6 : Rat := ((1145986788600881807946772109151665708441235786683203268692004954085881161398357266618091628457140810118703053128926446230592534431201 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS002G032082P00AtanH6_exact : hsum (-q11EdgeS002G032082P00AtanDown ^ 2) 6 0 = q11EdgeS002G032082P00AtanH6 := by
  have hBridge1 : q11EdgeS002G032082P00AtanDown = N3.frac (101142022601) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (101142022601 : Int) * (101142022601 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10229708735821194805201 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G032082P00AtanDown * q11EdgeS002G032082P00AtanDown) = N3.frac (10229708735821194805201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G032082P00AtanDown ^ 2) = (q11EdgeS002G032082P00AtanDown * q11EdgeS002G032082P00AtanDown) := pow_two q11EdgeS002G032082P00AtanDown
  have hBridge8 : (q11EdgeS002G032082P00AtanDown ^ 2) = N3.frac (10229708735821194805201) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G032082P00AtanDown ^ 2)) = N3.frac (-10229708735821194805201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10229708735821194805201) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G032082P00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G032082P00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G032082P00AtanH5_exact : hsum (-q11EdgeS002G032082P00AtanDown ^ 2) 5 1 = q11EdgeS002G032082P00AtanH5 := by
  have hBridge1 : q11EdgeS002G032082P00AtanDown = N3.frac (101142022601) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (101142022601 : Int) * (101142022601 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10229708735821194805201 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G032082P00AtanDown * q11EdgeS002G032082P00AtanDown) = N3.frac (10229708735821194805201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G032082P00AtanDown ^ 2) = (q11EdgeS002G032082P00AtanDown * q11EdgeS002G032082P00AtanDown) := pow_two q11EdgeS002G032082P00AtanDown
  have hBridge8 : (q11EdgeS002G032082P00AtanDown ^ 2) = N3.frac (10229708735821194805201) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G032082P00AtanDown ^ 2)) = N3.frac (-10229708735821194805201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10229708735821194805201) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G032082P00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G032082P00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-10229708735821194805201 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G032082P00AtanDown ^ 2)) * q11EdgeS002G032082P00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G032082P00AtanDown ^ 2)) * q11EdgeS002G032082P00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G032082P00AtanDown ^ 2)) * q11EdgeS002G032082P00AtanH6)) = q11EdgeS002G032082P00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G032082P00AtanDown ^ 2) 5 0 q11EdgeS002G032082P00AtanH6 q11EdgeS002G032082P00AtanH5 q11EdgeS002G032082P00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_46fb61c6b0526504 : q11EdgeS002G032082P00AtanH4 = N3.frac (13206116637138530168521127) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G032082P00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G032082P00AtanH4_exact : hsum (-q11EdgeS002G032082P00AtanDown ^ 2) 4 2 = q11EdgeS002G032082P00AtanH4 := by
  have hBridge1 : q11EdgeS002G032082P00AtanDown = N3.frac (101142022601) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (101142022601 : Int) * (101142022601 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10229708735821194805201 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G032082P00AtanDown * q11EdgeS002G032082P00AtanDown) = N3.frac (10229708735821194805201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G032082P00AtanDown ^ 2) = (q11EdgeS002G032082P00AtanDown * q11EdgeS002G032082P00AtanDown) := pow_two q11EdgeS002G032082P00AtanDown
  have hBridge8 : (q11EdgeS002G032082P00AtanDown ^ 2) = N3.frac (10229708735821194805201) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G032082P00AtanDown ^ 2)) = N3.frac (-10229708735821194805201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10229708735821194805201) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G032082P00AtanH4 = N3.frac (13206116637138530168521127) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_46fb61c6b0526504
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G032082P00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-10229708735821194805201 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-10229708735821194805201 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G032082P00AtanDown ^ 2)) * q11EdgeS002G032082P00AtanH5) = N3.frac (-10229708735821194805201) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-10229708735821194805201 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13206116637138530168521127 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G032082P00AtanDown ^ 2)) * q11EdgeS002G032082P00AtanH5)) = N3.frac (13206116637138530168521127) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13206116637138530168521127 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13206116637138530168521127 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G032082P00AtanDown ^ 2)) * q11EdgeS002G032082P00AtanH5)) = q11EdgeS002G032082P00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G032082P00AtanDown ^ 2) 4 1 q11EdgeS002G032082P00AtanH5 q11EdgeS002G032082P00AtanH4 q11EdgeS002G032082P00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_41183b257bfd7529 : q11EdgeS002G032082P00AtanH3 = N3.frac (143742999008654921409219850651197877350814195883935) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G032082P00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G032082P00AtanH3_exact : hsum (-q11EdgeS002G032082P00AtanDown ^ 2) 3 3 = q11EdgeS002G032082P00AtanH3 := by
  have hBridge1 : q11EdgeS002G032082P00AtanDown = N3.frac (101142022601) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (101142022601 : Int) * (101142022601 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10229708735821194805201 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G032082P00AtanDown * q11EdgeS002G032082P00AtanDown) = N3.frac (10229708735821194805201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G032082P00AtanDown ^ 2) = (q11EdgeS002G032082P00AtanDown * q11EdgeS002G032082P00AtanDown) := pow_two q11EdgeS002G032082P00AtanDown
  have hBridge8 : (q11EdgeS002G032082P00AtanDown ^ 2) = N3.frac (10229708735821194805201) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G032082P00AtanDown ^ 2)) = N3.frac (-10229708735821194805201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10229708735821194805201) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G032082P00AtanH3 = N3.frac (143742999008654921409219850651197877350814195883935) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_41183b257bfd7529
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G032082P00AtanH4 = N3.frac (13206116637138530168521127) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_46fb61c6b0526504
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-10229708735821194805201 : Int) * (13206116637138530168521127 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-135094726729209641849278255387734513589017981527 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G032082P00AtanDown ^ 2)) * q11EdgeS002G032082P00AtanH4) = N3.frac (-135094726729209641849278255387734513589017981527) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-135094726729209641849278255387734513589017981527 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (143742999008654921409219850651197877350814195883935 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G032082P00AtanDown ^ 2)) * q11EdgeS002G032082P00AtanH4)) = N3.frac (143742999008654921409219850651197877350814195883935) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (143742999008654921409219850651197877350814195883935 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (143742999008654921409219850651197877350814195883935 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G032082P00AtanDown ^ 2)) * q11EdgeS002G032082P00AtanH4)) = q11EdgeS002G032082P00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G032082P00AtanDown ^ 2) 3 2 q11EdgeS002G032082P00AtanH4 q11EdgeS002G032082P00AtanH3 q11EdgeS002G032082P00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_0bdfe07814553d4e : q11EdgeS002G032082P00AtanH2 = N3.frac (1217072770828060467430172394364634388349396463570382450632273705204133775093) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G032082P00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G032082P00AtanH2_exact : hsum (-q11EdgeS002G032082P00AtanDown ^ 2) 2 4 = q11EdgeS002G032082P00AtanH2 := by
  have hBridge1 : q11EdgeS002G032082P00AtanDown = N3.frac (101142022601) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (101142022601 : Int) * (101142022601 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10229708735821194805201 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G032082P00AtanDown * q11EdgeS002G032082P00AtanDown) = N3.frac (10229708735821194805201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G032082P00AtanDown ^ 2) = (q11EdgeS002G032082P00AtanDown * q11EdgeS002G032082P00AtanDown) := pow_two q11EdgeS002G032082P00AtanDown
  have hBridge8 : (q11EdgeS002G032082P00AtanDown ^ 2) = N3.frac (10229708735821194805201) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G032082P00AtanDown ^ 2)) = N3.frac (-10229708735821194805201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10229708735821194805201) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G032082P00AtanH2 = N3.frac (1217072770828060467430172394364634388349396463570382450632273705204133775093) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_0bdfe07814553d4e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G032082P00AtanH3 = N3.frac (143742999008654921409219850651197877350814195883935) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_41183b257bfd7529
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-10229708735821194805201 : Int) * (143742999008654921409219850651197877350814195883935 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-1470449012671974594210554730041628623809975392884297469199878458330345935 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G032082P00AtanDown ^ 2)) * q11EdgeS002G032082P00AtanH3) = N3.frac (-1470449012671974594210554730041628623809975392884297469199878458330345935) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-1470449012671974594210554730041628623809975392884297469199878458330345935 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1217072770828060467430172394364634388349396463570382450632273705204133775093 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G032082P00AtanDown ^ 2)) * q11EdgeS002G032082P00AtanH3)) = N3.frac (1217072770828060467430172394364634388349396463570382450632273705204133775093) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1217072770828060467430172394364634388349396463570382450632273705204133775093 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1217072770828060467430172394364634388349396463570382450632273705204133775093 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G032082P00AtanDown ^ 2)) * q11EdgeS002G032082P00AtanH3)) = q11EdgeS002G032082P00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G032082P00AtanDown ^ 2) 2 3 q11EdgeS002G032082P00AtanH3 q11EdgeS002G032082P00AtanH2 q11EdgeS002G032082P00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_3890a0b725ff39da : q11EdgeS002G032082P00AtanH1 = N3.frac (2454614726532781227982515862649628957764084406399865730233481781930126202034833624603788769531086587) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G032082P00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G032082P00AtanH1_exact : hsum (-q11EdgeS002G032082P00AtanDown ^ 2) 1 5 = q11EdgeS002G032082P00AtanH1 := by
  have hBridge1 : q11EdgeS002G032082P00AtanDown = N3.frac (101142022601) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (101142022601 : Int) * (101142022601 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10229708735821194805201 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G032082P00AtanDown * q11EdgeS002G032082P00AtanDown) = N3.frac (10229708735821194805201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G032082P00AtanDown ^ 2) = (q11EdgeS002G032082P00AtanDown * q11EdgeS002G032082P00AtanDown) := pow_two q11EdgeS002G032082P00AtanDown
  have hBridge8 : (q11EdgeS002G032082P00AtanDown ^ 2) = N3.frac (10229708735821194805201) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G032082P00AtanDown ^ 2)) = N3.frac (-10229708735821194805201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10229708735821194805201) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G032082P00AtanH1 = N3.frac (2454614726532781227982515862649628957764084406399865730233481781930126202034833624603788769531086587) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_3890a0b725ff39da
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G032082P00AtanH2 = N3.frac (1217072770828060467430172394364634388349396463570382450632273705204133775093) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_0bdfe07814553d4e
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-10229708735821194805201 : Int) * (1217072770828060467430172394364634388349396463570382450632273705204133775093 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-12450299955869917183734207976203734602039316922068219055351275104537581241806210672732440880658693 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G032082P00AtanDown ^ 2)) * q11EdgeS002G032082P00AtanH2) = N3.frac (-12450299955869917183734207976203734602039316922068219055351275104537581241806210672732440880658693) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-12450299955869917183734207976203734602039316922068219055351275104537581241806210672732440880658693 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2454614726532781227982515862649628957764084406399865730233481781930126202034833624603788769531086587 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G032082P00AtanDown ^ 2)) * q11EdgeS002G032082P00AtanH2)) = N3.frac (2454614726532781227982515862649628957764084406399865730233481781930126202034833624603788769531086587) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2454614726532781227982515862649628957764084406399865730233481781930126202034833624603788769531086587 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2454614726532781227982515862649628957764084406399865730233481781930126202034833624603788769531086587 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G032082P00AtanDown ^ 2)) * q11EdgeS002G032082P00AtanH2)) = q11EdgeS002G032082P00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G032082P00AtanDown ^ 2) 1 4 q11EdgeS002G032082P00AtanH2 q11EdgeS002G032082P00AtanH1 q11EdgeS002G032082P00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_b5b220a851637ac5 : q11EdgeS002G032082P00AtanH0 = N3.frac (8922385833860050517903824568876359323274619917308147469644210408783218393431586534739566719057737574532927621306644735608853) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G032082P00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G032082P00AtanH0_exact : hsum (-q11EdgeS002G032082P00AtanDown ^ 2) 0 6 = q11EdgeS002G032082P00AtanH0 := by
  have hBridge1 : q11EdgeS002G032082P00AtanDown = N3.frac (101142022601) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (101142022601 : Int) * (101142022601 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10229708735821194805201 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G032082P00AtanDown * q11EdgeS002G032082P00AtanDown) = N3.frac (10229708735821194805201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G032082P00AtanDown ^ 2) = (q11EdgeS002G032082P00AtanDown * q11EdgeS002G032082P00AtanDown) := pow_two q11EdgeS002G032082P00AtanDown
  have hBridge8 : (q11EdgeS002G032082P00AtanDown ^ 2) = N3.frac (10229708735821194805201) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G032082P00AtanDown ^ 2)) = N3.frac (-10229708735821194805201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10229708735821194805201) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G032082P00AtanH0 = N3.frac (8922385833860050517903824568876359323274619917308147469644210408783218393431586534739566719057737574532927621306644735608853) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_b5b220a851637ac5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G032082P00AtanH1 = N3.frac (2454614726532781227982515862649628957764084406399865730233481781930126202034833624603788769531086587) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_3890a0b725ff39da
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-10229708735821194805201 : Int) * (2454614726532781227982515862649628957764084406399865730233481781930126202034833624603788769531086587 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-25109993711087745253935362114076821277810654845112002314024261630125616856768204652154430057940011392476869578925328938987 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G032082P00AtanDown ^ 2)) * q11EdgeS002G032082P00AtanH1) = N3.frac (-25109993711087745253935362114076821277810654845112002314024261630125616856768204652154430057940011392476869578925328938987) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-25109993711087745253935362114076821277810654845112002314024261630125616856768204652154430057940011392476869578925328938987 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8922385833860050517903824568876359323274619917308147469644210408783218393431586534739566719057737574532927621306644735608853 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G032082P00AtanDown ^ 2)) * q11EdgeS002G032082P00AtanH1)) = N3.frac (8922385833860050517903824568876359323274619917308147469644210408783218393431586534739566719057737574532927621306644735608853) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8922385833860050517903824568876359323274619917308147469644210408783218393431586534739566719057737574532927621306644735608853 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8922385833860050517903824568876359323274619917308147469644210408783218393431586534739566719057737574532927621306644735608853 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G032082P00AtanDown ^ 2)) * q11EdgeS002G032082P00AtanH1)) = q11EdgeS002G032082P00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G032082P00AtanDown ^ 2) 0 5 q11EdgeS002G032082P00AtanH1 q11EdgeS002G032082P00AtanH0 q11EdgeS002G032082P00AtanH1_exact hBridge33
theorem q11EdgeS002G032082P00AtanP0_exact : (q11EdgeS002G032082P00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G032082P00AtanP0 := by
  have hBridge1 : q11EdgeS002G032082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G032082P00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_9d892d48712b9173 : q11EdgeS002G032082P00AtanP1 = N3.frac (10229708735821194805201) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G032082P00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G032082P00AtanP1_exact : (q11EdgeS002G032082P00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G032082P00AtanP1 := by
  have hBridge1 : q11EdgeS002G032082P00AtanP1 = N3.frac (10229708735821194805201) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_9d892d48712b9173
  have hBridge2 : q11EdgeS002G032082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G032082P00AtanDown = N3.frac (101142022601) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (101142022601 : Int) * (101142022601 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10229708735821194805201 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G032082P00AtanDown * q11EdgeS002G032082P00AtanDown) = N3.frac (10229708735821194805201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G032082P00AtanDown ^ 2) = (q11EdgeS002G032082P00AtanDown * q11EdgeS002G032082P00AtanDown) := pow_two q11EdgeS002G032082P00AtanDown
  have hBridge10 : (q11EdgeS002G032082P00AtanDown ^ 2) = N3.frac (10229708735821194805201) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (10229708735821194805201 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10229708735821194805201 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G032082P00AtanP0 * (q11EdgeS002G032082P00AtanDown ^ 2)) = N3.frac (10229708735821194805201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10229708735821194805201 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (10229708735821194805201 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G032082P00AtanP0 * (q11EdgeS002G032082P00AtanDown ^ 2)) = q11EdgeS002G032082P00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G032082P00AtanDown ^ 2) 0 q11EdgeS002G032082P00AtanP0 q11EdgeS002G032082P00AtanP1 q11EdgeS002G032082P00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_516a7faf761261a5 : q11EdgeS002G032082P00AtanP2 = N3.frac (104646940819736467569476947169559108336650401) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G032082P00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G032082P00AtanP2_exact : (q11EdgeS002G032082P00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G032082P00AtanP2 := by
  have hBridge1 : q11EdgeS002G032082P00AtanP2 = N3.frac (104646940819736467569476947169559108336650401) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_516a7faf761261a5
  have hBridge2 : q11EdgeS002G032082P00AtanP1 = N3.frac (10229708735821194805201) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_9d892d48712b9173
  have hBridge3 : q11EdgeS002G032082P00AtanDown = N3.frac (101142022601) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (101142022601 : Int) * (101142022601 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10229708735821194805201 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G032082P00AtanDown * q11EdgeS002G032082P00AtanDown) = N3.frac (10229708735821194805201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G032082P00AtanDown ^ 2) = (q11EdgeS002G032082P00AtanDown * q11EdgeS002G032082P00AtanDown) := pow_two q11EdgeS002G032082P00AtanDown
  have hBridge10 : (q11EdgeS002G032082P00AtanDown ^ 2) = N3.frac (10229708735821194805201) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (10229708735821194805201 : Int) * (10229708735821194805201 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (104646940819736467569476947169559108336650401 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G032082P00AtanP1 * (q11EdgeS002G032082P00AtanDown ^ 2)) = N3.frac (104646940819736467569476947169559108336650401) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (104646940819736467569476947169559108336650401 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (104646940819736467569476947169559108336650401 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G032082P00AtanP1 * (q11EdgeS002G032082P00AtanDown ^ 2)) = q11EdgeS002G032082P00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G032082P00AtanDown ^ 2) 1 q11EdgeS002G032082P00AtanP1 q11EdgeS002G032082P00AtanP2 q11EdgeS002G032082P00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_c175f0d8c134c94e : q11EdgeS002G032082P00AtanP3 = N3.frac (1070507724680621726874866609583444812214610188038523616178033535601) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G032082P00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G032082P00AtanP3_exact : (q11EdgeS002G032082P00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G032082P00AtanP3 := by
  have hBridge1 : q11EdgeS002G032082P00AtanP3 = N3.frac (1070507724680621726874866609583444812214610188038523616178033535601) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_c175f0d8c134c94e
  have hBridge2 : q11EdgeS002G032082P00AtanP2 = N3.frac (104646940819736467569476947169559108336650401) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_516a7faf761261a5
  have hBridge3 : q11EdgeS002G032082P00AtanDown = N3.frac (101142022601) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (101142022601 : Int) * (101142022601 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10229708735821194805201 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G032082P00AtanDown * q11EdgeS002G032082P00AtanDown) = N3.frac (10229708735821194805201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G032082P00AtanDown ^ 2) = (q11EdgeS002G032082P00AtanDown * q11EdgeS002G032082P00AtanDown) := pow_two q11EdgeS002G032082P00AtanDown
  have hBridge10 : (q11EdgeS002G032082P00AtanDown ^ 2) = N3.frac (10229708735821194805201) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (104646940819736467569476947169559108336650401 : Int) * (10229708735821194805201 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (1070507724680621726874866609583444812214610188038523616178033535601 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G032082P00AtanP2 * (q11EdgeS002G032082P00AtanDown ^ 2)) = N3.frac (1070507724680621726874866609583444812214610188038523616178033535601) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1070507724680621726874866609583444812214610188038523616178033535601 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (1070507724680621726874866609583444812214610188038523616178033535601 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G032082P00AtanP2 * (q11EdgeS002G032082P00AtanDown ^ 2)) = q11EdgeS002G032082P00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G032082P00AtanDown ^ 2) 2 q11EdgeS002G032082P00AtanP2 q11EdgeS002G032082P00AtanP3 q11EdgeS002G032082P00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_436cd10a24e59234 : q11EdgeS002G032082P00AtanP4 = N3.frac (10950982222929426547077876106956174418861968817518788391692662355531441516138108493460801) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G032082P00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G032082P00AtanP4_exact : (q11EdgeS002G032082P00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G032082P00AtanP4 := by
  have hBridge1 : q11EdgeS002G032082P00AtanP4 = N3.frac (10950982222929426547077876106956174418861968817518788391692662355531441516138108493460801) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_436cd10a24e59234
  have hBridge2 : q11EdgeS002G032082P00AtanP3 = N3.frac (1070507724680621726874866609583444812214610188038523616178033535601) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_c175f0d8c134c94e
  have hBridge3 : q11EdgeS002G032082P00AtanDown = N3.frac (101142022601) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (101142022601 : Int) * (101142022601 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10229708735821194805201 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G032082P00AtanDown * q11EdgeS002G032082P00AtanDown) = N3.frac (10229708735821194805201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G032082P00AtanDown ^ 2) = (q11EdgeS002G032082P00AtanDown * q11EdgeS002G032082P00AtanDown) := pow_two q11EdgeS002G032082P00AtanDown
  have hBridge10 : (q11EdgeS002G032082P00AtanDown ^ 2) = N3.frac (10229708735821194805201) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1070507724680621726874866609583444812214610188038523616178033535601 : Int) * (10229708735821194805201 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (10950982222929426547077876106956174418861968817518788391692662355531441516138108493460801 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G032082P00AtanP3 * (q11EdgeS002G032082P00AtanDown ^ 2)) = N3.frac (10950982222929426547077876106956174418861968817518788391692662355531441516138108493460801) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10950982222929426547077876106956174418861968817518788391692662355531441516138108493460801 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (10950982222929426547077876106956174418861968817518788391692662355531441516138108493460801 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G032082P00AtanP3 * (q11EdgeS002G032082P00AtanDown ^ 2)) = q11EdgeS002G032082P00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G032082P00AtanDown ^ 2) 3 q11EdgeS002G032082P00AtanP3 q11EdgeS002G032082P00AtanP4 q11EdgeS002G032082P00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_058eb674d3ecbd4b : q11EdgeS002G032082P00AtanP5 = N3.frac (112025358511723761750501582325475626240244519064811104500324707283259258794491359842609404471896881059524426001) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G032082P00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G032082P00AtanP5_exact : (q11EdgeS002G032082P00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G032082P00AtanP5 := by
  have hBridge1 : q11EdgeS002G032082P00AtanP5 = N3.frac (112025358511723761750501582325475626240244519064811104500324707283259258794491359842609404471896881059524426001) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_058eb674d3ecbd4b
  have hBridge2 : q11EdgeS002G032082P00AtanP4 = N3.frac (10950982222929426547077876106956174418861968817518788391692662355531441516138108493460801) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_436cd10a24e59234
  have hBridge3 : q11EdgeS002G032082P00AtanDown = N3.frac (101142022601) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (101142022601 : Int) * (101142022601 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10229708735821194805201 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G032082P00AtanDown * q11EdgeS002G032082P00AtanDown) = N3.frac (10229708735821194805201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G032082P00AtanDown ^ 2) = (q11EdgeS002G032082P00AtanDown * q11EdgeS002G032082P00AtanDown) := pow_two q11EdgeS002G032082P00AtanDown
  have hBridge10 : (q11EdgeS002G032082P00AtanDown ^ 2) = N3.frac (10229708735821194805201) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (10950982222929426547077876106956174418861968817518788391692662355531441516138108493460801 : Int) * (10229708735821194805201 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (112025358511723761750501582325475626240244519064811104500324707283259258794491359842609404471896881059524426001 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G032082P00AtanP4 * (q11EdgeS002G032082P00AtanDown ^ 2)) = N3.frac (112025358511723761750501582325475626240244519064811104500324707283259258794491359842609404471896881059524426001) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (112025358511723761750501582325475626240244519064811104500324707283259258794491359842609404471896881059524426001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (112025358511723761750501582325475626240244519064811104500324707283259258794491359842609404471896881059524426001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G032082P00AtanP4 * (q11EdgeS002G032082P00AtanDown ^ 2)) = q11EdgeS002G032082P00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G032082P00AtanDown ^ 2) 4 q11EdgeS002G032082P00AtanP4 q11EdgeS002G032082P00AtanP5 q11EdgeS002G032082P00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_6d188002f13cdf6c : q11EdgeS002G032082P00AtanP6 = N3.frac (1145986788600881807946772109151665708441235786683203268692004954085881161398357266618091628457140810118703053128926446230592534431201) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS002G032082P00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G032082P00AtanP6_exact : (q11EdgeS002G032082P00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G032082P00AtanP6 := by
  have hBridge1 : q11EdgeS002G032082P00AtanP6 = N3.frac (1145986788600881807946772109151665708441235786683203268692004954085881161398357266618091628457140810118703053128926446230592534431201) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_6d188002f13cdf6c
  have hBridge2 : q11EdgeS002G032082P00AtanP5 = N3.frac (112025358511723761750501582325475626240244519064811104500324707283259258794491359842609404471896881059524426001) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_058eb674d3ecbd4b
  have hBridge3 : q11EdgeS002G032082P00AtanDown = N3.frac (101142022601) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (101142022601 : Int) * (101142022601 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10229708735821194805201 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G032082P00AtanDown * q11EdgeS002G032082P00AtanDown) = N3.frac (10229708735821194805201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G032082P00AtanDown ^ 2) = (q11EdgeS002G032082P00AtanDown * q11EdgeS002G032082P00AtanDown) := pow_two q11EdgeS002G032082P00AtanDown
  have hBridge10 : (q11EdgeS002G032082P00AtanDown ^ 2) = N3.frac (10229708735821194805201) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (112025358511723761750501582325475626240244519064811104500324707283259258794491359842609404471896881059524426001 : Int) * (10229708735821194805201 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (1145986788600881807946772109151665708441235786683203268692004954085881161398357266618091628457140810118703053128926446230592534431201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G032082P00AtanP5 * (q11EdgeS002G032082P00AtanDown ^ 2)) = N3.frac (1145986788600881807946772109151665708441235786683203268692004954085881161398357266618091628457140810118703053128926446230592534431201) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1145986788600881807946772109151665708441235786683203268692004954085881161398357266618091628457140810118703053128926446230592534431201 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (1145986788600881807946772109151665708441235786683203268692004954085881161398357266618091628457140810118703053128926446230592534431201 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G032082P00AtanP5 * (q11EdgeS002G032082P00AtanDown ^ 2)) = q11EdgeS002G032082P00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G032082P00AtanDown ^ 2) 5 q11EdgeS002G032082P00AtanP5 q11EdgeS002G032082P00AtanP6 q11EdgeS002G032082P00AtanP5_exact hBridge19
def q11EdgeS002G032082P00AtanSeries : QI := ⟨((14182592976171934695076814973215542662813850353643811797308076216167204789278913783168431486360821516657716090777494181834739773201242566808152530310706853075599 : Rat) / (45045 * 2 ^ 520)), ((14182592976313357096957993549611252733440740412375555724459090223797271342741803569190435417480552903142014930760286262570991683455541262798155253569724200494449 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS002G032082P00AtanShifted : QI := ⟨((14182592976171934695076814973215542662813850353643811797308076216167204789278913783168431486360821516657716090777494181834739773201242566808152530310706853075599 : Rat) / (45045 * 2 ^ 520)), ((14182592976313357096957993549611252733440740412375555724459090223797271342741803569190435417480552903142014930760286262570991683455541262798155253569724200494449 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS002G032082P00AtanPositive : QI := ⟨((4361763102461024917439944495577137523465950565541062974914136928290050329359473679192863092130146367866190366062449680341186779305334075049168342485289711689139164579974124307 : Rat) / (859165191650390625 * 2 ^ 520)), ((4361763102463722335703460742428050921391428344213630291366750154043213753543859432868696525526678425221192780527720297479260370368277950059004694321163037761263521665410624749 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS002G032082P00AtanValue : QI := ⟨((813125322813 : Rat) / 549755813888), ((406562661407 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_22cbb978c9845de4 : q11EdgeS002G032082P00AtanSeries.lo = N3.frac (14182592976171934695076814973215542662813850353643811797308076216167204789278913783168431486360821516657716090777494181834739773201242566808152530310706853075599) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G032082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c14ff82126c42e99 : q11EdgeS002G032082P00AtanSeries.hi = N3.frac (14182592976313357096957993549611252733440740412375555724459090223797271342741803569190435417480552903142014930760286262570991683455541262798155253569724200494449) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G032082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G032082P00AtanSeries_exact : atser q11EdgeS002G032082P00AtanRatio = q11EdgeS002G032082P00AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G032082P00AtanRatio q11EdgeS002G032082P00AtanDown q11EdgeS002G032082P00AtanUp q11EdgeS002G032082P00AtanH0 q11EdgeS002G032082P00AtanP6 q11EdgeS002G032082P00AtanSeries
    q11EdgeS002G032082P00AtanDown_exact q11EdgeS002G032082P00AtanUp_exact q11EdgeS002G032082P00AtanH0_exact q11EdgeS002G032082P00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G032082P00AtanDown = N3.frac (101142022601) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G032082P00AtanUp = N3.frac (50571011301) (549755813888) := rfl
  have hBridge6 : q11EdgeS002G032082P00AtanH0 = N3.frac (8922385833860050517903824568876359323274619917308147469644210408783218393431586534739566719057737574532927621306644735608853) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_b5b220a851637ac5
  have hBridge7 : q11EdgeS002G032082P00AtanP6 = N3.frac (1145986788600881807946772109151665708441235786683203268692004954085881161398357266618091628457140810118703053128926446230592534431201) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_6d188002f13cdf6c
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (101142022601 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 101142022601 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G032082P00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (101142022601 : Int) * (8922385833860050517903824568876359323274619917308147469644210408783218393431586534739566719057737574532927621306644735608853 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (902428149663115460552830379689631815849238673006065402456195690593951723657976435243916528747885111187336287492893831000428279621686653 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G032082P00AtanDown * q11EdgeS002G032082P00AtanH0) = N3.frac (902428149663115460552830379689631815849238673006065402456195690593951723657976435243916528747885111187336287492893831000428279621686653) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (101142022601 : Int) * (1145986788600881807946772109151665708441235786683203268692004954085881161398357266618091628457140810118703053128926446230592534431201 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (115907421673117796987882166068814212019960146417082559829123840774158159721152779424559606320901030576865313692373582391521201375062402221573801 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G032082P00AtanDown * q11EdgeS002G032082P00AtanP6) = N3.frac (115907421673117796987882166068814212019960146417082559829123840774158159721152779424559606320901030576865313692373582391521201375062402221573801) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (115907421673117796987882166068814212019960146417082559829123840774158159721152779424559606320901030576865313692373582391521201375062402221573801 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (115907421673117796987882166068814212019960146417082559829123840774158159721152779424559606320901030576865313692373582391521201375062402221573801 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G032082P00AtanDown * q11EdgeS002G032082P00AtanP6) / (13 : Rat)) = N3.frac (115907421673117796987882166068814212019960146417082559829123840774158159721152779424559606320901030576865313692373582391521201375062402221573801) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((902428149663115460552830379689631815849238673006065402456195690593951723657976435243916528747885111187336287492893831000428279621686653 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (115907421673117796987882166068814212019960146417082559829123840774158159721152779424559606320901030576865313692373582391521201375062402221573801 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (14182592976171934695076814973215542662813850353643811797308076216167204789278913783168431486360821516657716090777494181834739773201242566808152530310706853075599 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G032082P00AtanDown * q11EdgeS002G032082P00AtanH0) - ((q11EdgeS002G032082P00AtanDown * q11EdgeS002G032082P00AtanP6) / (13 : Rat))) = N3.frac (14182592976171934695076814973215542662813850353643811797308076216167204789278913783168431486360821516657716090777494181834739773201242566808152530310706853075599) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((902428149663115460552830379689631815849238673006065402456195690593951723657976435243916528747885111187336287492893831000428279621686653 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (115907421673117796987882166068814212019960146417082559829123840774158159721152779424559606320901030576865313692373582391521201375062402221573801 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (14182592976172737933509009679548668686224707236133110121122746598306820617495478699215299075122233714729519934919391858458627922127215808733681712758102359516529 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G032082P00AtanDown * q11EdgeS002G032082P00AtanH0) + ((q11EdgeS002G032082P00AtanDown * q11EdgeS002G032082P00AtanP6) / (13 : Rat))) = N3.frac (14182592976172737933509009679548668686224707236133110121122746598306820617495478699215299075122233714729519934919391858458627922127215808733681712758102359516529) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((50571011301 : Int) * 1099511627776 - (101142022601 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS002G032082P00AtanUp - q11EdgeS002G032082P00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((14182592976172737933509009679548668686224707236133110121122746598306820617495478699215299075122233714729519934919391858458627922127215808733681712758102359516529 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (14182592976313357096957993549611252733440740412375555724459090223797271342741803569190435417480552903142014930760286262570991683455541262798155253569724200494449 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G032082P00AtanDown * q11EdgeS002G032082P00AtanH0) + ((q11EdgeS002G032082P00AtanDown * q11EdgeS002G032082P00AtanP6) / (13 : Rat))) + (q11EdgeS002G032082P00AtanUp - q11EdgeS002G032082P00AtanDown)) = N3.frac (14182592976313357096957993549611252733440740412375555724459090223797271342741803569190435417480552903142014930760286262570991683455541262798155253569724200494449) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G032082P00AtanSeries.lo = N3.frac (14182592976171934695076814973215542662813850353643811797308076216167204789278913783168431486360821516657716090777494181834739773201242566808152530310706853075599) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_22cbb978c9845de4
  have hBridge52 : q11EdgeS002G032082P00AtanSeries.hi = N3.frac (14182592976313357096957993549611252733440740412375555724459090223797271342741803569190435417480552903142014930760286262570991683455541262798155253569724200494449) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c14ff82126c42e99
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (14182592976171934695076814973215542662813850353643811797308076216167204789278913783168431486360821516657716090777494181834739773201242566808152530310706853075599 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (14182592976171934695076814973215542662813850353643811797308076216167204789278913783168431486360821516657716090777494181834739773201242566808152530310706853075599 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G032082P00AtanDown * q11EdgeS002G032082P00AtanH0) - ((q11EdgeS002G032082P00AtanDown * q11EdgeS002G032082P00AtanP6) / (13 : Rat))) = q11EdgeS002G032082P00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (14182592976313357096957993549611252733440740412375555724459090223797271342741803569190435417480552903142014930760286262570991683455541262798155253569724200494449 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (14182592976313357096957993549611252733440740412375555724459090223797271342741803569190435417480552903142014930760286262570991683455541262798155253569724200494449 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G032082P00AtanDown * q11EdgeS002G032082P00AtanH0) + ((q11EdgeS002G032082P00AtanDown * q11EdgeS002G032082P00AtanP6) / (13 : Rat))) + (q11EdgeS002G032082P00AtanUp - q11EdgeS002G032082P00AtanDown)) = q11EdgeS002G032082P00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_7d7adee50ec7bfe1 : q11EdgeS002G032082P00AtanShifted.lo = N3.frac (14182592976171934695076814973215542662813850353643811797308076216167204789278913783168431486360821516657716090777494181834739773201242566808152530310706853075599) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G032082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_592d1d440eb73572 : q11EdgeS002G032082P00AtanShifted.hi = N3.frac (14182592976313357096957993549611252733440740412375555724459090223797271342741803569190435417480552903142014930760286262570991683455541262798155253569724200494449) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G032082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G032082P00AtanShifted_exact : atanS q11EdgeS002G032082P00AtanReduced = q11EdgeS002G032082P00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G032082P00AtanReduced q11EdgeS002G032082P00AtanRatio q11EdgeS002G032082P00AtanIndex q11EdgeS002G032082P00AtanSeries q11EdgeS002G032082P00AtanShifted
    q11EdgeS002G032082P00AtanIndex_exact q11EdgeS002G032082P00AtanRatio_exact q11EdgeS002G032082P00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G032082P00AtanSeries.lo = N3.frac (14182592976171934695076814973215542662813850353643811797308076216167204789278913783168431486360821516657716090777494181834739773201242566808152530310706853075599) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_22cbb978c9845de4
  have hBridge5 : q11EdgeS002G032082P00AtanSeries.hi = N3.frac (14182592976313357096957993549611252733440740412375555724459090223797271342741803569190435417480552903142014930760286262570991683455541262798155253569724200494449) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c14ff82126c42e99
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (14182592976171934695076814973215542662813850353643811797308076216167204789278913783168431486360821516657716090777494181834739773201242566808152530310706853075599 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (14182592976171934695076814973215542662813850353643811797308076216167204789278913783168431486360821516657716090777494181834739773201242566808152530310706853075599 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G032082P00AtanSeries.lo) = N3.frac (14182592976171934695076814973215542662813850353643811797308076216167204789278913783168431486360821516657716090777494181834739773201242566808152530310706853075599) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (14182592976313357096957993549611252733440740412375555724459090223797271342741803569190435417480552903142014930760286262570991683455541262798155253569724200494449 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (14182592976313357096957993549611252733440740412375555724459090223797271342741803569190435417480552903142014930760286262570991683455541262798155253569724200494449 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G032082P00AtanSeries.hi) = N3.frac (14182592976313357096957993549611252733440740412375555724459090223797271342741803569190435417480552903142014930760286262570991683455541262798155253569724200494449) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G032082P00AtanShifted.lo = N3.frac (14182592976171934695076814973215542662813850353643811797308076216167204789278913783168431486360821516657716090777494181834739773201242566808152530310706853075599) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7d7adee50ec7bfe1
  have hBridge17 : q11EdgeS002G032082P00AtanShifted.hi = N3.frac (14182592976313357096957993549611252733440740412375555724459090223797271342741803569190435417480552903142014930760286262570991683455541262798155253569724200494449) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_592d1d440eb73572
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (14182592976171934695076814973215542662813850353643811797308076216167204789278913783168431486360821516657716090777494181834739773201242566808152530310706853075599 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (14182592976171934695076814973215542662813850353643811797308076216167204789278913783168431486360821516657716090777494181834739773201242566808152530310706853075599 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G032082P00AtanSeries.lo) = q11EdgeS002G032082P00AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (14182592976313357096957993549611252733440740412375555724459090223797271342741803569190435417480552903142014930760286262570991683455541262798155253569724200494449 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (14182592976313357096957993549611252733440740412375555724459090223797271342741803569190435417480552903142014930760286262570991683455541262798155253569724200494449 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G032082P00AtanSeries.hi) = q11EdgeS002G032082P00AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G032082P00AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_bd7c03f3fd76bdf5 : q11EdgeS002G032082P00AtanPositive.lo = N3.frac (4361763102461024917439944495577137523465950565541062974914136928290050329359473679192863092130146367866190366062449680341186779305334075049168342485289711689139164579974124307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G032082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ac63a9cd7cd68b76 : q11EdgeS002G032082P00AtanPositive.hi = N3.frac (4361763102463722335703460742428050921391428344213630291366750154043213753543859432868696525526678425221192780527720297479260370368277950059004694321163037761263521665410624749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G032082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G032082P00AtanPositive_exact : atanP q11EdgeS002G032082P00AtanMagnitude = q11EdgeS002G032082P00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G032082P00AtanMagnitude q11EdgeS002G032082P00AtanReduced q11EdgeS002G032082P00AtanShifted q11EdgeS002G032082P00AtanPositive
    q11EdgeS002G032082P00AtanReduced_exact q11EdgeS002G032082P00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G032082P00AtanMagnitude = N3.frac (10767027601300985134791) (990438774350000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (990438774350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 990438774349999999999 rfl
  have hInt7 : (1 : Int) * 990438774350000000000 < (10767027601300985134791 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9776588826950985134790 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G032082P00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G032082P00AtanShifted.lo = N3.frac (14182592976171934695076814973215542662813850353643811797308076216167204789278913783168431486360821516657716090777494181834739773201242566808152530310706853075599) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7d7adee50ec7bfe1
  have hBridge24 : q11EdgeS002G032082P00AtanShifted.hi = N3.frac (14182592976313357096957993549611252733440740412375555724459090223797271342741803569190435417480552903142014930760286262570991683455541262798155253569724200494449) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_592d1d440eb73572
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (14182592976313357096957993549611252733440740412375555724459090223797271342741803569190435417480552903142014930760286262570991683455541262798155253569724200494449 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4361763102461024917439944495577137523465950565541062974914136928290050329359473679192863092130146367866190366062449680341186779305334075049168342485289711689139164579974124307 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G032082P00AtanShifted.hi) = N3.frac (4361763102461024917439944495577137523465950565541062974914136928290050329359473679192863092130146367866190366062449680341186779305334075049168342485289711689139164579974124307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (14182592976171934695076814973215542662813850353643811797308076216167204789278913783168431486360821516657716090777494181834739773201242566808152530310706853075599 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4361763102463722335703460742428050921391428344213630291366750154043213753543859432868696525526678425221192780527720297479260370368277950059004694321163037761263521665410624749 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G032082P00AtanShifted.lo) = N3.frac (4361763102463722335703460742428050921391428344213630291366750154043213753543859432868696525526678425221192780527720297479260370368277950059004694321163037761263521665410624749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G032082P00AtanPositive.lo = N3.frac (4361763102461024917439944495577137523465950565541062974914136928290050329359473679192863092130146367866190366062449680341186779305334075049168342485289711689139164579974124307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bd7c03f3fd76bdf5
  have hBridge46 : q11EdgeS002G032082P00AtanPositive.hi = N3.frac (4361763102463722335703460742428050921391428344213630291366750154043213753543859432868696525526678425221192780527720297479260370368277950059004694321163037761263521665410624749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ac63a9cd7cd68b76
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4361763102461024917439944495577137523465950565541062974914136928290050329359473679192863092130146367866190366062449680341186779305334075049168342485289711689139164579974124307 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4361763102461024917439944495577137523465950565541062974914136928290050329359473679192863092130146367866190366062449680341186779305334075049168342485289711689139164579974124307 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G032082P00AtanShifted.hi) = q11EdgeS002G032082P00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4361763102463722335703460742428050921391428344213630291366750154043213753543859432868696525526678425221192780527720297479260370368277950059004694321163037761263521665410624749 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4361763102463722335703460742428050921391428344213630291366750154043213753543859432868696525526678425221192780527720297479260370368277950059004694321163037761263521665410624749 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G032082P00AtanShifted.lo) = q11EdgeS002G032082P00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G032082P00AtanValue_exact : atanI q11EdgeS002G032082P00AtanArgument = q11EdgeS002G032082P00AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G032082P00AtanArgument q11EdgeS002G032082P00AtanMagnitude q11EdgeS002G032082P00AtanPositive q11EdgeS002G032082P00AtanValue
    q11EdgeS002G032082P00AtanMagnitude_exact q11EdgeS002G032082P00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G032082P00AtanArgument = N3.frac (10767027601300985134791) (990438774350000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (990438774350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 990438774349999999999 rfl
  have hInt7 : (0 : Int) * 990438774350000000000 ≤ (10767027601300985134791 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10767027601300985134791 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G032082P00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G032082P00AtanPositive.lo = N3.frac (4361763102461024917439944495577137523465950565541062974914136928290050329359473679192863092130146367866190366062449680341186779305334075049168342485289711689139164579974124307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bd7c03f3fd76bdf5
  have hBridge10 : q11EdgeS002G032082P00AtanPositive.hi = N3.frac (4361763102463722335703460742428050921391428344213630291366750154043213753543859432868696525526678425221192780527720297479260370368277950059004694321163037761263521665410624749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ac63a9cd7cd68b76
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1626250645626 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4361763102461024917439944495577137523465950565541062974914136928290050329359473679192863092130146367866190366062449680341186779305334075049168342485289711689139164579974124307 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 221115077895644171523473326819704931098021910665166457041228180823616867774578487065426522731173709198823082258016628507621809057866920496286151572076509120112748749737951232 rfl
  have hInt13 : (4361763102461024917439944495577137523465950565541062974914136928290050329359473679192863092130146367866190366062449680341186779305334075049168342485289711689139164579974124307 : Int) * 1099511627776 < ((1626250645626 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2727882520757990039171409271052279145133950908615030611804269012694190069406392819428911503445233345978410731472502239464582017364321230105457518933192329279887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS002G032082P00AtanPositive.lo) = N3.frac (1626250645626) 1099511627776 := root129_rdn_cert (1626250645626 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1626250645628 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4361763102463722335703460742428050921391428344213630291366750154043213753543859432868696525526678425221192780527720297479260370368277950059004694321163037761263521665410624749 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 237960224953469849298614874397014825657195721133843205002611093625755117413800967834931352319664479141494138354874415030604069229933988333069221167479908025878453218101428223 rfl
  have hInt17 : (4361763102463722335703460742428050921391428344213630291366750154043213753543859432868696525526678425221192780527720297479260370368277950059004694321163037761263521665410624749 : Int) * 1099511627776 ≤ (1626250645628 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2711037373700164361396267723474969250574777098146353863842886099892051819767170338659406673856742576035739675375644452941599757192254162268674449337788930374121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS002G032082P00AtanPositive.hi) = N3.frac (1626250645628) 1099511627776 := root129_rup_cert (1626250645628 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G032082P00AtanValue.lo = N3.frac (813125322813) (549755813888) := rfl
  have hBridge20 : q11EdgeS002G032082P00AtanValue.hi = N3.frac (406562661407) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1626250645626 : Int) * 549755813888 = (813125322813 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G032082P00AtanPositive.lo) = q11EdgeS002G032082P00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1626250645628 : Int) * 274877906944 = (406562661407 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G032082P00AtanPositive.hi) = q11EdgeS002G032082P00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G032082P00 : EV := ⟨⟨((-29415851717 : Rat) / 137438953472), ((-58831703433 : Rat) / 274877906944)⟩, ⟨((839816939177 : Rat) / 1099511627776), ((419908469589 : Rat) / 549755813888)⟩, ⟨((813125322813 : Rat) / 549755813888), ((406562661407 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS002G032082P00AtU_exact : edge q11EdgeS002G032082P00U q11EdgeS002G032082Y = q11EdgeS002G032082P00 := by
  refine q11Edge082_exact q11EdgeS002G032082P00U q11EdgeS002G032082Y q11EdgeS002G032082P00LogArgument q11EdgeS002G032082P00AtanArgument q11EdgeS002G032082P00LogValue q11EdgeS002G032082P00AtanValue q11EdgeS002G032082P00
    q11EdgeS002G032082P00LogArgument_exact q11EdgeS002G032082P00AtanArgument_exact q11EdgeS002G032082P00LogValue_exact q11EdgeS002G032082P00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G032082P00U = N3.frac (10767027601300985134791) (5037412290602236045000) := rfl
  have hBridge5 : q11EdgeS002G032082Y = N3.frac (198087754870000000) (1007482458120447209) := rfl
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
  have hInt17 : 0 < (5037412290602236045000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5037412290602236044999 rfl
  have hInt18 : (0 : Int) * 5037412290602236045000 ≤ (10767027601300985134791 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10767027601300985134791 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G032082P00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1007482458120447209 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1007482458120447208 rfl
  have hInt22 : (0 : Int) * 1007482458120447209 ≤ (198087754870000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 198087754870000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G032082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G032082P00LogValue.lo = N3.frac (839816939177) (549755813888) := rfl
  have hBridge25 : q11EdgeS002G032082P00LogValue.hi = N3.frac (419908469589) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (839816939177 : Int) * (1099511627776 : Int) = (839816939177 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G032082P00LogValue.lo) = N3.frac (839816939177) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (419908469589 : Int) * (549755813888 : Int) = (419908469589 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G032082P00LogValue.hi) = N3.frac (419908469589) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G032082P00AtanValue.lo = N3.frac (813125322813) (549755813888) := rfl
  have hBridge37 : q11EdgeS002G032082P00AtanValue.hi = N3.frac (406562661407) (274877906944) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((839816939177 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-259694688599 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G032082P00LogValue.lo) - (1 : Rat)) = N3.frac (-259694688599) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5037412290602236045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5538693387418893301183330385920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (10767027601300985134791 : Int) * (-259694688599 : Int) * (5538693387418893301183330385920000 : Int) = (-2796139880056697261851476785947809 : Int) * 5037412290602236045000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS002G032082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G032082P00LogValue.lo) - (1 : Rat))) = N3.frac (-2796139880056697261851476785947809) (5538693387418893301183330385920000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1007482458120447209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4327104208921010391549476864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (198087754870000000 : Int) * (813125322813 : Int) * (4327104208921010391549476864 : Int) = (1258360700187274709760234375 : Int) * 1007482458120447209 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS002G032082Y * q11EdgeS002G032082P00AtanValue.lo) = N3.frac (1258360700187274709760234375) (4327104208921010391549476864) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (5538693387418893301183330385920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4327104208921010391549476864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (5538693387418893301183330385920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-2796139880056697261851476785947809 : Int) * 4327104208921010391549476864 + (1258360700187274709760234375 : Int) * 5538693387418893301183330385920000) * (5538693387418893301183330385920000 : Int) = (-1185438183816985633358376785947809 : Int) * 5538693387418893301183330385920000 * 4327104208921010391549476864 := rfl
  have hBridge57 : ((q11EdgeS002G032082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G032082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS002G032082Y * q11EdgeS002G032082P00AtanValue.lo)) = N3.frac (-1185438183816985633358376785947809) (5538693387418893301183330385920000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((419908469589 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-129847344299 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G032082P00LogValue.hi) - (1 : Rat)) = N3.frac (-129847344299) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5037412290602236045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2769346693709446650591665192960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (10767027601300985134791 : Int) * (-129847344299 : Int) * (2769346693709446650591665192960000 : Int) = (-1398069940022965117125087900406509 : Int) * 5037412290602236045000 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS002G032082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G032082P00LogValue.hi) - (1 : Rat))) = N3.frac (-1398069940022965117125087900406509) (2769346693709446650591665192960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1007482458120447209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2163552104460505195774738432 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (198087754870000000 : Int) * (406562661407 : Int) * (2163552104460505195774738432 : Int) = (629180350094411135172578125 : Int) * 1007482458120447209 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS002G032082Y * q11EdgeS002G032082P00AtanValue.hi) = N3.frac (629180350094411135172578125) (2163552104460505195774738432) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2769346693709446650591665192960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2163552104460505195774738432 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2769346693709446650591665192960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-1398069940022965117125087900406509 : Int) * 2163552104460505195774738432 + (629180350094411135172578125 : Int) * 2769346693709446650591665192960000) * (2769346693709446650591665192960000 : Int) = (-592719091902118864104187900406509 : Int) * 2769346693709446650591665192960000 * 2163552104460505195774738432 := rfl
  have hBridge77 : ((q11EdgeS002G032082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G032082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS002G032082Y * q11EdgeS002G032082P00AtanValue.hi)) = N3.frac (-592719091902118864104187900406509) (2769346693709446650591665192960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (5538693387418893301183330385920000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-235326813736 : Int) * 5538693387418893301183330385920000 ≤ (-1185438183816985633358376785947809 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5501815083352552632938240426377216 rfl
  have hInt80 : (-1185438183816985633358376785947809 : Int) * 1099511627776 < ((-235326813736 : Int)+1) * 5538693387418893301183330385920000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 36878304066340668245089959542783 rfl
  have hBridge81 : (rdn ((q11EdgeS002G032082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G032082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS002G032082Y * q11EdgeS002G032082P00AtanValue.lo))) = N3.frac (-235326813736) 1099511627776 := root129_rdn_cert (-235326813736 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2769346693709446650591665192960000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-235326813732 : Int)-1) * 2769346693709446650591665192960000 < (-592719091902118864104187900406509 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1451102431653754671472940224086015 rfl
  have hInt84 : (-592719091902118864104187900406509 : Int) * 1099511627776 ≤ (-235326813732 : Int) * 2769346693709446650591665192960000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1318244262055691979118724968873984 rfl
  have hBridge85 : (rup ((q11EdgeS002G032082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G032082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS002G032082Y * q11EdgeS002G032082P00AtanValue.hi))) = N3.frac (-235326813732) 1099511627776 := root129_rup_cert (-235326813732 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G032082P00.g.lo = N3.frac (-29415851717) (137438953472) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-235326813736 : Int) * 137438953472 = (-29415851717 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G032082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G032082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS002G032082Y * q11EdgeS002G032082P00AtanValue.lo))) = q11EdgeS002G032082P00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G032082P00.g.hi = N3.frac (-58831703433) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-235326813732 : Int) * 274877906944 = (-58831703433 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G032082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G032082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS002G032082Y * q11EdgeS002G032082P00AtanValue.hi))) = q11EdgeS002G032082P00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G032082P00.l.lo = N3.frac (839816939177) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (839816939177 : Int) * 1099511627776 = (839816939177 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G032082P00LogValue.lo) = q11EdgeS002G032082P00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G032082P00.l.hi = N3.frac (419908469589) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (419908469589 : Int) * 549755813888 = (419908469589 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G032082P00LogValue.hi) = q11EdgeS002G032082P00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G032082P00.a.lo = N3.frac (813125322813) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (813125322813 : Int) * 549755813888 = (813125322813 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS002G032082P00AtanValue.lo = q11EdgeS002G032082P00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G032082P00.a.hi = N3.frac (406562661407) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (406562661407 : Int) * 274877906944 = (406562661407 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS002G032082P00AtanValue.hi = q11EdgeS002G032082P00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G032082P00_exact : edge (q11EdgeS002G032082X - pinnedEdge 0) q11EdgeS002G032082Y = q11EdgeS002G032082P00 := by
  rw [q11EdgeS002G032082P00U_exact]
  exact q11EdgeS002G032082P00AtU_exact

end Li2Lean.P0.Q11Data
end
