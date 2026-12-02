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
def q11EdgeS002G032082F00U : Rat := ((14545086819252662168541 : Rat) / 5037412290602236045000)
def q11EdgeS002G032082F00LogArgument : Rat := ((212540519545333455333597649293569840690068681 : Rat) / 25375522585510466609490674353897242025000000)
def q11EdgeS002G032082F00AtanArgument : Rat := ((14545086819252662168541 : Rat) / 990438774350000000000)
theorem q11EdgeS002G032082F00U_exact : q11EdgeS002G032082X + frequencyEdge 0 = q11EdgeS002G032082F00U := by
  have hBridge1 : q11EdgeS002G032082X = N3.frac (12026380673951544146041) (5037412290602236045000) := rfl
  have hBridge2 : frequencyEdge 0 = N3.frac (1) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, Nat.cast_one, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5037412290602236045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5037412290602236045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12026380673951544146041 : Int) * 2 + (1 : Int) * 5037412290602236045000) * (5037412290602236045000 : Int) = (14545086819252662168541 : Int) * 5037412290602236045000 * 2 := rfl
  have hBridge7 : (q11EdgeS002G032082X + frequencyEdge 0) = N3.frac (14545086819252662168541) (5037412290602236045000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G032082F00U = N3.frac (14545086819252662168541) (5037412290602236045000) := rfl
  have hInt9 : (5037412290602236045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5037412290602236045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (14545086819252662168541 : Int) * 5037412290602236045000 = (14545086819252662168541 : Int) * 5037412290602236045000 := rfl
  have hBridge12 : (q11EdgeS002G032082X + frequencyEdge 0) = q11EdgeS002G032082F00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G032082F00LogArgument_exact : q11EdgeS002G032082F00U ^ 2 + q11EdgeS002G032082Y ^ 2 = q11EdgeS002G032082F00LogArgument := by
  have hBridge1 : q11EdgeS002G032082F00U = N3.frac (14545086819252662168541) (5037412290602236045000) := rfl
  have hInt2 : (5037412290602236045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5037412290602236045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25375522585510466609490674353897242025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (14545086819252662168541 : Int) * (14545086819252662168541 : Int) * (25375522585510466609490674353897242025000000 : Int) = (211559550579597525115675149293569840690068681 : Int) * 5037412290602236045000 * 5037412290602236045000 := rfl
  have hBridge6 : (q11EdgeS002G032082F00U * q11EdgeS002G032082F00U) = N3.frac (211559550579597525115675149293569840690068681) (25375522585510466609490674353897242025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G032082F00U ^ 2) = (q11EdgeS002G032082F00U * q11EdgeS002G032082F00U) := pow_two q11EdgeS002G032082F00U
  have hBridge8 : (q11EdgeS002G032082F00U ^ 2) = N3.frac (211559550579597525115675149293569840690068681) (25375522585510466609490674353897242025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((211559550579597525115675149293569840690068681 : Int) * 1015020903420418664379626974155889681 + (39238758629437208716900000000000000 : Int) * 25375522585510466609490674353897242025000000) * (25375522585510466609490674353897242025000000 : Int) = (212540519545333455333597649293569840690068681 : Int) * 25375522585510466609490674353897242025000000 * 1015020903420418664379626974155889681 := rfl
  have hBridge21 : ((q11EdgeS002G032082F00U ^ 2) + (q11EdgeS002G032082Y ^ 2)) = N3.frac (212540519545333455333597649293569840690068681) (25375522585510466609490674353897242025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G032082F00LogArgument = N3.frac (212540519545333455333597649293569840690068681) (25375522585510466609490674353897242025000000) := rfl
  have hInt23 : (25375522585510466609490674353897242025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25375522585510466609490674353897242025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (212540519545333455333597649293569840690068681 : Int) * 25375522585510466609490674353897242025000000 = (212540519545333455333597649293569840690068681 : Int) * 25375522585510466609490674353897242025000000 := rfl
  have hBridge26 : ((q11EdgeS002G032082F00U ^ 2) + (q11EdgeS002G032082Y ^ 2)) = q11EdgeS002G032082F00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G032082F00AtanArgument_exact : q11EdgeS002G032082F00U / q11EdgeS002G032082Y = q11EdgeS002G032082F00AtanArgument := by
  have hBridge1 : q11EdgeS002G032082F00U = N3.frac (14545086819252662168541) (5037412290602236045000) := rfl
  have hBridge2 : q11EdgeS002G032082Y = N3.frac (198087754870000000) (1007482458120447209) := rfl
  have hInt3 : (5037412290602236045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1007482458120447209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (990438774350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (198087754870000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (14545086819252662168541 : Int) * 1007482458120447209 * (990438774350000000000 : Int) = (14545086819252662168541 : Int) * 5037412290602236045000 * (198087754870000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G032082F00U / q11EdgeS002G032082Y) = N3.frac (14545086819252662168541) (990438774350000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G032082F00AtanArgument = N3.frac (14545086819252662168541) (990438774350000000000) := rfl
  have hInt10 : (990438774350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (990438774350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (14545086819252662168541 : Int) * 990438774350000000000 = (14545086819252662168541 : Int) * 990438774350000000000 := rfl
  have hBridge13 : (q11EdgeS002G032082F00U / q11EdgeS002G032082Y) = q11EdgeS002G032082F00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G032082F00LogK : Int := 3
def q11EdgeS002G032082F00LogDown : Rat := ((1151162364371 : Rat) / 1099511627776)
def q11EdgeS002G032082F00LogUp : Rat := ((287790591093 : Rat) / 274877906944)
def q11EdgeS002G032082F00LogY : Rat := ((51650736595 : Rat) / 2250673992147)
theorem q11EdgeS002G032082F00LogK_exact : logRed q11EdgeS002G032082F00LogArgument = q11EdgeS002G032082F00LogK := by
  have hBridge1 : q11EdgeS002G032082F00LogArgument = N3.frac (212540519545333455333597649293569840690068681) (25375522585510466609490674353897242025000000) := rfl
  have hInt2 : (25375522585510466609490674353897242025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (3704762340819794930307253548545069937801721 : Int) * 212540519545333455333597649293569840690068681 + (-31030380164838089994203255772089194605187746 : Int) * 25375522585510466609490674353897242025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G032082F00LogArgument.num = (212540519545333455333597649293569840690068681 : Int) ∧ q11EdgeS002G032082F00LogArgument.den = (25375522585510466609490674353897242025000000 : Nat) := N3.canonical hInt2 (3704762340819794930307253548545069937801721) (-31030380164838089994203255772089194605187746) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 147 ≤ 212540519545333455333597649293569840690068681 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (212540519545333455333597649293569840690068681 : Nat) < 2 ^ (147 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 212540519545333455333597649293569840690068681 = 147 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25375522585510466609490674353897242025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25375522585510466609490674353897242025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25375522585510466609490674353897242025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt12 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt13 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge14 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (3 : Int) = (8 : Rat) := hBridge14
  have hBridge16 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge15.trans hBridge11
  have hInt17 : (25375522585510466609490674353897242025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (203004180684083732875925394831177936200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (212540519545333455333597649293569840690068681 : Int) * 1 * (203004180684083732875925394831177936200000000 : Int) = (212540519545333455333597649293569840690068681 : Int) * 25375522585510466609490674353897242025000000 * (8 : Int) := rfl
  have hBridge22 : (q11EdgeS002G032082F00LogArgument / pow2z (3 : Int)) = N3.frac (212540519545333455333597649293569840690068681) (203004180684083732875925394831177936200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (203004180684083732875925394831177936200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 203004180684083732875925394831177936199999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (212540519545333455333597649293569840690068681 : Int) * 3 ≤ (4 : Int) * 203004180684083732875925394831177936200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 174395164100334565502908631444002222729793957 rfl
  have hBridge42 : (q11EdgeS002G032082F00LogArgument / pow2z (3 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (203004180684083732875925394831177936200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 203004180684083732875925394831177936199999999 rfl
  have hInt45 : (2 : Int) * 203004180684083732875925394831177936200000000 ≤ (212540519545333455333597649293569840690068681 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 231613197267832900248942158218353649670206043 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G032082F00LogArgument / pow2z (3 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (147 : Int) - 144 = 3 := rfl
  have he : (Nat.log2 q11EdgeS002G032082F00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G032082F00LogArgument.den : Int) = 3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 212540519545333455333597649293569840690068681 : Int) - (Nat.log2 25375522585510466609490674353897242025000000 : Int)) = 3
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G032082F00LogArgument (3) he hBridge42 hBridge46
theorem q11EdgeS002G032082F00LogDown_exact : rdn (q11EdgeS002G032082F00LogArgument / pow2z q11EdgeS002G032082F00LogK) = q11EdgeS002G032082F00LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G032082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS002G032082F00LogK]
  have hBridge8 : pow2z q11EdgeS002G032082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G032082F00LogArgument = N3.frac (212540519545333455333597649293569840690068681) (25375522585510466609490674353897242025000000) := rfl
  have hInt10 : (25375522585510466609490674353897242025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (203004180684083732875925394831177936200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (212540519545333455333597649293569840690068681 : Int) * 1 * (203004180684083732875925394831177936200000000 : Int) = (212540519545333455333597649293569840690068681 : Int) * 25375522585510466609490674353897242025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS002G032082F00LogArgument / pow2z q11EdgeS002G032082F00LogK) = N3.frac (212540519545333455333597649293569840690068681) (203004180684083732875925394831177936200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (203004180684083732875925394831177936200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1151162364371 : Int) * 203004180684083732875925394831177936200000000 ≤ (212540519545333455333597649293569840690068681 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 158812753364679378559656604078223433347283456 rfl
  have hInt18 : (212540519545333455333597649293569840690068681 : Int) * 1099511627776 < ((1151162364371 : Int)+1) * 203004180684083732875925394831177936200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 44191427319404354316268790752954502852716543 rfl
  have hBridge19 : (rdn (q11EdgeS002G032082F00LogArgument / pow2z q11EdgeS002G032082F00LogK)) = N3.frac (1151162364371) 1099511627776 := root129_rdn_cert (1151162364371 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G032082F00LogDown = N3.frac (1151162364371) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1151162364371 : Int) * 1099511627776 = (1151162364371 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G032082F00LogArgument / pow2z q11EdgeS002G032082F00LogK)) = q11EdgeS002G032082F00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G032082F00LogUp_exact : rup (q11EdgeS002G032082F00LogArgument / pow2z q11EdgeS002G032082F00LogK) = q11EdgeS002G032082F00LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G032082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS002G032082F00LogK]
  have hBridge8 : pow2z q11EdgeS002G032082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G032082F00LogArgument = N3.frac (212540519545333455333597649293569840690068681) (25375522585510466609490674353897242025000000) := rfl
  have hInt10 : (25375522585510466609490674353897242025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (203004180684083732875925394831177936200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (212540519545333455333597649293569840690068681 : Int) * 1 * (203004180684083732875925394831177936200000000 : Int) = (212540519545333455333597649293569840690068681 : Int) * 25375522585510466609490674353897242025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS002G032082F00LogArgument / pow2z q11EdgeS002G032082F00LogK) = N3.frac (212540519545333455333597649293569840690068681) (203004180684083732875925394831177936200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (203004180684083732875925394831177936200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1151162364372 : Int)-1) * 203004180684083732875925394831177936200000000 < (212540519545333455333597649293569840690068681 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 158812753364679378559656604078223433347283455 rfl
  have hInt18 : (212540519545333455333597649293569840690068681 : Int) * 1099511627776 ≤ (1151162364372 : Int) * 203004180684083732875925394831177936200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 44191427319404354316268790752954502852716544 rfl
  have hBridge19 : (rup (q11EdgeS002G032082F00LogArgument / pow2z q11EdgeS002G032082F00LogK)) = N3.frac (1151162364372) 1099511627776 := root129_rup_cert (1151162364372 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G032082F00LogUp = N3.frac (287790591093) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1151162364372 : Int) * 274877906944 = (287790591093 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G032082F00LogArgument / pow2z q11EdgeS002G032082F00LogK)) = q11EdgeS002G032082F00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G032082F00LogY_exact : logCoordinate q11EdgeS002G032082F00LogDown = q11EdgeS002G032082F00LogY := by
  have hBridge1 : q11EdgeS002G032082F00LogDown = N3.frac (1151162364371) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1151162364371 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (51650736595 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS002G032082F00LogDown - (1 : Rat)) = N3.frac (51650736595) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1151162364371 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2250673992147 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS002G032082F00LogDown + (1 : Rat)) = N3.frac (2250673992147) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2250673992147 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2250673992147 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (51650736595 : Int) * 1099511627776 * (2250673992147 : Int) = (51650736595 : Int) * 1099511627776 * (2250673992147 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G032082F00LogDown - (1 : Rat)) / (q11EdgeS002G032082F00LogDown + (1 : Rat))) = N3.frac (51650736595) (2250673992147) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G032082F00LogDown = ((q11EdgeS002G032082F00LogDown - (1 : Rat)) / (q11EdgeS002G032082F00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G032082F00LogDown = N3.frac (51650736595) (2250673992147) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G032082F00LogY = N3.frac (51650736595) (2250673992147) := rfl
  have hInt23 : (2250673992147 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2250673992147 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (51650736595 : Int) * 2250673992147 = (51650736595 : Int) * 2250673992147 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G032082F00LogDown = q11EdgeS002G032082F00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G032082F00LogH0 : Rat := ((4077109343750500431619047175478977874327599095294051211494010122430361618784654910533175867066843994684148577545452461124996 : Rat) / 4076393497155038741033508429559339604844293909295640169733665357223878902230328509018534301597648987073648929905874768284171)
def q11EdgeS002G032082F00LogH1 : Rat := ((268328575451191906509404409444909104509242087939096995185766741482549735723373205589647646110894353 : Rat) / 804731340222523791151293878587813232657100436931267730477515740186917489618756200497370331669502419)
def q11EdgeS002G032082F00LogH2 : Rat := ((158923873244285349021273313381849958767997657509800796179727641596653549216 : Rat) / 794320433476676760240346884395759848559277334056987000568312117992045760455)
def q11EdgeS002G032082F00LogH3 : Rat := ((4482088652122163242899320012784303684466864104857 : Rat) / 31361768555657702085377215558995228914046389371299)
def q11EdgeS002G032082F00LogH4 : Rat := ((688208367845843346223604 : Rat) / 6191207512021784043818411)
def q11EdgeS002G032082F00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G032082F00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G032082F00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G032082F00LogP1 : Rat := ((2667798590806072194025 : Rat) / 5065533418926914217669609)
def q11EdgeS002G032082F00LogP2 : Rat := ((7117149321106864625965955231480277245700625 : Rat) / 25659628818265392615308630911905187293310682212881)
def q11EdgeS002G032082F00LogP3 : Rat := ((18987120929405286856941002365087245767283444765075936792063765625 : Rat) / 129979707296183469857511308355669793400609018300234236456632892035062033529)
def q11EdgeS002G032082F00LogP4 : Rat := ((50653814458931904041276454537975349561350832330791026302641498190176528515047125390625 : Rat) / 658416551091155829123785900662756281264900357489219052208876514698387036960800527679666635002320161)
def q11EdgeS002G032082F00LogP5 : Rat := ((135134174832490777863979135365232214885527826689695100314480529282792210722706175942844585808640378916015625 : Rat) / 3335231043126849879027415987821277858508967743969160138872998928637719101824814234651528064943530989423894579013897537687049)
def q11EdgeS002G032082F00LogP6 : Rat := ((360510761187860284168510527285182202554863348604920635628832194971872558746141994140044604737091220971575341828008816054931640625 : Rat) / 16894724308801530348369951035348532836270962054108143314292458855235085741401221504809474405272617948866775790019796830676017228725817931188720193841)
theorem q11EdgeS002G032082F00LogH6_exact : hsum (q11EdgeS002G032082F00LogY ^ 2) 6 0 = q11EdgeS002G032082F00LogH6 := by
  have hBridge1 : q11EdgeS002G032082F00LogY = N3.frac (51650736595) (2250673992147) := rfl
  have hInt2 : (2250673992147 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2250673992147 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5065533418926914217669609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (51650736595 : Int) * (51650736595 : Int) * (5065533418926914217669609 : Int) = (2667798590806072194025 : Int) * 2250673992147 * 2250673992147 := rfl
  have hBridge6 : (q11EdgeS002G032082F00LogY * q11EdgeS002G032082F00LogY) = N3.frac (2667798590806072194025) (5065533418926914217669609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G032082F00LogY ^ 2) = (q11EdgeS002G032082F00LogY * q11EdgeS002G032082F00LogY) := pow_two q11EdgeS002G032082F00LogY
  have hBridge8 : (q11EdgeS002G032082F00LogY ^ 2) = N3.frac (2667798590806072194025) (5065533418926914217669609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G032082F00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G032082F00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G032082F00LogH5_exact : hsum (q11EdgeS002G032082F00LogY ^ 2) 5 1 = q11EdgeS002G032082F00LogH5 := by
  have hBridge1 : q11EdgeS002G032082F00LogY = N3.frac (51650736595) (2250673992147) := rfl
  have hInt2 : (2250673992147 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2250673992147 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5065533418926914217669609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (51650736595 : Int) * (51650736595 : Int) * (5065533418926914217669609 : Int) = (2667798590806072194025 : Int) * 2250673992147 * 2250673992147 := rfl
  have hBridge6 : (q11EdgeS002G032082F00LogY * q11EdgeS002G032082F00LogY) = N3.frac (2667798590806072194025) (5065533418926914217669609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G032082F00LogY ^ 2) = (q11EdgeS002G032082F00LogY * q11EdgeS002G032082F00LogY) := pow_two q11EdgeS002G032082F00LogY
  have hBridge8 : (q11EdgeS002G032082F00LogY ^ 2) = N3.frac (2667798590806072194025) (5065533418926914217669609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G032082F00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G032082F00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5065533418926914217669609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2667798590806072194025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5065533418926914217669609 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G032082F00LogY ^ 2) * q11EdgeS002G032082F00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G032082F00LogY ^ 2) * q11EdgeS002G032082F00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G032082F00LogY ^ 2) * q11EdgeS002G032082F00LogH6)) = q11EdgeS002G032082F00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G032082F00LogY ^ 2) 5 0 q11EdgeS002G032082F00LogH6 q11EdgeS002G032082F00LogH5 q11EdgeS002G032082F00LogH6_exact hBridge32
theorem q11EdgeS002G032082F00LogH4_exact : hsum (q11EdgeS002G032082F00LogY ^ 2) 4 2 = q11EdgeS002G032082F00LogH4 := by
  have hBridge1 : q11EdgeS002G032082F00LogY = N3.frac (51650736595) (2250673992147) := rfl
  have hInt2 : (2250673992147 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2250673992147 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5065533418926914217669609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (51650736595 : Int) * (51650736595 : Int) * (5065533418926914217669609 : Int) = (2667798590806072194025 : Int) * 2250673992147 * 2250673992147 := rfl
  have hBridge6 : (q11EdgeS002G032082F00LogY * q11EdgeS002G032082F00LogY) = N3.frac (2667798590806072194025) (5065533418926914217669609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G032082F00LogY ^ 2) = (q11EdgeS002G032082F00LogY * q11EdgeS002G032082F00LogY) := pow_two q11EdgeS002G032082F00LogY
  have hBridge8 : (q11EdgeS002G032082F00LogY ^ 2) = N3.frac (2667798590806072194025) (5065533418926914217669609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G032082F00LogH4 = N3.frac (688208367845843346223604) (6191207512021784043818411) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G032082F00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5065533418926914217669609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (55720867608196056394365699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2667798590806072194025 : Int) * (1 : Int) * (55720867608196056394365699 : Int) = (2667798590806072194025 : Int) * 5065533418926914217669609 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G032082F00LogY ^ 2) * q11EdgeS002G032082F00LogH5) = N3.frac (2667798590806072194025) (55720867608196056394365699) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (55720867608196056394365699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (6191207512021784043818411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 55720867608196056394365699 + (2667798590806072194025 : Int) * 9) * (6191207512021784043818411 : Int) = (688208367845843346223604 : Int) * 9 * 55720867608196056394365699 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G032082F00LogY ^ 2) * q11EdgeS002G032082F00LogH5)) = N3.frac (688208367845843346223604) (6191207512021784043818411) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (6191207512021784043818411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6191207512021784043818411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (688208367845843346223604 : Int) * 6191207512021784043818411 = (688208367845843346223604 : Int) * 6191207512021784043818411 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G032082F00LogY ^ 2) * q11EdgeS002G032082F00LogH5)) = q11EdgeS002G032082F00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G032082F00LogY ^ 2) 4 1 q11EdgeS002G032082F00LogH5 q11EdgeS002G032082F00LogH4 q11EdgeS002G032082F00LogH5_exact hBridge32
theorem q11EdgeS002G032082F00LogH3_exact : hsum (q11EdgeS002G032082F00LogY ^ 2) 3 3 = q11EdgeS002G032082F00LogH3 := by
  have hBridge1 : q11EdgeS002G032082F00LogY = N3.frac (51650736595) (2250673992147) := rfl
  have hInt2 : (2250673992147 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2250673992147 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5065533418926914217669609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (51650736595 : Int) * (51650736595 : Int) * (5065533418926914217669609 : Int) = (2667798590806072194025 : Int) * 2250673992147 * 2250673992147 := rfl
  have hBridge6 : (q11EdgeS002G032082F00LogY * q11EdgeS002G032082F00LogY) = N3.frac (2667798590806072194025) (5065533418926914217669609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G032082F00LogY ^ 2) = (q11EdgeS002G032082F00LogY * q11EdgeS002G032082F00LogY) := pow_two q11EdgeS002G032082F00LogY
  have hBridge8 : (q11EdgeS002G032082F00LogY ^ 2) = N3.frac (2667798590806072194025) (5065533418926914217669609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G032082F00LogH3 = N3.frac (4482088652122163242899320012784303684466864104857) (31361768555657702085377215558995228914046389371299) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G032082F00LogH4 = N3.frac (688208367845843346223604) (6191207512021784043818411) := rfl
  have hInt19 : (5065533418926914217669609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (6191207512021784043818411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (31361768555657702085377215558995228914046389371299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2667798590806072194025 : Int) * (688208367845843346223604 : Int) * (31361768555657702085377215558995228914046389371299 : Int) = (1836001313920087845432075784985268174522766100 : Int) * 5065533418926914217669609 * 6191207512021784043818411 := rfl
  have hBridge23 : ((q11EdgeS002G032082F00LogY ^ 2) * q11EdgeS002G032082F00LogH4) = N3.frac (1836001313920087845432075784985268174522766100) (31361768555657702085377215558995228914046389371299) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (31361768555657702085377215558995228914046389371299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (31361768555657702085377215558995228914046389371299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 31361768555657702085377215558995228914046389371299 + (1836001313920087845432075784985268174522766100 : Int) * 7) * (31361768555657702085377215558995228914046389371299 : Int) = (4482088652122163242899320012784303684466864104857 : Int) * 7 * 31361768555657702085377215558995228914046389371299 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G032082F00LogY ^ 2) * q11EdgeS002G032082F00LogH4)) = N3.frac (4482088652122163242899320012784303684466864104857) (31361768555657702085377215558995228914046389371299) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (31361768555657702085377215558995228914046389371299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (31361768555657702085377215558995228914046389371299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4482088652122163242899320012784303684466864104857 : Int) * 31361768555657702085377215558995228914046389371299 = (4482088652122163242899320012784303684466864104857 : Int) * 31361768555657702085377215558995228914046389371299 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G032082F00LogY ^ 2) * q11EdgeS002G032082F00LogH4)) = q11EdgeS002G032082F00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G032082F00LogY ^ 2) 3 2 q11EdgeS002G032082F00LogH4 q11EdgeS002G032082F00LogH3 q11EdgeS002G032082F00LogH4_exact hBridge32
theorem q11EdgeS002G032082F00LogH2_exact : hsum (q11EdgeS002G032082F00LogY ^ 2) 2 4 = q11EdgeS002G032082F00LogH2 := by
  have hBridge1 : q11EdgeS002G032082F00LogY = N3.frac (51650736595) (2250673992147) := rfl
  have hInt2 : (2250673992147 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2250673992147 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5065533418926914217669609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (51650736595 : Int) * (51650736595 : Int) * (5065533418926914217669609 : Int) = (2667798590806072194025 : Int) * 2250673992147 * 2250673992147 := rfl
  have hBridge6 : (q11EdgeS002G032082F00LogY * q11EdgeS002G032082F00LogY) = N3.frac (2667798590806072194025) (5065533418926914217669609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G032082F00LogY ^ 2) = (q11EdgeS002G032082F00LogY * q11EdgeS002G032082F00LogY) := pow_two q11EdgeS002G032082F00LogY
  have hBridge8 : (q11EdgeS002G032082F00LogY ^ 2) = N3.frac (2667798590806072194025) (5065533418926914217669609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G032082F00LogH2 = N3.frac (158923873244285349021273313381849958767997657509800796179727641596653549216) (794320433476676760240346884395759848559277334056987000568312117992045760455) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G032082F00LogH3 = N3.frac (4482088652122163242899320012784303684466864104857) (31361768555657702085377215558995228914046389371299) := rfl
  have hInt19 : (5065533418926914217669609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (31361768555657702085377215558995228914046389371299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (158864086695335352048069376879151969711855466811397400113662423598409152091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2667798590806072194025 : Int) * (4482088652122163242899320012784303684466864104857 : Int) * (158864086695335352048069376879151969711855466811397400113662423598409152091 : Int) = (11957309789999394640787300539597811228438139680679213213043599648879425 : Int) * 5065533418926914217669609 * 31361768555657702085377215558995228914046389371299 := rfl
  have hBridge23 : ((q11EdgeS002G032082F00LogY ^ 2) * q11EdgeS002G032082F00LogH3) = N3.frac (11957309789999394640787300539597811228438139680679213213043599648879425) (158864086695335352048069376879151969711855466811397400113662423598409152091) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (158864086695335352048069376879151969711855466811397400113662423598409152091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (794320433476676760240346884395759848559277334056987000568312117992045760455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 158864086695335352048069376879151969711855466811397400113662423598409152091 + (11957309789999394640787300539597811228438139680679213213043599648879425 : Int) * 5) * (794320433476676760240346884395759848559277334056987000568312117992045760455 : Int) = (158923873244285349021273313381849958767997657509800796179727641596653549216 : Int) * 5 * 158864086695335352048069376879151969711855466811397400113662423598409152091 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G032082F00LogY ^ 2) * q11EdgeS002G032082F00LogH3)) = N3.frac (158923873244285349021273313381849958767997657509800796179727641596653549216) (794320433476676760240346884395759848559277334056987000568312117992045760455) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (794320433476676760240346884395759848559277334056987000568312117992045760455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (794320433476676760240346884395759848559277334056987000568312117992045760455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (158923873244285349021273313381849958767997657509800796179727641596653549216 : Int) * 794320433476676760240346884395759848559277334056987000568312117992045760455 = (158923873244285349021273313381849958767997657509800796179727641596653549216 : Int) * 794320433476676760240346884395759848559277334056987000568312117992045760455 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G032082F00LogY ^ 2) * q11EdgeS002G032082F00LogH3)) = q11EdgeS002G032082F00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G032082F00LogY ^ 2) 2 3 q11EdgeS002G032082F00LogH3 q11EdgeS002G032082F00LogH2 q11EdgeS002G032082F00LogH3_exact hBridge32
theorem q11EdgeS002G032082F00LogH1_exact : hsum (q11EdgeS002G032082F00LogY ^ 2) 1 5 = q11EdgeS002G032082F00LogH1 := by
  have hBridge1 : q11EdgeS002G032082F00LogY = N3.frac (51650736595) (2250673992147) := rfl
  have hInt2 : (2250673992147 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2250673992147 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5065533418926914217669609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (51650736595 : Int) * (51650736595 : Int) * (5065533418926914217669609 : Int) = (2667798590806072194025 : Int) * 2250673992147 * 2250673992147 := rfl
  have hBridge6 : (q11EdgeS002G032082F00LogY * q11EdgeS002G032082F00LogY) = N3.frac (2667798590806072194025) (5065533418926914217669609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G032082F00LogY ^ 2) = (q11EdgeS002G032082F00LogY * q11EdgeS002G032082F00LogY) := pow_two q11EdgeS002G032082F00LogY
  have hBridge8 : (q11EdgeS002G032082F00LogY ^ 2) = N3.frac (2667798590806072194025) (5065533418926914217669609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G032082F00LogH1 = N3.frac (268328575451191906509404409444909104509242087939096995185766741482549735723373205589647646110894353) (804731340222523791151293878587813232657100436931267730477515740186917489618756200497370331669502419) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G032082F00LogH2 = N3.frac (158923873244285349021273313381849958767997657509800796179727641596653549216) (794320433476676760240346884395759848559277334056987000568312117992045760455) := rfl
  have hInt19 : (5065533418926914217669609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (794320433476676760240346884395759848559277334056987000568312117992045760455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (804731340222523791151293878587813232657100436931267730477515740186917489618756200497370331669502419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2667798590806072194025 : Int) * (158923873244285349021273313381849958767997657509800796179727641596653549216 : Int) * (804731340222523791151293878587813232657100436931267730477515740186917489618756200497370331669502419 : Int) = (84795377017309458973116582304693623541942295341085026594828086910572517121138757190868887726880 : Int) * 5065533418926914217669609 * 794320433476676760240346884395759848559277334056987000568312117992045760455 := rfl
  have hBridge23 : ((q11EdgeS002G032082F00LogY ^ 2) * q11EdgeS002G032082F00LogH2) = N3.frac (84795377017309458973116582304693623541942295341085026594828086910572517121138757190868887726880) (804731340222523791151293878587813232657100436931267730477515740186917489618756200497370331669502419) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (804731340222523791151293878587813232657100436931267730477515740186917489618756200497370331669502419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (804731340222523791151293878587813232657100436931267730477515740186917489618756200497370331669502419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 804731340222523791151293878587813232657100436931267730477515740186917489618756200497370331669502419 + (84795377017309458973116582304693623541942295341085026594828086910572517121138757190868887726880 : Int) * 3) * (804731340222523791151293878587813232657100436931267730477515740186917489618756200497370331669502419 : Int) = (268328575451191906509404409444909104509242087939096995185766741482549735723373205589647646110894353 : Int) * 3 * 804731340222523791151293878587813232657100436931267730477515740186917489618756200497370331669502419 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G032082F00LogY ^ 2) * q11EdgeS002G032082F00LogH2)) = N3.frac (268328575451191906509404409444909104509242087939096995185766741482549735723373205589647646110894353) (804731340222523791151293878587813232657100436931267730477515740186917489618756200497370331669502419) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (804731340222523791151293878587813232657100436931267730477515740186917489618756200497370331669502419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (804731340222523791151293878587813232657100436931267730477515740186917489618756200497370331669502419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (268328575451191906509404409444909104509242087939096995185766741482549735723373205589647646110894353 : Int) * 804731340222523791151293878587813232657100436931267730477515740186917489618756200497370331669502419 = (268328575451191906509404409444909104509242087939096995185766741482549735723373205589647646110894353 : Int) * 804731340222523791151293878587813232657100436931267730477515740186917489618756200497370331669502419 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G032082F00LogY ^ 2) * q11EdgeS002G032082F00LogH2)) = q11EdgeS002G032082F00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G032082F00LogY ^ 2) 1 4 q11EdgeS002G032082F00LogH2 q11EdgeS002G032082F00LogH1 q11EdgeS002G032082F00LogH2_exact hBridge32
theorem q11EdgeS002G032082F00LogH0_exact : hsum (q11EdgeS002G032082F00LogY ^ 2) 0 6 = q11EdgeS002G032082F00LogH0 := by
  have hBridge1 : q11EdgeS002G032082F00LogY = N3.frac (51650736595) (2250673992147) := rfl
  have hInt2 : (2250673992147 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2250673992147 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5065533418926914217669609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (51650736595 : Int) * (51650736595 : Int) * (5065533418926914217669609 : Int) = (2667798590806072194025 : Int) * 2250673992147 * 2250673992147 := rfl
  have hBridge6 : (q11EdgeS002G032082F00LogY * q11EdgeS002G032082F00LogY) = N3.frac (2667798590806072194025) (5065533418926914217669609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G032082F00LogY ^ 2) = (q11EdgeS002G032082F00LogY * q11EdgeS002G032082F00LogY) := pow_two q11EdgeS002G032082F00LogY
  have hBridge8 : (q11EdgeS002G032082F00LogY ^ 2) = N3.frac (2667798590806072194025) (5065533418926914217669609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G032082F00LogH0 = N3.frac (4077109343750500431619047175478977874327599095294051211494010122430361618784654910533175867066843994684148577545452461124996) (4076393497155038741033508429559339604844293909295640169733665357223878902230328509018534301597648987073648929905874768284171) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G032082F00LogH1 = N3.frac (268328575451191906509404409444909104509242087939096995185766741482549735723373205589647646110894353) (804731340222523791151293878587813232657100436931267730477515740186917489618756200497370331669502419) := rfl
  have hInt19 : (5065533418926914217669609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (804731340222523791151293878587813232657100436931267730477515740186917489618756200497370331669502419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4076393497155038741033508429559339604844293909295640169733665357223878902230328509018534301597648987073648929905874768284171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2667798590806072194025 : Int) * (268328575451191906509404409444909104509242087939096995185766741482549735723373205589647646110894353 : Int) * (4076393497155038741033508429559339604844293909295640169733665357223878902230328509018534301597648987073648929905874768284171 : Int) = (715846595461690585538745919638269483305185998411041760344765206482716554326401514641565469195007610499647639577692840825 : Int) * 5065533418926914217669609 * 804731340222523791151293878587813232657100436931267730477515740186917489618756200497370331669502419 := rfl
  have hBridge23 : ((q11EdgeS002G032082F00LogY ^ 2) * q11EdgeS002G032082F00LogH1) = N3.frac (715846595461690585538745919638269483305185998411041760344765206482716554326401514641565469195007610499647639577692840825) (4076393497155038741033508429559339604844293909295640169733665357223878902230328509018534301597648987073648929905874768284171) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4076393497155038741033508429559339604844293909295640169733665357223878902230328509018534301597648987073648929905874768284171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4076393497155038741033508429559339604844293909295640169733665357223878902230328509018534301597648987073648929905874768284171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4076393497155038741033508429559339604844293909295640169733665357223878902230328509018534301597648987073648929905874768284171 + (715846595461690585538745919638269483305185998411041760344765206482716554326401514641565469195007610499647639577692840825 : Int) * 1) * (4076393497155038741033508429559339604844293909295640169733665357223878902230328509018534301597648987073648929905874768284171 : Int) = (4077109343750500431619047175478977874327599095294051211494010122430361618784654910533175867066843994684148577545452461124996 : Int) * 1 * 4076393497155038741033508429559339604844293909295640169733665357223878902230328509018534301597648987073648929905874768284171 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G032082F00LogY ^ 2) * q11EdgeS002G032082F00LogH1)) = N3.frac (4077109343750500431619047175478977874327599095294051211494010122430361618784654910533175867066843994684148577545452461124996) (4076393497155038741033508429559339604844293909295640169733665357223878902230328509018534301597648987073648929905874768284171) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4076393497155038741033508429559339604844293909295640169733665357223878902230328509018534301597648987073648929905874768284171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4076393497155038741033508429559339604844293909295640169733665357223878902230328509018534301597648987073648929905874768284171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4077109343750500431619047175478977874327599095294051211494010122430361618784654910533175867066843994684148577545452461124996 : Int) * 4076393497155038741033508429559339604844293909295640169733665357223878902230328509018534301597648987073648929905874768284171 = (4077109343750500431619047175478977874327599095294051211494010122430361618784654910533175867066843994684148577545452461124996 : Int) * 4076393497155038741033508429559339604844293909295640169733665357223878902230328509018534301597648987073648929905874768284171 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G032082F00LogY ^ 2) * q11EdgeS002G032082F00LogH1)) = q11EdgeS002G032082F00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G032082F00LogY ^ 2) 0 5 q11EdgeS002G032082F00LogH1 q11EdgeS002G032082F00LogH0 q11EdgeS002G032082F00LogH1_exact hBridge32
theorem q11EdgeS002G032082F00LogP0_exact : (q11EdgeS002G032082F00LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G032082F00LogP0 := by
  have hBridge1 : q11EdgeS002G032082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G032082F00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G032082F00LogP1_exact : (q11EdgeS002G032082F00LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G032082F00LogP1 := by
  have hBridge1 : q11EdgeS002G032082F00LogP1 = N3.frac (2667798590806072194025) (5065533418926914217669609) := rfl
  have hBridge2 : q11EdgeS002G032082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G032082F00LogY = N3.frac (51650736595) (2250673992147) := rfl
  have hInt4 : (2250673992147 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2250673992147 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5065533418926914217669609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (51650736595 : Int) * (51650736595 : Int) * (5065533418926914217669609 : Int) = (2667798590806072194025 : Int) * 2250673992147 * 2250673992147 := rfl
  have hBridge8 : (q11EdgeS002G032082F00LogY * q11EdgeS002G032082F00LogY) = N3.frac (2667798590806072194025) (5065533418926914217669609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G032082F00LogY ^ 2) = (q11EdgeS002G032082F00LogY * q11EdgeS002G032082F00LogY) := pow_two q11EdgeS002G032082F00LogY
  have hBridge10 : (q11EdgeS002G032082F00LogY ^ 2) = N3.frac (2667798590806072194025) (5065533418926914217669609) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5065533418926914217669609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5065533418926914217669609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (2667798590806072194025 : Int) * (5065533418926914217669609 : Int) = (2667798590806072194025 : Int) * 1 * 5065533418926914217669609 := rfl
  have hBridge15 : (q11EdgeS002G032082F00LogP0 * (q11EdgeS002G032082F00LogY ^ 2)) = N3.frac (2667798590806072194025) (5065533418926914217669609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5065533418926914217669609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5065533418926914217669609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2667798590806072194025 : Int) * 5065533418926914217669609 = (2667798590806072194025 : Int) * 5065533418926914217669609 := rfl
  have hBridge19 : (q11EdgeS002G032082F00LogP0 * (q11EdgeS002G032082F00LogY ^ 2)) = q11EdgeS002G032082F00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G032082F00LogY ^ 2) 0 q11EdgeS002G032082F00LogP0 q11EdgeS002G032082F00LogP1 q11EdgeS002G032082F00LogP0_exact hBridge19
theorem q11EdgeS002G032082F00LogP2_exact : (q11EdgeS002G032082F00LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G032082F00LogP2 := by
  have hBridge1 : q11EdgeS002G032082F00LogP2 = N3.frac (7117149321106864625965955231480277245700625) (25659628818265392615308630911905187293310682212881) := rfl
  have hBridge2 : q11EdgeS002G032082F00LogP1 = N3.frac (2667798590806072194025) (5065533418926914217669609) := rfl
  have hBridge3 : q11EdgeS002G032082F00LogY = N3.frac (51650736595) (2250673992147) := rfl
  have hInt4 : (2250673992147 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2250673992147 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5065533418926914217669609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (51650736595 : Int) * (51650736595 : Int) * (5065533418926914217669609 : Int) = (2667798590806072194025 : Int) * 2250673992147 * 2250673992147 := rfl
  have hBridge8 : (q11EdgeS002G032082F00LogY * q11EdgeS002G032082F00LogY) = N3.frac (2667798590806072194025) (5065533418926914217669609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G032082F00LogY ^ 2) = (q11EdgeS002G032082F00LogY * q11EdgeS002G032082F00LogY) := pow_two q11EdgeS002G032082F00LogY
  have hBridge10 : (q11EdgeS002G032082F00LogY ^ 2) = N3.frac (2667798590806072194025) (5065533418926914217669609) := hBridge9.trans hBridge8
  have hInt11 : (5065533418926914217669609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5065533418926914217669609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (25659628818265392615308630911905187293310682212881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2667798590806072194025 : Int) * (2667798590806072194025 : Int) * (25659628818265392615308630911905187293310682212881 : Int) = (7117149321106864625965955231480277245700625 : Int) * 5065533418926914217669609 * 5065533418926914217669609 := rfl
  have hBridge15 : (q11EdgeS002G032082F00LogP1 * (q11EdgeS002G032082F00LogY ^ 2)) = N3.frac (7117149321106864625965955231480277245700625) (25659628818265392615308630911905187293310682212881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (25659628818265392615308630911905187293310682212881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (25659628818265392615308630911905187293310682212881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7117149321106864625965955231480277245700625 : Int) * 25659628818265392615308630911905187293310682212881 = (7117149321106864625965955231480277245700625 : Int) * 25659628818265392615308630911905187293310682212881 := rfl
  have hBridge19 : (q11EdgeS002G032082F00LogP1 * (q11EdgeS002G032082F00LogY ^ 2)) = q11EdgeS002G032082F00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G032082F00LogY ^ 2) 1 q11EdgeS002G032082F00LogP1 q11EdgeS002G032082F00LogP2 q11EdgeS002G032082F00LogP1_exact hBridge19
theorem q11EdgeS002G032082F00LogP3_exact : (q11EdgeS002G032082F00LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G032082F00LogP3 := by
  have hBridge1 : q11EdgeS002G032082F00LogP3 = N3.frac (18987120929405286856941002365087245767283444765075936792063765625) (129979707296183469857511308355669793400609018300234236456632892035062033529) := rfl
  have hBridge2 : q11EdgeS002G032082F00LogP2 = N3.frac (7117149321106864625965955231480277245700625) (25659628818265392615308630911905187293310682212881) := rfl
  have hBridge3 : q11EdgeS002G032082F00LogY = N3.frac (51650736595) (2250673992147) := rfl
  have hInt4 : (2250673992147 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2250673992147 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5065533418926914217669609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (51650736595 : Int) * (51650736595 : Int) * (5065533418926914217669609 : Int) = (2667798590806072194025 : Int) * 2250673992147 * 2250673992147 := rfl
  have hBridge8 : (q11EdgeS002G032082F00LogY * q11EdgeS002G032082F00LogY) = N3.frac (2667798590806072194025) (5065533418926914217669609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G032082F00LogY ^ 2) = (q11EdgeS002G032082F00LogY * q11EdgeS002G032082F00LogY) := pow_two q11EdgeS002G032082F00LogY
  have hBridge10 : (q11EdgeS002G032082F00LogY ^ 2) = N3.frac (2667798590806072194025) (5065533418926914217669609) := hBridge9.trans hBridge8
  have hInt11 : (25659628818265392615308630911905187293310682212881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5065533418926914217669609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (129979707296183469857511308355669793400609018300234236456632892035062033529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7117149321106864625965955231480277245700625 : Int) * (2667798590806072194025 : Int) * (129979707296183469857511308355669793400609018300234236456632892035062033529 : Int) = (18987120929405286856941002365087245767283444765075936792063765625 : Int) * 25659628818265392615308630911905187293310682212881 * 5065533418926914217669609 := rfl
  have hBridge15 : (q11EdgeS002G032082F00LogP2 * (q11EdgeS002G032082F00LogY ^ 2)) = N3.frac (18987120929405286856941002365087245767283444765075936792063765625) (129979707296183469857511308355669793400609018300234236456632892035062033529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (129979707296183469857511308355669793400609018300234236456632892035062033529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (129979707296183469857511308355669793400609018300234236456632892035062033529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (18987120929405286856941002365087245767283444765075936792063765625 : Int) * 129979707296183469857511308355669793400609018300234236456632892035062033529 = (18987120929405286856941002365087245767283444765075936792063765625 : Int) * 129979707296183469857511308355669793400609018300234236456632892035062033529 := rfl
  have hBridge19 : (q11EdgeS002G032082F00LogP2 * (q11EdgeS002G032082F00LogY ^ 2)) = q11EdgeS002G032082F00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G032082F00LogY ^ 2) 2 q11EdgeS002G032082F00LogP2 q11EdgeS002G032082F00LogP3 q11EdgeS002G032082F00LogP2_exact hBridge19
theorem q11EdgeS002G032082F00LogP4_exact : (q11EdgeS002G032082F00LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G032082F00LogP4 := by
  have hBridge1 : q11EdgeS002G032082F00LogP4 = N3.frac (50653814458931904041276454537975349561350832330791026302641498190176528515047125390625) (658416551091155829123785900662756281264900357489219052208876514698387036960800527679666635002320161) := rfl
  have hBridge2 : q11EdgeS002G032082F00LogP3 = N3.frac (18987120929405286856941002365087245767283444765075936792063765625) (129979707296183469857511308355669793400609018300234236456632892035062033529) := rfl
  have hBridge3 : q11EdgeS002G032082F00LogY = N3.frac (51650736595) (2250673992147) := rfl
  have hInt4 : (2250673992147 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2250673992147 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5065533418926914217669609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (51650736595 : Int) * (51650736595 : Int) * (5065533418926914217669609 : Int) = (2667798590806072194025 : Int) * 2250673992147 * 2250673992147 := rfl
  have hBridge8 : (q11EdgeS002G032082F00LogY * q11EdgeS002G032082F00LogY) = N3.frac (2667798590806072194025) (5065533418926914217669609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G032082F00LogY ^ 2) = (q11EdgeS002G032082F00LogY * q11EdgeS002G032082F00LogY) := pow_two q11EdgeS002G032082F00LogY
  have hBridge10 : (q11EdgeS002G032082F00LogY ^ 2) = N3.frac (2667798590806072194025) (5065533418926914217669609) := hBridge9.trans hBridge8
  have hInt11 : (129979707296183469857511308355669793400609018300234236456632892035062033529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5065533418926914217669609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (658416551091155829123785900662756281264900357489219052208876514698387036960800527679666635002320161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (18987120929405286856941002365087245767283444765075936792063765625 : Int) * (2667798590806072194025 : Int) * (658416551091155829123785900662756281264900357489219052208876514698387036960800527679666635002320161 : Int) = (50653814458931904041276454537975349561350832330791026302641498190176528515047125390625 : Int) * 129979707296183469857511308355669793400609018300234236456632892035062033529 * 5065533418926914217669609 := rfl
  have hBridge15 : (q11EdgeS002G032082F00LogP3 * (q11EdgeS002G032082F00LogY ^ 2)) = N3.frac (50653814458931904041276454537975349561350832330791026302641498190176528515047125390625) (658416551091155829123785900662756281264900357489219052208876514698387036960800527679666635002320161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (658416551091155829123785900662756281264900357489219052208876514698387036960800527679666635002320161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (658416551091155829123785900662756281264900357489219052208876514698387036960800527679666635002320161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (50653814458931904041276454537975349561350832330791026302641498190176528515047125390625 : Int) * 658416551091155829123785900662756281264900357489219052208876514698387036960800527679666635002320161 = (50653814458931904041276454537975349561350832330791026302641498190176528515047125390625 : Int) * 658416551091155829123785900662756281264900357489219052208876514698387036960800527679666635002320161 := rfl
  have hBridge19 : (q11EdgeS002G032082F00LogP3 * (q11EdgeS002G032082F00LogY ^ 2)) = q11EdgeS002G032082F00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G032082F00LogY ^ 2) 3 q11EdgeS002G032082F00LogP3 q11EdgeS002G032082F00LogP4 q11EdgeS002G032082F00LogP3_exact hBridge19
theorem q11EdgeS002G032082F00LogP5_exact : (q11EdgeS002G032082F00LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G032082F00LogP5 := by
  have hBridge1 : q11EdgeS002G032082F00LogP5 = N3.frac (135134174832490777863979135365232214885527826689695100314480529282792210722706175942844585808640378916015625) (3335231043126849879027415987821277858508967743969160138872998928637719101824814234651528064943530989423894579013897537687049) := rfl
  have hBridge2 : q11EdgeS002G032082F00LogP4 = N3.frac (50653814458931904041276454537975349561350832330791026302641498190176528515047125390625) (658416551091155829123785900662756281264900357489219052208876514698387036960800527679666635002320161) := rfl
  have hBridge3 : q11EdgeS002G032082F00LogY = N3.frac (51650736595) (2250673992147) := rfl
  have hInt4 : (2250673992147 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2250673992147 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5065533418926914217669609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (51650736595 : Int) * (51650736595 : Int) * (5065533418926914217669609 : Int) = (2667798590806072194025 : Int) * 2250673992147 * 2250673992147 := rfl
  have hBridge8 : (q11EdgeS002G032082F00LogY * q11EdgeS002G032082F00LogY) = N3.frac (2667798590806072194025) (5065533418926914217669609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G032082F00LogY ^ 2) = (q11EdgeS002G032082F00LogY * q11EdgeS002G032082F00LogY) := pow_two q11EdgeS002G032082F00LogY
  have hBridge10 : (q11EdgeS002G032082F00LogY ^ 2) = N3.frac (2667798590806072194025) (5065533418926914217669609) := hBridge9.trans hBridge8
  have hInt11 : (658416551091155829123785900662756281264900357489219052208876514698387036960800527679666635002320161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5065533418926914217669609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3335231043126849879027415987821277858508967743969160138872998928637719101824814234651528064943530989423894579013897537687049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (50653814458931904041276454537975349561350832330791026302641498190176528515047125390625 : Int) * (2667798590806072194025 : Int) * (3335231043126849879027415987821277858508967743969160138872998928637719101824814234651528064943530989423894579013897537687049 : Int) = (135134174832490777863979135365232214885527826689695100314480529282792210722706175942844585808640378916015625 : Int) * 658416551091155829123785900662756281264900357489219052208876514698387036960800527679666635002320161 * 5065533418926914217669609 := rfl
  have hBridge15 : (q11EdgeS002G032082F00LogP4 * (q11EdgeS002G032082F00LogY ^ 2)) = N3.frac (135134174832490777863979135365232214885527826689695100314480529282792210722706175942844585808640378916015625) (3335231043126849879027415987821277858508967743969160138872998928637719101824814234651528064943530989423894579013897537687049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3335231043126849879027415987821277858508967743969160138872998928637719101824814234651528064943530989423894579013897537687049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3335231043126849879027415987821277858508967743969160138872998928637719101824814234651528064943530989423894579013897537687049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (135134174832490777863979135365232214885527826689695100314480529282792210722706175942844585808640378916015625 : Int) * 3335231043126849879027415987821277858508967743969160138872998928637719101824814234651528064943530989423894579013897537687049 = (135134174832490777863979135365232214885527826689695100314480529282792210722706175942844585808640378916015625 : Int) * 3335231043126849879027415987821277858508967743969160138872998928637719101824814234651528064943530989423894579013897537687049 := rfl
  have hBridge19 : (q11EdgeS002G032082F00LogP4 * (q11EdgeS002G032082F00LogY ^ 2)) = q11EdgeS002G032082F00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G032082F00LogY ^ 2) 4 q11EdgeS002G032082F00LogP4 q11EdgeS002G032082F00LogP5 q11EdgeS002G032082F00LogP4_exact hBridge19
theorem q11EdgeS002G032082F00LogP6_exact : (q11EdgeS002G032082F00LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G032082F00LogP6 := by
  have hBridge1 : q11EdgeS002G032082F00LogP6 = N3.frac (360510761187860284168510527285182202554863348604920635628832194971872558746141994140044604737091220971575341828008816054931640625) (16894724308801530348369951035348532836270962054108143314292458855235085741401221504809474405272617948866775790019796830676017228725817931188720193841) := rfl
  have hBridge2 : q11EdgeS002G032082F00LogP5 = N3.frac (135134174832490777863979135365232214885527826689695100314480529282792210722706175942844585808640378916015625) (3335231043126849879027415987821277858508967743969160138872998928637719101824814234651528064943530989423894579013897537687049) := rfl
  have hBridge3 : q11EdgeS002G032082F00LogY = N3.frac (51650736595) (2250673992147) := rfl
  have hInt4 : (2250673992147 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2250673992147 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5065533418926914217669609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (51650736595 : Int) * (51650736595 : Int) * (5065533418926914217669609 : Int) = (2667798590806072194025 : Int) * 2250673992147 * 2250673992147 := rfl
  have hBridge8 : (q11EdgeS002G032082F00LogY * q11EdgeS002G032082F00LogY) = N3.frac (2667798590806072194025) (5065533418926914217669609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G032082F00LogY ^ 2) = (q11EdgeS002G032082F00LogY * q11EdgeS002G032082F00LogY) := pow_two q11EdgeS002G032082F00LogY
  have hBridge10 : (q11EdgeS002G032082F00LogY ^ 2) = N3.frac (2667798590806072194025) (5065533418926914217669609) := hBridge9.trans hBridge8
  have hInt11 : (3335231043126849879027415987821277858508967743969160138872998928637719101824814234651528064943530989423894579013897537687049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5065533418926914217669609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16894724308801530348369951035348532836270962054108143314292458855235085741401221504809474405272617948866775790019796830676017228725817931188720193841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (135134174832490777863979135365232214885527826689695100314480529282792210722706175942844585808640378916015625 : Int) * (2667798590806072194025 : Int) * (16894724308801530348369951035348532836270962054108143314292458855235085741401221504809474405272617948866775790019796830676017228725817931188720193841 : Int) = (360510761187860284168510527285182202554863348604920635628832194971872558746141994140044604737091220971575341828008816054931640625 : Int) * 3335231043126849879027415987821277858508967743969160138872998928637719101824814234651528064943530989423894579013897537687049 * 5065533418926914217669609 := rfl
  have hBridge15 : (q11EdgeS002G032082F00LogP5 * (q11EdgeS002G032082F00LogY ^ 2)) = N3.frac (360510761187860284168510527285182202554863348604920635628832194971872558746141994140044604737091220971575341828008816054931640625) (16894724308801530348369951035348532836270962054108143314292458855235085741401221504809474405272617948866775790019796830676017228725817931188720193841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (16894724308801530348369951035348532836270962054108143314292458855235085741401221504809474405272617948866775790019796830676017228725817931188720193841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (16894724308801530348369951035348532836270962054108143314292458855235085741401221504809474405272617948866775790019796830676017228725817931188720193841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (360510761187860284168510527285182202554863348604920635628832194971872558746141994140044604737091220971575341828008816054931640625 : Int) * 16894724308801530348369951035348532836270962054108143314292458855235085741401221504809474405272617948866775790019796830676017228725817931188720193841 = (360510761187860284168510527285182202554863348604920635628832194971872558746141994140044604737091220971575341828008816054931640625 : Int) * 16894724308801530348369951035348532836270962054108143314292458855235085741401221504809474405272617948866775790019796830676017228725817931188720193841 := rfl
  have hBridge19 : (q11EdgeS002G032082F00LogP5 * (q11EdgeS002G032082F00LogY ^ 2)) = q11EdgeS002G032082F00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G032082F00LogY ^ 2) 5 q11EdgeS002G032082F00LogP5 q11EdgeS002G032082F00LogP6 q11EdgeS002G032082F00LogP5_exact hBridge19
def q11EdgeS002G032082F00LogPositive : QI := ⟨((1168422209939 : Rat) / 549755813888), ((292105552485 : Rat) / 137438953472)⟩
theorem q11EdgeS002G032082F00LogPositive_exact : logPos q11EdgeS002G032082F00LogArgument q11EdgeS002G032082F00LogK = q11EdgeS002G032082F00LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G032082F00LogArgument q11EdgeS002G032082F00LogK q11EdgeS002G032082F00LogDown q11EdgeS002G032082F00LogUp q11EdgeS002G032082F00LogY q11EdgeS002G032082F00LogH0 q11EdgeS002G032082F00LogP6 q11EdgeS002G032082F00LogPositive
    q11EdgeS002G032082F00LogDown_exact q11EdgeS002G032082F00LogUp_exact q11EdgeS002G032082F00LogY_exact q11EdgeS002G032082F00LogH0_exact q11EdgeS002G032082F00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G032082F00LogDown = N3.frac (1151162364371) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G032082F00LogUp = N3.frac (287790591093) (274877906944) := rfl
  have hBridge6 : q11EdgeS002G032082F00LogY = N3.frac (51650736595) (2250673992147) := rfl
  have hBridge7 : q11EdgeS002G032082F00LogH0 = N3.frac (4077109343750500431619047175478977874327599095294051211494010122430361618784654910533175867066843994684148577545452461124996) (4076393497155038741033508429559339604844293909295640169733665357223878902230328509018534301597648987073648929905874768284171) := rfl
  have hBridge8 : q11EdgeS002G032082F00LogP6 = N3.frac (360510761187860284168510527285182202554863348604920635628832194971872558746141994140044604737091220971575341828008816054931640625) (16894724308801530348369951035348532836270962054108143314292458855235085741401221504809474405272617948866775790019796830676017228725817931188720193841) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1151162364371 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1151162364370 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G032082F00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2250673992147 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2250673992146 rfl
  have hInt15 : (0 : Int) * 2250673992147 ≤ (51650736595 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 51650736595 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS002G032082F00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2250673992147 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4076393497155038741033508429559339604844293909295640169733665357223878902230328509018534301597648987073648929905874768284171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (9174632825804001530278331317853895408463832433167815573676485291286022374119221367492010889391437165886660236177609741682373725918405137 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (51650736595 : Int) * (4077109343750500431619047175478977874327599095294051211494010122430361618784654910533175867066843994684148577545452461124996 : Int) * (9174632825804001530278331317853895408463832433167815573676485291286022374119221367492010889391437165886660236177609741682373725918405137 : Int) = (210585700783070407192989215045543429146727833609793343195317753253914309202444014811922357718680294427388538400644096709661645766428620 : Int) * 2250673992147 * 4076393497155038741033508429559339604844293909295640169733665357223878902230328509018534301597648987073648929905874768284171 := rfl
  have hBridge21 : (q11EdgeS002G032082F00LogY * q11EdgeS002G032082F00LogH0) = N3.frac (210585700783070407192989215045543429146727833609793343195317753253914309202444014811922357718680294427388538400644096709661645766428620) (9174632825804001530278331317853895408463832433167815573676485291286022374119221367492010889391437165886660236177609741682373725918405137) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (9174632825804001530278331317853895408463832433167815573676485291286022374119221367492010889391437165886660236177609741682373725918405137 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (9174632825804001530278331317853895408463832433167815573676485291286022374119221367492010889391437165886660236177609741682373725918405137 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (210585700783070407192989215045543429146727833609793343195317753253914309202444014811922357718680294427388538400644096709661645766428620 : Int) * (9174632825804001530278331317853895408463832433167815573676485291286022374119221367492010889391437165886660236177609741682373725918405137 : Int) = (421171401566140814385978430091086858293455667219586686390635506507828618404888029623844715437360588854777076801288193419323291532857240 : Int) * 1 * 9174632825804001530278331317853895408463832433167815573676485291286022374119221367492010889391437165886660236177609741682373725918405137 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS002G032082F00LogY * q11EdgeS002G032082F00LogH0)) = N3.frac (421171401566140814385978430091086858293455667219586686390635506507828618404888029623844715437360588854777076801288193419323291532857240) (9174632825804001530278331317853895408463832433167815573676485291286022374119221367492010889391437165886660236177609741682373725918405137) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2250673992147 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (16894724308801530348369951035348532836270962054108143314292458855235085741401221504809474405272617948866775790019796830676017228725817931188720193841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (38024516606313305518268773350782798312149282886931926334840616094408691975781324481891766520343741624841912981976225933059449888946488249276393419927879151766627 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (51650736595 : Int) * (360510761187860284168510527285182202554863348604920635628832194971872558746141994140044604737091220971575341828008816054931640625 : Int) * (38024516606313305518268773350782798312149282886931926334840616094408691975781324481891766520343741624841912981976225933059449888946488249276393419927879151766627 : Int) = (18620646365777120849249585838291506390743182855012416471744783889947872965705643611795477420826387880889777962955569151391081220653076171875 : Int) * 2250673992147 * 16894724308801530348369951035348532836270962054108143314292458855235085741401221504809474405272617948866775790019796830676017228725817931188720193841 := rfl
  have hBridge31 : (q11EdgeS002G032082F00LogY * q11EdgeS002G032082F00LogP6) = N3.frac (18620646365777120849249585838291506390743182855012416471744783889947872965705643611795477420826387880889777962955569151391081220653076171875) (38024516606313305518268773350782798312149282886931926334840616094408691975781324481891766520343741624841912981976225933059449888946488249276393419927879151766627) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2250673992147 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2250673992147 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5065533418926914217669609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (51650736595 : Int) * (51650736595 : Int) * (5065533418926914217669609 : Int) = (2667798590806072194025 : Int) * 2250673992147 * 2250673992147 := rfl
  have hBridge36 : (q11EdgeS002G032082F00LogY * q11EdgeS002G032082F00LogY) = N3.frac (2667798590806072194025) (5065533418926914217669609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS002G032082F00LogY ^ 2) = (q11EdgeS002G032082F00LogY * q11EdgeS002G032082F00LogY) := pow_two q11EdgeS002G032082F00LogY
  have hBridge38 : (q11EdgeS002G032082F00LogY ^ 2) = N3.frac (2667798590806072194025) (5065533418926914217669609) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5065533418926914217669609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5065533418926914217669609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5065533418926914217669609 - (2667798590806072194025 : Int) * 1) * (5065533418926914217669609 : Int) = (5062865620336108145475584 : Int) * 1 * 5065533418926914217669609 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS002G032082F00LogY ^ 2)) = N3.frac (5062865620336108145475584) (5065533418926914217669609) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (38024516606313305518268773350782798312149282886931926334840616094408691975781324481891766520343741624841912981976225933059449888946488249276393419927879151766627 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5065533418926914217669609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (38004490728793797570469597357536513368156641904366703412725536154889542246254403437462209137826976296430415456459758574765325052331829464779018349291316080279552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5062865620336108145475584 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (18620646365777120849249585838291506390743182855012416471744783889947872965705643611795477420826387880889777962955569151391081220653076171875 : Int) * 5065533418926914217669609 * (38004490728793797570469597357536513368156641904366703412725536154889542246254403437462209137826976296430415456459758574765325052331829464779018349291316080279552 : Int) = (18620646365777120849249585838291506390743182855012416471744783889947872965705643611795477420826387880889777962955569151391081220653076171875 : Int) * 38024516606313305518268773350782798312149282886931926334840616094408691975781324481891766520343741624841912981976225933059449888946488249276393419927879151766627 * (5062865620336108145475584 : Int) := rfl
  have hBridge49 : ((q11EdgeS002G032082F00LogY * q11EdgeS002G032082F00LogP6) / ((1 : Rat) - (q11EdgeS002G032082F00LogY ^ 2))) = N3.frac (18620646365777120849249585838291506390743182855012416471744783889947872965705643611795477420826387880889777962955569151391081220653076171875) (38004490728793797570469597357536513368156641904366703412725536154889542246254403437462209137826976296430415456459758574765325052331829464779018349291316080279552) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (38004490728793797570469597357536513368156641904366703412725536154889542246254403437462209137826976296430415456459758574765325052331829464779018349291316080279552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (19002245364396898785234798678768256684078320952183351706362768077444771123127201718731104568913488148215207728229879287382662526165914732389509174645658040139776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (18620646365777120849249585838291506390743182855012416471744783889947872965705643611795477420826387880889777962955569151391081220653076171875 : Int) * (19002245364396898785234798678768256684078320952183351706362768077444771123127201718731104568913488148215207728229879287382662526165914732389509174645658040139776 : Int) = (18620646365777120849249585838291506390743182855012416471744783889947872965705643611795477420826387880889777962955569151391081220653076171875 : Int) * 1 * 38004490728793797570469597357536513368156641904366703412725536154889542246254403437462209137826976296430415456459758574765325052331829464779018349291316080279552 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS002G032082F00LogY * q11EdgeS002G032082F00LogP6) / ((1 : Rat) - (q11EdgeS002G032082F00LogY ^ 2)))) = N3.frac (18620646365777120849249585838291506390743182855012416471744783889947872965705643611795477420826387880889777962955569151391081220653076171875) (19002245364396898785234798678768256684078320952183351706362768077444771123127201718731104568913488148215207728229879287382662526165914732389509174645658040139776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge60 : (q11EdgeS002G032082F00LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS002G032082F00LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS002G032082F00LogK : Rat) = N3.frac (3) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (3 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS002G032082F00LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((287790591093 : Int) * 1099511627776 - (1151162364371 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS002G032082F00LogUp - q11EdgeS002G032082F00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1151162364371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1151162364371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1151162364371 : Int) = (1 : Int) * 1099511627776 * (1151162364371 : Int) := rfl
  have hBridge76 : ((q11EdgeS002G032082F00LogUp - q11EdgeS002G032082F00LogDown) / q11EdgeS002G032082F00LogDown) = N3.frac (1) (1151162364371) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (9174632825804001530278331317853895408463832433167815573676485291286022374119221367492010889391437165886660236177609741682373725918405137 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (19002245364396898785234798678768256684078320952183351706362768077444771123127201718731104568913488148215207728229879287382662526165914732389509174645658040139776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (209024699008365886637582785466450823524861530474016868769990448851892482354399218906042150258048369630367285010528672161209287787825062056284600921102238441537536 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((421171401566140814385978430091086858293455667219586686390635506507828618404888029623844715437360588854777076801288193419323291532857240 : Int) * 19002245364396898785234798678768256684078320952183351706362768077444771123127201718731104568913488148215207728229879287382662526165914732389509174645658040139776 - (18620646365777120849249585838291506390743182855012416471744783889947872965705643611795477420826387880889777962955569151391081220653076171875 : Int) * 9174632825804001530278331317853895408463832433167815573676485291286022374119221367492010889391437165886660236177609741682373725918405137) * (209024699008365886637582785466450823524861530474016868769990448851892482354399218906042150258048369630367285010528672161209287787825062056284600921102238441537536 : Int) = (9595503941660944307531111393925482892929031592320710503453705109826695617752223837671540867419176707015865039058865012925434199231870945605020064522435961436095 : Int) * 9174632825804001530278331317853895408463832433167815573676485291286022374119221367492010889391437165886660236177609741682373725918405137 * 19002245364396898785234798678768256684078320952183351706362768077444771123127201718731104568913488148215207728229879287382662526165914732389509174645658040139776 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS002G032082F00LogY * q11EdgeS002G032082F00LogH0)) - ((2 : Rat) * ((q11EdgeS002G032082F00LogY * q11EdgeS002G032082F00LogP6) / ((1 : Rat) - (q11EdgeS002G032082F00LogY ^ 2))))) = N3.frac (9595503941660944307531111393925482892929031592320710503453705109826695617752223837671540867419176707015865039058865012925434199231870945605020064522435961436095) (209024699008365886637582785466450823524861530474016868769990448851892482354399218906042150258048369630367285010528672161209287787825062056284600921102238441537536) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS002G032082F00LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (209024699008365886637582785466450823524861530474016868769990448851892482354399218906042150258048369630367285010528672161209287787825062056284600921102238441537536 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (99670743469412749594489472134805118334227338063248094925875877786585084130477532818814349297546562972243921761764846878628391164696246173994350872565383168000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((9595503941660944307531111393925482892929031592320710503453705109826695617752223837671540867419176707015865039058865012925434199231870945605020064522435961436095 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 209024699008365886637582785466450823524861530474016868769990448851892482354399218906042150258048369630367285010528672161209287787825062056284600921102238441537536) * (99670743469412749594489472134805118334227338063248094925875877786585084130477532818814349297546562972243921761764846878628391164696246173994350872565383168000000000000000000000 : Int) = (211834977291479576009157118356827791855158296567104546978264427491458220147480920166158578371709508932560322346046785945753914912808169128544210785820586471696365906791487876043 : Int) * 209024699008365886637582785466450823524861530474016868769990448851892482354399218906042150258048369630367285010528672161209287787825062056284600921102238441537536 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS002G032082F00LogY * q11EdgeS002G032082F00LogH0)) - ((2 : Rat) * ((q11EdgeS002G032082F00LogY * q11EdgeS002G032082F00LogP6) / ((1 : Rat) - (q11EdgeS002G032082F00LogY ^ 2))))) + ((q11EdgeS002G032082F00LogK : Rat) * L2.lo)) = N3.frac (211834977291479576009157118356827791855158296567104546978264427491458220147480920166158578371709508932560322346046785945753914912808169128544210785820586471696365906791487876043) (99670743469412749594489472134805118334227338063248094925875877786585084130477532818814349297546562972243921761764846878628391164696246173994350872565383168000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (9174632825804001530278331317853895408463832433167815573676485291286022374119221367492010889391437165886660236177609741682373725918405137 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (19002245364396898785234798678768256684078320952183351706362768077444771123127201718731104568913488148215207728229879287382662526165914732389509174645658040139776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (209024699008365886637582785466450823524861530474016868769990448851892482354399218906042150258048369630367285010528672161209287787825062056284600921102238441537536 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((421171401566140814385978430091086858293455667219586686390635506507828618404888029623844715437360588854777076801288193419323291532857240 : Int) * 19002245364396898785234798678768256684078320952183351706362768077444771123127201718731104568913488148215207728229879287382662526165914732389509174645658040139776 + (18620646365777120849249585838291506390743182855012416471744783889947872965705643611795477420826387880889777962955569151391081220653076171875 : Int) * 9174632825804001530278331317853895408463832433167815573676485291286022374119221367492010889391437165886660236177609741682373725918405137) * (209024699008365886637582785466450823524861530474016868769990448851892482354399218906042150258048369630367285010528672161209287787825062056284600921102238441537536 : Int) = (9595503941660944307940765613972579551612522480763123644050055132636968780130609083250394072664700866475365542317045546305009314416893466935623851376803637217345 : Int) * 9174632825804001530278331317853895408463832433167815573676485291286022374119221367492010889391437165886660236177609741682373725918405137 * 19002245364396898785234798678768256684078320952183351706362768077444771123127201718731104568913488148215207728229879287382662526165914732389509174645658040139776 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS002G032082F00LogY * q11EdgeS002G032082F00LogH0)) + ((2 : Rat) * ((q11EdgeS002G032082F00LogY * q11EdgeS002G032082F00LogP6) / ((1 : Rat) - (q11EdgeS002G032082F00LogY ^ 2))))) = N3.frac (9595503941660944307940765613972579551612522480763123644050055132636968780130609083250394072664700866475365542317045546305009314416893466935623851376803637217345) (209024699008365886637582785466450823524861530474016868769990448851892482354399218906042150258048369630367285010528672161209287787825062056284600921102238441537536) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (209024699008365886637582785466450823524861530474016868769990448851892482354399218906042150258048369630367285010528672161209287787825062056284600921102238441537536 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1151162364371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (209024699008365886637582785466450823524861530474016868769990448851892482354399218906042150258048369630367285010528672161209287787825062056284600921102238441537536 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((9595503941660944307940765613972579551612522480763123644050055132636968780130609083250394072664700866475365542317045546305009314416893466935623851376803637217345 : Int) * 1151162364371 + (1 : Int) * 209024699008365886637582785466450823524861530474016868769990448851892482354399218906042150258048369630367285010528672161209287787825062056284600921102238441537536) * (209024699008365886637582785466450823524861530474016868769990448851892482354399218906042150258048369630367285010528672161209287787825062056284600921102238441537536 : Int) = (9595503941842521386446609460785412565929944845010169018561936790041538300920464570691749333185795654981430880546446733127879447660690575954362006206136422352961 : Int) * 209024699008365886637582785466450823524861530474016868769990448851892482354399218906042150258048369630367285010528672161209287787825062056284600921102238441537536 * 1151162364371 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS002G032082F00LogY * q11EdgeS002G032082F00LogH0)) + ((2 : Rat) * ((q11EdgeS002G032082F00LogY * q11EdgeS002G032082F00LogP6) / ((1 : Rat) - (q11EdgeS002G032082F00LogY ^ 2))))) + ((q11EdgeS002G032082F00LogUp - q11EdgeS002G032082F00LogDown) / q11EdgeS002G032082F00LogDown)) = N3.frac (9595503941842521386446609460785412565929944845010169018561936790041538300920464570691749333185795654981430880546446733127879447660690575954362006206136422352961) (209024699008365886637582785466450823524861530474016868769990448851892482354399218906042150258048369630367285010528672161209287787825062056284600921102238441537536) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS002G032082F00LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (209024699008365886637582785466450823524861530474016868769990448851892482354399218906042150258048369630367285010528672161209287787825062056284600921102238441537536 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (99670743469412749594489472134805118334227338063248094925875877786585084130477532818814349297546562972243921761764846878628391164696246173994350872565383168000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((9595503941842521386446609460785412565929944845010169018561936790041538300920464570691749333185795654981430880546446733127879447660690575954362006206136422352961 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 209024699008365886637582785466450823524861530474016868769990448851892482354399218906042150258048369630367285010528672161209287787825062056284600921102238441537536) * (99670743469412749594489472134805118334227338063248094925875877786585084130477532818814349297546562972243921761764846878628391164696246173994350872565383168000000000000000000000 : Int) = (211834977291566158707761021251746723498126313005154250092622765023328534406761226066530075484379366246042460165461748155976896891920987678097590705372042754829739073239750431797 : Int) * 209024699008365886637582785466450823524861530474016868769990448851892482354399218906042150258048369630367285010528672161209287787825062056284600921102238441537536 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS002G032082F00LogY * q11EdgeS002G032082F00LogH0)) + ((2 : Rat) * ((q11EdgeS002G032082F00LogY * q11EdgeS002G032082F00LogP6) / ((1 : Rat) - (q11EdgeS002G032082F00LogY ^ 2))))) + ((q11EdgeS002G032082F00LogUp - q11EdgeS002G032082F00LogDown) / q11EdgeS002G032082F00LogDown)) + ((q11EdgeS002G032082F00LogK : Rat) * L2.hi)) = N3.frac (211834977291566158707761021251746723498126313005154250092622765023328534406761226066530075484379366246042460165461748155976896891920987678097590705372042754829739073239750431797) (99670743469412749594489472134805118334227338063248094925875877786585084130477532818814349297546562972243921761764846878628391164696246173994350872565383168000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (99670743469412749594489472134805118334227338063248094925875877786585084130477532818814349297546562972243921761764846878628391164696246173994350872565383168000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (2336844419878 : Int) * 99670743469412749594489472134805118334227338063248094925875877786585084130477532818814349297546562972243921761764846878628391164696246173994350872565383168000000000000000000000 ≤ (211834977291479576009157118356827791855158296567104546978264427491458220147480920166158578371709508932560322346046785945753914912808169128544210785820586471696365906791487876043 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 57910369815030829816102860048187952869290803795491725263504354678911078700398726417134996690869464730175448327064793701251005203850671449613196536090016696019128009007843770368 rfl
  have hInt114 : (211834977291479576009157118356827791855158296567104546978264427491458220147480920166158578371709508932560322346046785945753914912808169128544210785820586471696365906791487876043 : Int) * 1099511627776 < ((2336844419878 : Int)+1) * 99670743469412749594489472134805118334227338063248094925875877786585084130477532818814349297546562972243921761764846878628391164696246173994350872565383168000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 41760373654381919778386612086617165464936534267756369662371523107674005430078806401679352606677098242068473434700053177377385960845574724381154336475366471980871990992156229631 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS002G032082F00LogY * q11EdgeS002G032082F00LogH0)) - ((2 : Rat) * ((q11EdgeS002G032082F00LogY * q11EdgeS002G032082F00LogP6) / ((1 : Rat) - (q11EdgeS002G032082F00LogY ^ 2))))) + ((q11EdgeS002G032082F00LogK : Rat) * L2.lo))) = N3.frac (2336844419878) 1099511627776 := root129_rdn_cert (2336844419878 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (99670743469412749594489472134805118334227338063248094925875877786585084130477532818814349297546562972243921761764846878628391164696246173994350872565383168000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((2336844419880 : Int)-1) * 99670743469412749594489472134805118334227338063248094925875877786585084130477532818814349297546562972243921761764846878628391164696246173994350872565383168000000000000000000000 < (211834977291566158707761021251746723498126313005154250092622765023328534406761226066530075484379366246042460165461748155976896891920987678097590705372042754829739073239750431797 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 53438310224834154880566598232020652241017999793916007761591985846278849346603267064039535429726566283247762337097570601671769805918498424192471322802497479187679173118338793471 rfl
  have hInt118 : (211834977291566158707761021251746723498126313005154250092622765023328534406761226066530075484379366246042460165461748155976896891920987678097590705372042754829739073239750431797 : Int) * 1099511627776 ≤ (2336844419880 : Int) * 99670743469412749594489472134805118334227338063248094925875877786585084130477532818814349297546562972243921761764846878628391164696246173994350872565383168000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 46232433244578594713922873902784466093209338269332087164283891940306234783874265754774813867819996688996159424667276276956621358777747749801879549762885688812320826881661206528 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS002G032082F00LogY * q11EdgeS002G032082F00LogH0)) + ((2 : Rat) * ((q11EdgeS002G032082F00LogY * q11EdgeS002G032082F00LogP6) / ((1 : Rat) - (q11EdgeS002G032082F00LogY ^ 2))))) + ((q11EdgeS002G032082F00LogUp - q11EdgeS002G032082F00LogDown) / q11EdgeS002G032082F00LogDown)) + ((q11EdgeS002G032082F00LogK : Rat) * L2.hi))) = N3.frac (2336844419880) 1099511627776 := root129_rup_cert (2336844419880 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS002G032082F00LogPositive.lo = N3.frac (1168422209939) (549755813888) := rfl
  have hBridge121 : q11EdgeS002G032082F00LogPositive.hi = N3.frac (292105552485) (137438953472) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (2336844419878 : Int) * 549755813888 = (1168422209939 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS002G032082F00LogY * q11EdgeS002G032082F00LogH0)) - ((2 : Rat) * ((q11EdgeS002G032082F00LogY * q11EdgeS002G032082F00LogP6) / ((1 : Rat) - (q11EdgeS002G032082F00LogY ^ 2))))) + ((q11EdgeS002G032082F00LogK : Rat) * L2.lo))) = q11EdgeS002G032082F00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (2336844419880 : Int) * 137438953472 = (292105552485 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS002G032082F00LogY * q11EdgeS002G032082F00LogH0)) + ((2 : Rat) * ((q11EdgeS002G032082F00LogY * q11EdgeS002G032082F00LogP6) / ((1 : Rat) - (q11EdgeS002G032082F00LogY ^ 2))))) + ((q11EdgeS002G032082F00LogUp - q11EdgeS002G032082F00LogDown) / q11EdgeS002G032082F00LogDown)) + ((q11EdgeS002G032082F00LogK : Rat) * L2.hi))) = q11EdgeS002G032082F00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS002G032082F00LogValue : QI := ⟨((1168422209939 : Rat) / 549755813888), ((292105552485 : Rat) / 137438953472)⟩
theorem q11EdgeS002G032082F00LogValue_exact : logI q11EdgeS002G032082F00LogArgument = q11EdgeS002G032082F00LogValue := by
  refine q11LogI082_exact q11EdgeS002G032082F00LogArgument q11EdgeS002G032082F00LogK q11EdgeS002G032082F00LogPositive q11EdgeS002G032082F00LogValue q11EdgeS002G032082F00LogK_exact q11EdgeS002G032082F00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G032082F00LogArgument = N3.frac (212540519545333455333597649293569840690068681) (25375522585510466609490674353897242025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25375522585510466609490674353897242025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25375522585510466609490674353897242024999999 rfl
  have hInt7 : (0 : Int) * 25375522585510466609490674353897242025000000 < (212540519545333455333597649293569840690068681 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 212540519545333455333597649293569840690068680 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G032082F00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G032082F00LogPositive.lo = N3.frac (1168422209939) (549755813888) := rfl
  have hBridge10 : q11EdgeS002G032082F00LogPositive.hi = N3.frac (292105552485) (137438953472) := rfl
  have hBridge11 : q11EdgeS002G032082F00LogValue.lo = N3.frac (1168422209939) (549755813888) := rfl
  have hBridge12 : q11EdgeS002G032082F00LogValue.hi = N3.frac (292105552485) (137438953472) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1168422209939 : Int) * 549755813888 = (1168422209939 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS002G032082F00LogPositive.lo = q11EdgeS002G032082F00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (292105552485 : Int) * 137438953472 = (292105552485 : Int) * 137438953472 := rfl
  have hBridge20 : q11EdgeS002G032082F00LogPositive.hi = q11EdgeS002G032082F00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G032082F00AtanMagnitude : Rat := ((14545086819252662168541 : Rat) / 990438774350000000000)
def q11EdgeS002G032082F00AtanReduced : Rat := ((990438774350000000000 : Rat) / 14545086819252662168541)
def q11EdgeS002G032082F00AtanRatio : Rat := ((990438774350000000000 : Rat) / 14545086819252662168541)
def q11EdgeS002G032082F00AtanDown : Rat := ((74870570559 : Rat) / 1099511627776)
def q11EdgeS002G032082F00AtanUp : Rat := ((1169852665 : Rat) / 17179869184)
def q11EdgeS002G032082F00AtanIndex : Nat := 0
theorem q11EdgeS002G032082F00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G032082F00AtanArgument = q11EdgeS002G032082F00AtanMagnitude := by
  have hBridge1 : q11EdgeS002G032082F00AtanArgument = N3.frac (14545086819252662168541) (990438774350000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (990438774350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 990438774349999999999 rfl
  have hInt5 : (0 : Int) * 990438774350000000000 ≤ (14545086819252662168541 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14545086819252662168541 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G032082F00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G032082F00AtanMagnitude = N3.frac (14545086819252662168541) (990438774350000000000) := rfl
  have hInt8 : (990438774350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (990438774350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (14545086819252662168541 : Int) * 990438774350000000000 = (14545086819252662168541 : Int) * 990438774350000000000 := rfl
  have hBridge11 : q11EdgeS002G032082F00AtanArgument = q11EdgeS002G032082F00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G032082F00AtanReduced_exact : q11AtanPArg082 q11EdgeS002G032082F00AtanMagnitude = q11EdgeS002G032082F00AtanReduced := by
  have hBridge1 : q11EdgeS002G032082F00AtanMagnitude = N3.frac (14545086819252662168541) (990438774350000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (990438774350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 990438774349999999999 rfl
  have hInt5 : (1 : Int) * 990438774350000000000 < (14545086819252662168541 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13554648044902662168540 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G032082F00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (990438774350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (14545086819252662168541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (14545086819252662168541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 990438774350000000000 * (14545086819252662168541 : Int) = (990438774350000000000 : Int) * 1 * (14545086819252662168541 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G032082F00AtanMagnitude) = N3.frac (990438774350000000000) (14545086819252662168541) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G032082F00AtanReduced = N3.frac (990438774350000000000) (14545086819252662168541) := rfl
  have hInt14 : (14545086819252662168541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (14545086819252662168541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (990438774350000000000 : Int) * 14545086819252662168541 = (990438774350000000000 : Int) * 14545086819252662168541 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G032082F00AtanMagnitude) = q11EdgeS002G032082F00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G032082F00AtanIndex_exact : atIdx q11EdgeS002G032082F00AtanReduced = q11EdgeS002G032082F00AtanIndex := by
  have hBridge1 : q11EdgeS002G032082F00AtanReduced = N3.frac (990438774350000000000) (14545086819252662168541) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (14545086819252662168541 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14545086819252662168540 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (990438774350000000000 : Int) * 8 < (1 : Int) * 14545086819252662168541 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6621576624452662168540 rfl
  have hBridge13 : q11EdgeS002G032082F00AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G032082F00AtanIndex]
theorem q11EdgeS002G032082F00AtanRatio_exact : (q11EdgeS002G032082F00AtanReduced - (q11EdgeS002G032082F00AtanIndex : Rat) / 4) / (1 + q11EdgeS002G032082F00AtanReduced * ((q11EdgeS002G032082F00AtanIndex : Rat) / 4)) = q11EdgeS002G032082F00AtanRatio := by
  have hBridge1 : q11EdgeS002G032082F00AtanReduced = N3.frac (990438774350000000000) (14545086819252662168541) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G032082F00AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G032082F00AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G032082F00AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G032082F00AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (14545086819252662168541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14545086819252662168541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((990438774350000000000 : Int) * 1 - (0 : Int) * 14545086819252662168541) * (14545086819252662168541 : Int) = (990438774350000000000 : Int) * 14545086819252662168541 * 1 := rfl
  have hBridge16 : (q11EdgeS002G032082F00AtanReduced - ((q11EdgeS002G032082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (990438774350000000000) (14545086819252662168541) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (14545086819252662168541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (990438774350000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 14545086819252662168541 * 1 := rfl
  have hBridge22 : (q11EdgeS002G032082F00AtanReduced * ((q11EdgeS002G032082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G032082F00AtanReduced * ((q11EdgeS002G032082F00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (14545086819252662168541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (14545086819252662168541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (990438774350000000000 : Int) * 1 * (14545086819252662168541 : Int) = (990438774350000000000 : Int) * 14545086819252662168541 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G032082F00AtanReduced - ((q11EdgeS002G032082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G032082F00AtanReduced * ((q11EdgeS002G032082F00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (990438774350000000000) (14545086819252662168541) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G032082F00AtanRatio = N3.frac (990438774350000000000) (14545086819252662168541) := rfl
  have hInt35 : (14545086819252662168541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (14545086819252662168541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (990438774350000000000 : Int) * 14545086819252662168541 = (990438774350000000000 : Int) * 14545086819252662168541 := rfl
  have hBridge38 : ((q11EdgeS002G032082F00AtanReduced - ((q11EdgeS002G032082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G032082F00AtanReduced * ((q11EdgeS002G032082F00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G032082F00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G032082F00AtanDown_exact : rdn q11EdgeS002G032082F00AtanRatio = q11EdgeS002G032082F00AtanDown := by
  have hBridge1 : q11EdgeS002G032082F00AtanRatio = N3.frac (990438774350000000000) (14545086819252662168541) := rfl
  have hInt2 : 0 < (14545086819252662168541 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (74870570559 : Int) * 14545086819252662168541 ≤ (990438774350000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10397533807261109415581 rfl
  have hInt4 : (990438774350000000000 : Int) * 1099511627776 < ((74870570559 : Int)+1) * 14545086819252662168541 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4147553011991552752959 rfl
  have hBridge5 : (rdn q11EdgeS002G032082F00AtanRatio) = N3.frac (74870570559) 1099511627776 := root129_rdn_cert (74870570559 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G032082F00AtanDown = N3.frac (74870570559) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (74870570559 : Int) * 1099511627776 = (74870570559 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G032082F00AtanRatio) = q11EdgeS002G032082F00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G032082F00AtanUp_exact : rup q11EdgeS002G032082F00AtanRatio = q11EdgeS002G032082F00AtanUp := by
  have hBridge1 : q11EdgeS002G032082F00AtanRatio = N3.frac (990438774350000000000) (14545086819252662168541) := rfl
  have hInt2 : 0 < (14545086819252662168541 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((74870570560 : Int)-1) * 14545086819252662168541 < (990438774350000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10397533807261109415580 rfl
  have hInt4 : (990438774350000000000 : Int) * 1099511627776 ≤ (74870570560 : Int) * 14545086819252662168541 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4147553011991552752960 rfl
  have hBridge5 : (rup q11EdgeS002G032082F00AtanRatio) = N3.frac (74870570560) 1099511627776 := root129_rup_cert (74870570560 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G032082F00AtanUp = N3.frac (1169852665) (17179869184) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (74870570560 : Int) * 17179869184 = (1169852665 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G032082F00AtanRatio) = q11EdgeS002G032082F00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G032082F00AtanH0 : Rat := ((992633865550980553726504614123470147541561750063245813819108129926768076687307850385942659994975380584989382108267538918237 : Rat) / (385 * 2 ^ 400))
def q11EdgeS002G032082F00AtanH1 : Rat := ((820074679228371604623336598615033127495687144374539193927745074389399923613337095470280762771603049 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS002G032082F00AtanH2 : Rat := ((135598250022317901051701947843484470340717720102316463449556772353092829277 : Rat) / (385 * 2 ^ 240))
def q11EdgeS002G032082F00AtanH3 : Rat := ((16018759045675281632070010854903168008782424953095 : Rat) / (77 * 2 ^ 160))
def q11EdgeS002G032082F00AtanH4 : Rat := ((13247733594738449143615607 : Rat) / (99 * 2 ^ 80))
def q11EdgeS002G032082F00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G032082F00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G032082F00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G032082F00AtanP1 : Rat := ((5605602335830197572481 : Rat) / (1 * 2 ^ 80))
def q11EdgeS002G032082F00AtanP2 : Rat := ((31422777547464967127310878695623345248495361 : Rat) / (1 * 2 ^ 160))
def q11EdgeS002G032082F00AtanP3 : Rat := ((176143595218342306700067990351571933976006311762681349419989760641 : Rat) / (1 * 2 ^ 240))
def q11EdgeS002G032082F00AtanP4 : Rat := ((987390948797468454425530933560827531363893964520955384694157630381289533355034438520321 : Rat) / (1 * 2 ^ 320))
def q11EdgeS002G032082F00AtanP5 : Rat := ((5534921008956684178997966961765555436777502452102891321269177574151418715851751257608688212929260331788886401 : Rat) / (1 * 2 ^ 400))
def q11EdgeS002G032082F00AtanP6 : Rat := ((31026566136443222733158488025008943933663915686429507455807582321751862303169110554912763371022610741087326302121368461284472730881 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS002G032082F00AtanH6_exact : hsum (-q11EdgeS002G032082F00AtanDown ^ 2) 6 0 = q11EdgeS002G032082F00AtanH6 := by
  have hBridge1 : q11EdgeS002G032082F00AtanDown = N3.frac (74870570559) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (74870570559 : Int) * (74870570559 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5605602335830197572481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G032082F00AtanDown * q11EdgeS002G032082F00AtanDown) = N3.frac (5605602335830197572481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G032082F00AtanDown ^ 2) = (q11EdgeS002G032082F00AtanDown * q11EdgeS002G032082F00AtanDown) := pow_two q11EdgeS002G032082F00AtanDown
  have hBridge8 : (q11EdgeS002G032082F00AtanDown ^ 2) = N3.frac (5605602335830197572481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G032082F00AtanDown ^ 2)) = N3.frac (-5605602335830197572481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5605602335830197572481) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G032082F00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G032082F00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G032082F00AtanH5_exact : hsum (-q11EdgeS002G032082F00AtanDown ^ 2) 5 1 = q11EdgeS002G032082F00AtanH5 := by
  have hBridge1 : q11EdgeS002G032082F00AtanDown = N3.frac (74870570559) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (74870570559 : Int) * (74870570559 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5605602335830197572481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G032082F00AtanDown * q11EdgeS002G032082F00AtanDown) = N3.frac (5605602335830197572481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G032082F00AtanDown ^ 2) = (q11EdgeS002G032082F00AtanDown * q11EdgeS002G032082F00AtanDown) := pow_two q11EdgeS002G032082F00AtanDown
  have hBridge8 : (q11EdgeS002G032082F00AtanDown ^ 2) = N3.frac (5605602335830197572481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G032082F00AtanDown ^ 2)) = N3.frac (-5605602335830197572481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5605602335830197572481) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G032082F00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G032082F00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-5605602335830197572481 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G032082F00AtanDown ^ 2)) * q11EdgeS002G032082F00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G032082F00AtanDown ^ 2)) * q11EdgeS002G032082F00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G032082F00AtanDown ^ 2)) * q11EdgeS002G032082F00AtanH6)) = q11EdgeS002G032082F00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G032082F00AtanDown ^ 2) 5 0 q11EdgeS002G032082F00AtanH6 q11EdgeS002G032082F00AtanH5 q11EdgeS002G032082F00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_28957e88f2b8554a : q11EdgeS002G032082F00AtanH4 = N3.frac (13247733594738449143615607) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G032082F00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G032082F00AtanH4_exact : hsum (-q11EdgeS002G032082F00AtanDown ^ 2) 4 2 = q11EdgeS002G032082F00AtanH4 := by
  have hBridge1 : q11EdgeS002G032082F00AtanDown = N3.frac (74870570559) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (74870570559 : Int) * (74870570559 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5605602335830197572481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G032082F00AtanDown * q11EdgeS002G032082F00AtanDown) = N3.frac (5605602335830197572481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G032082F00AtanDown ^ 2) = (q11EdgeS002G032082F00AtanDown * q11EdgeS002G032082F00AtanDown) := pow_two q11EdgeS002G032082F00AtanDown
  have hBridge8 : (q11EdgeS002G032082F00AtanDown ^ 2) = N3.frac (5605602335830197572481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G032082F00AtanDown ^ 2)) = N3.frac (-5605602335830197572481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5605602335830197572481) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G032082F00AtanH4 = N3.frac (13247733594738449143615607) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_28957e88f2b8554a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G032082F00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-5605602335830197572481 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-5605602335830197572481 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G032082F00AtanDown ^ 2)) * q11EdgeS002G032082F00AtanH5) = N3.frac (-5605602335830197572481) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-5605602335830197572481 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13247733594738449143615607 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G032082F00AtanDown ^ 2)) * q11EdgeS002G032082F00AtanH5)) = N3.frac (13247733594738449143615607) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13247733594738449143615607 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13247733594738449143615607 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G032082F00AtanDown ^ 2)) * q11EdgeS002G032082F00AtanH5)) = q11EdgeS002G032082F00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G032082F00AtanDown ^ 2) 4 1 q11EdgeS002G032082F00AtanH5 q11EdgeS002G032082F00AtanH4 q11EdgeS002G032082F00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_d22eb826f7a02833 : q11EdgeS002G032082F00AtanH3 = N3.frac (16018759045675281632070010854903168008782424953095) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G032082F00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G032082F00AtanH3_exact : hsum (-q11EdgeS002G032082F00AtanDown ^ 2) 3 3 = q11EdgeS002G032082F00AtanH3 := by
  have hBridge1 : q11EdgeS002G032082F00AtanDown = N3.frac (74870570559) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (74870570559 : Int) * (74870570559 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5605602335830197572481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G032082F00AtanDown * q11EdgeS002G032082F00AtanDown) = N3.frac (5605602335830197572481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G032082F00AtanDown ^ 2) = (q11EdgeS002G032082F00AtanDown * q11EdgeS002G032082F00AtanDown) := pow_two q11EdgeS002G032082F00AtanDown
  have hBridge8 : (q11EdgeS002G032082F00AtanDown ^ 2) = N3.frac (5605602335830197572481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G032082F00AtanDown ^ 2)) = N3.frac (-5605602335830197572481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5605602335830197572481) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G032082F00AtanH3 = N3.frac (16018759045675281632070010854903168008782424953095) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_d22eb826f7a02833
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G032082F00AtanH4 = N3.frac (13247733594738449143615607) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_28957e88f2b8554a
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-5605602335830197572481 : Int) * (13247733594738449143615607 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-8251280709235781167217472139420743918976145663 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G032082F00AtanDown ^ 2)) * q11EdgeS002G032082F00AtanH4) = N3.frac (-8251280709235781167217472139420743918976145663) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-8251280709235781167217472139420743918976145663 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16018759045675281632070010854903168008782424953095 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G032082F00AtanDown ^ 2)) * q11EdgeS002G032082F00AtanH4)) = N3.frac (16018759045675281632070010854903168008782424953095) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16018759045675281632070010854903168008782424953095 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16018759045675281632070010854903168008782424953095 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G032082F00AtanDown ^ 2)) * q11EdgeS002G032082F00AtanH4)) = q11EdgeS002G032082F00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G032082F00AtanDown ^ 2) 3 2 q11EdgeS002G032082F00AtanH4 q11EdgeS002G032082F00AtanH3 q11EdgeS002G032082F00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_4f094ca8501cd0ab : q11EdgeS002G032082F00AtanH2 = N3.frac (135598250022317901051701947843484470340717720102316463449556772353092829277) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G032082F00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G032082F00AtanH2_exact : hsum (-q11EdgeS002G032082F00AtanDown ^ 2) 2 4 = q11EdgeS002G032082F00AtanH2 := by
  have hBridge1 : q11EdgeS002G032082F00AtanDown = N3.frac (74870570559) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (74870570559 : Int) * (74870570559 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5605602335830197572481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G032082F00AtanDown * q11EdgeS002G032082F00AtanDown) = N3.frac (5605602335830197572481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G032082F00AtanDown ^ 2) = (q11EdgeS002G032082F00AtanDown * q11EdgeS002G032082F00AtanDown) := pow_two q11EdgeS002G032082F00AtanDown
  have hBridge8 : (q11EdgeS002G032082F00AtanDown ^ 2) = N3.frac (5605602335830197572481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G032082F00AtanDown ^ 2)) = N3.frac (-5605602335830197572481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5605602335830197572481) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G032082F00AtanH2 = N3.frac (135598250022317901051701947843484470340717720102316463449556772353092829277) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_4f094ca8501cd0ab
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G032082F00AtanH3 = N3.frac (16018759045675281632070010854903168008782424953095) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_d22eb826f7a02833
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-5605602335830197572481 : Int) * (16018759045675281632070010854903168008782424953095 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-89794793123538465242391942744051075599707991421239265161381029287778695 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G032082F00AtanDown ^ 2)) * q11EdgeS002G032082F00AtanH3) = N3.frac (-89794793123538465242391942744051075599707991421239265161381029287778695) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-89794793123538465242391942744051075599707991421239265161381029287778695 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (135598250022317901051701947843484470340717720102316463449556772353092829277 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G032082F00AtanDown ^ 2)) * q11EdgeS002G032082F00AtanH3)) = N3.frac (135598250022317901051701947843484470340717720102316463449556772353092829277) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (135598250022317901051701947843484470340717720102316463449556772353092829277 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (135598250022317901051701947843484470340717720102316463449556772353092829277 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G032082F00AtanDown ^ 2)) * q11EdgeS002G032082F00AtanH3)) = q11EdgeS002G032082F00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G032082F00AtanDown ^ 2) 2 3 q11EdgeS002G032082F00AtanH3 q11EdgeS002G032082F00AtanH2 q11EdgeS002G032082F00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_86a9bbbcb30e9842 : q11EdgeS002G032082F00AtanH1 = N3.frac (820074679228371604623336598615033127495687144374539193927745074389399923613337095470280762771603049) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G032082F00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G032082F00AtanH1_exact : hsum (-q11EdgeS002G032082F00AtanDown ^ 2) 1 5 = q11EdgeS002G032082F00AtanH1 := by
  have hBridge1 : q11EdgeS002G032082F00AtanDown = N3.frac (74870570559) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (74870570559 : Int) * (74870570559 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5605602335830197572481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G032082F00AtanDown * q11EdgeS002G032082F00AtanDown) = N3.frac (5605602335830197572481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G032082F00AtanDown ^ 2) = (q11EdgeS002G032082F00AtanDown * q11EdgeS002G032082F00AtanDown) := pow_two q11EdgeS002G032082F00AtanDown
  have hBridge8 : (q11EdgeS002G032082F00AtanDown ^ 2) = N3.frac (5605602335830197572481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G032082F00AtanDown ^ 2)) = N3.frac (-5605602335830197572481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5605602335830197572481) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G032082F00AtanH1 = N3.frac (820074679228371604623336598615033127495687144374539193927745074389399923613337095470280762771603049) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_86a9bbbcb30e9842
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G032082F00AtanH2 = N3.frac (135598250022317901051701947843484470340717720102316463449556772353092829277) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_4f094ca8501cd0ab
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-5605602335830197572481 : Int) * (135598250022317901051701947843484470340717720102316463449556772353092829277 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-760109867059592366248919420081478875451365577590707500621981540718223604069838762853213566326237 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G032082F00AtanDown ^ 2)) * q11EdgeS002G032082F00AtanH2) = N3.frac (-760109867059592366248919420081478875451365577590707500621981540718223604069838762853213566326237) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-760109867059592366248919420081478875451365577590707500621981540718223604069838762853213566326237 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (820074679228371604623336598615033127495687144374539193927745074389399923613337095470280762771603049 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G032082F00AtanDown ^ 2)) * q11EdgeS002G032082F00AtanH2)) = N3.frac (820074679228371604623336598615033127495687144374539193927745074389399923613337095470280762771603049) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (820074679228371604623336598615033127495687144374539193927745074389399923613337095470280762771603049 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (820074679228371604623336598615033127495687144374539193927745074389399923613337095470280762771603049 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G032082F00AtanDown ^ 2)) * q11EdgeS002G032082F00AtanH2)) = q11EdgeS002G032082F00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G032082F00AtanDown ^ 2) 1 4 q11EdgeS002G032082F00AtanH2 q11EdgeS002G032082F00AtanH1 q11EdgeS002G032082F00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_f59995c246bdbd58 : q11EdgeS002G032082F00AtanH0 = N3.frac (992633865550980553726504614123470147541561750063245813819108129926768076687307850385942659994975380584989382108267538918237) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G032082F00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G032082F00AtanH0_exact : hsum (-q11EdgeS002G032082F00AtanDown ^ 2) 0 6 = q11EdgeS002G032082F00AtanH0 := by
  have hBridge1 : q11EdgeS002G032082F00AtanDown = N3.frac (74870570559) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (74870570559 : Int) * (74870570559 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5605602335830197572481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G032082F00AtanDown * q11EdgeS002G032082F00AtanDown) = N3.frac (5605602335830197572481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G032082F00AtanDown ^ 2) = (q11EdgeS002G032082F00AtanDown * q11EdgeS002G032082F00AtanDown) := pow_two q11EdgeS002G032082F00AtanDown
  have hBridge8 : (q11EdgeS002G032082F00AtanDown ^ 2) = N3.frac (5605602335830197572481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G032082F00AtanDown ^ 2)) = N3.frac (-5605602335830197572481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5605602335830197572481) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G032082F00AtanH0 = N3.frac (992633865550980553726504614123470147541561750063245813819108129926768076687307850385942659994975380584989382108267538918237) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_f59995c246bdbd58
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G032082F00AtanH1 = N3.frac (820074679228371604623336598615033127495687144374539193927745074389399923613337095470280762771603049) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_86a9bbbcb30e9842
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-5605602335830197572481 : Int) * (820074679228371604623336598615033127495687144374539193927745074389399923613337095470280762771603049 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-1532337512479253291024267097689424075374980176005238620695722341381257789176009546470801017877684517833339101240246031523 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G032082F00AtanDown ^ 2)) * q11EdgeS002G032082F00AtanH1) = N3.frac (-1532337512479253291024267097689424075374980176005238620695722341381257789176009546470801017877684517833339101240246031523) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-1532337512479253291024267097689424075374980176005238620695722341381257789176009546470801017877684517833339101240246031523 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (992633865550980553726504614123470147541561750063245813819108129926768076687307850385942659994975380584989382108267538918237 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G032082F00AtanDown ^ 2)) * q11EdgeS002G032082F00AtanH1)) = N3.frac (992633865550980553726504614123470147541561750063245813819108129926768076687307850385942659994975380584989382108267538918237) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (992633865550980553726504614123470147541561750063245813819108129926768076687307850385942659994975380584989382108267538918237 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (992633865550980553726504614123470147541561750063245813819108129926768076687307850385942659994975380584989382108267538918237 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G032082F00AtanDown ^ 2)) * q11EdgeS002G032082F00AtanH1)) = q11EdgeS002G032082F00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G032082F00AtanDown ^ 2) 0 5 q11EdgeS002G032082F00AtanH1 q11EdgeS002G032082F00AtanH0 q11EdgeS002G032082F00AtanH1_exact hBridge33
theorem q11EdgeS002G032082F00AtanP0_exact : (q11EdgeS002G032082F00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G032082F00AtanP0 := by
  have hBridge1 : q11EdgeS002G032082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G032082F00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_506a55c4d48d21ad : q11EdgeS002G032082F00AtanP1 = N3.frac (5605602335830197572481) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G032082F00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G032082F00AtanP1_exact : (q11EdgeS002G032082F00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G032082F00AtanP1 := by
  have hBridge1 : q11EdgeS002G032082F00AtanP1 = N3.frac (5605602335830197572481) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_506a55c4d48d21ad
  have hBridge2 : q11EdgeS002G032082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G032082F00AtanDown = N3.frac (74870570559) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (74870570559 : Int) * (74870570559 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5605602335830197572481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G032082F00AtanDown * q11EdgeS002G032082F00AtanDown) = N3.frac (5605602335830197572481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G032082F00AtanDown ^ 2) = (q11EdgeS002G032082F00AtanDown * q11EdgeS002G032082F00AtanDown) := pow_two q11EdgeS002G032082F00AtanDown
  have hBridge10 : (q11EdgeS002G032082F00AtanDown ^ 2) = N3.frac (5605602335830197572481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (5605602335830197572481 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5605602335830197572481 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G032082F00AtanP0 * (q11EdgeS002G032082F00AtanDown ^ 2)) = N3.frac (5605602335830197572481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5605602335830197572481 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (5605602335830197572481 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G032082F00AtanP0 * (q11EdgeS002G032082F00AtanDown ^ 2)) = q11EdgeS002G032082F00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G032082F00AtanDown ^ 2) 0 q11EdgeS002G032082F00AtanP0 q11EdgeS002G032082F00AtanP1 q11EdgeS002G032082F00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_c43f66698f17b9f4 : q11EdgeS002G032082F00AtanP2 = N3.frac (31422777547464967127310878695623345248495361) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G032082F00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G032082F00AtanP2_exact : (q11EdgeS002G032082F00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G032082F00AtanP2 := by
  have hBridge1 : q11EdgeS002G032082F00AtanP2 = N3.frac (31422777547464967127310878695623345248495361) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_c43f66698f17b9f4
  have hBridge2 : q11EdgeS002G032082F00AtanP1 = N3.frac (5605602335830197572481) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_506a55c4d48d21ad
  have hBridge3 : q11EdgeS002G032082F00AtanDown = N3.frac (74870570559) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (74870570559 : Int) * (74870570559 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5605602335830197572481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G032082F00AtanDown * q11EdgeS002G032082F00AtanDown) = N3.frac (5605602335830197572481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G032082F00AtanDown ^ 2) = (q11EdgeS002G032082F00AtanDown * q11EdgeS002G032082F00AtanDown) := pow_two q11EdgeS002G032082F00AtanDown
  have hBridge10 : (q11EdgeS002G032082F00AtanDown ^ 2) = N3.frac (5605602335830197572481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5605602335830197572481 : Int) * (5605602335830197572481 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (31422777547464967127310878695623345248495361 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G032082F00AtanP1 * (q11EdgeS002G032082F00AtanDown ^ 2)) = N3.frac (31422777547464967127310878695623345248495361) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (31422777547464967127310878695623345248495361 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (31422777547464967127310878695623345248495361 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G032082F00AtanP1 * (q11EdgeS002G032082F00AtanDown ^ 2)) = q11EdgeS002G032082F00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G032082F00AtanDown ^ 2) 1 q11EdgeS002G032082F00AtanP1 q11EdgeS002G032082F00AtanP2 q11EdgeS002G032082F00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_665aec862c4d1656 : q11EdgeS002G032082F00AtanP3 = N3.frac (176143595218342306700067990351571933976006311762681349419989760641) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G032082F00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G032082F00AtanP3_exact : (q11EdgeS002G032082F00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G032082F00AtanP3 := by
  have hBridge1 : q11EdgeS002G032082F00AtanP3 = N3.frac (176143595218342306700067990351571933976006311762681349419989760641) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_665aec862c4d1656
  have hBridge2 : q11EdgeS002G032082F00AtanP2 = N3.frac (31422777547464967127310878695623345248495361) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_c43f66698f17b9f4
  have hBridge3 : q11EdgeS002G032082F00AtanDown = N3.frac (74870570559) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (74870570559 : Int) * (74870570559 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5605602335830197572481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G032082F00AtanDown * q11EdgeS002G032082F00AtanDown) = N3.frac (5605602335830197572481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G032082F00AtanDown ^ 2) = (q11EdgeS002G032082F00AtanDown * q11EdgeS002G032082F00AtanDown) := pow_two q11EdgeS002G032082F00AtanDown
  have hBridge10 : (q11EdgeS002G032082F00AtanDown ^ 2) = N3.frac (5605602335830197572481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (31422777547464967127310878695623345248495361 : Int) * (5605602335830197572481 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (176143595218342306700067990351571933976006311762681349419989760641 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G032082F00AtanP2 * (q11EdgeS002G032082F00AtanDown ^ 2)) = N3.frac (176143595218342306700067990351571933976006311762681349419989760641) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (176143595218342306700067990351571933976006311762681349419989760641 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (176143595218342306700067990351571933976006311762681349419989760641 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G032082F00AtanP2 * (q11EdgeS002G032082F00AtanDown ^ 2)) = q11EdgeS002G032082F00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G032082F00AtanDown ^ 2) 2 q11EdgeS002G032082F00AtanP2 q11EdgeS002G032082F00AtanP3 q11EdgeS002G032082F00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_ef0cacc5c2b8bfe4 : q11EdgeS002G032082F00AtanP4 = N3.frac (987390948797468454425530933560827531363893964520955384694157630381289533355034438520321) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G032082F00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G032082F00AtanP4_exact : (q11EdgeS002G032082F00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G032082F00AtanP4 := by
  have hBridge1 : q11EdgeS002G032082F00AtanP4 = N3.frac (987390948797468454425530933560827531363893964520955384694157630381289533355034438520321) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_ef0cacc5c2b8bfe4
  have hBridge2 : q11EdgeS002G032082F00AtanP3 = N3.frac (176143595218342306700067990351571933976006311762681349419989760641) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_665aec862c4d1656
  have hBridge3 : q11EdgeS002G032082F00AtanDown = N3.frac (74870570559) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (74870570559 : Int) * (74870570559 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5605602335830197572481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G032082F00AtanDown * q11EdgeS002G032082F00AtanDown) = N3.frac (5605602335830197572481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G032082F00AtanDown ^ 2) = (q11EdgeS002G032082F00AtanDown * q11EdgeS002G032082F00AtanDown) := pow_two q11EdgeS002G032082F00AtanDown
  have hBridge10 : (q11EdgeS002G032082F00AtanDown ^ 2) = N3.frac (5605602335830197572481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (176143595218342306700067990351571933976006311762681349419989760641 : Int) * (5605602335830197572481 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (987390948797468454425530933560827531363893964520955384694157630381289533355034438520321 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G032082F00AtanP3 * (q11EdgeS002G032082F00AtanDown ^ 2)) = N3.frac (987390948797468454425530933560827531363893964520955384694157630381289533355034438520321) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (987390948797468454425530933560827531363893964520955384694157630381289533355034438520321 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (987390948797468454425530933560827531363893964520955384694157630381289533355034438520321 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G032082F00AtanP3 * (q11EdgeS002G032082F00AtanDown ^ 2)) = q11EdgeS002G032082F00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G032082F00AtanDown ^ 2) 3 q11EdgeS002G032082F00AtanP3 q11EdgeS002G032082F00AtanP4 q11EdgeS002G032082F00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_5dc98954b3895635 : q11EdgeS002G032082F00AtanP5 = N3.frac (5534921008956684178997966961765555436777502452102891321269177574151418715851751257608688212929260331788886401) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G032082F00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G032082F00AtanP5_exact : (q11EdgeS002G032082F00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G032082F00AtanP5 := by
  have hBridge1 : q11EdgeS002G032082F00AtanP5 = N3.frac (5534921008956684178997966961765555436777502452102891321269177574151418715851751257608688212929260331788886401) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_5dc98954b3895635
  have hBridge2 : q11EdgeS002G032082F00AtanP4 = N3.frac (987390948797468454425530933560827531363893964520955384694157630381289533355034438520321) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_ef0cacc5c2b8bfe4
  have hBridge3 : q11EdgeS002G032082F00AtanDown = N3.frac (74870570559) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (74870570559 : Int) * (74870570559 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5605602335830197572481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G032082F00AtanDown * q11EdgeS002G032082F00AtanDown) = N3.frac (5605602335830197572481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G032082F00AtanDown ^ 2) = (q11EdgeS002G032082F00AtanDown * q11EdgeS002G032082F00AtanDown) := pow_two q11EdgeS002G032082F00AtanDown
  have hBridge10 : (q11EdgeS002G032082F00AtanDown ^ 2) = N3.frac (5605602335830197572481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (987390948797468454425530933560827531363893964520955384694157630381289533355034438520321 : Int) * (5605602335830197572481 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (5534921008956684178997966961765555436777502452102891321269177574151418715851751257608688212929260331788886401 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G032082F00AtanP4 * (q11EdgeS002G032082F00AtanDown ^ 2)) = N3.frac (5534921008956684178997966961765555436777502452102891321269177574151418715851751257608688212929260331788886401) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5534921008956684178997966961765555436777502452102891321269177574151418715851751257608688212929260331788886401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (5534921008956684178997966961765555436777502452102891321269177574151418715851751257608688212929260331788886401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G032082F00AtanP4 * (q11EdgeS002G032082F00AtanDown ^ 2)) = q11EdgeS002G032082F00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G032082F00AtanDown ^ 2) 4 q11EdgeS002G032082F00AtanP4 q11EdgeS002G032082F00AtanP5 q11EdgeS002G032082F00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_e03782f05e89046e : q11EdgeS002G032082F00AtanP6 = N3.frac (31026566136443222733158488025008943933663915686429507455807582321751862303169110554912763371022610741087326302121368461284472730881) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS002G032082F00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G032082F00AtanP6_exact : (q11EdgeS002G032082F00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G032082F00AtanP6 := by
  have hBridge1 : q11EdgeS002G032082F00AtanP6 = N3.frac (31026566136443222733158488025008943933663915686429507455807582321751862303169110554912763371022610741087326302121368461284472730881) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_e03782f05e89046e
  have hBridge2 : q11EdgeS002G032082F00AtanP5 = N3.frac (5534921008956684178997966961765555436777502452102891321269177574151418715851751257608688212929260331788886401) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_5dc98954b3895635
  have hBridge3 : q11EdgeS002G032082F00AtanDown = N3.frac (74870570559) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (74870570559 : Int) * (74870570559 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5605602335830197572481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G032082F00AtanDown * q11EdgeS002G032082F00AtanDown) = N3.frac (5605602335830197572481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G032082F00AtanDown ^ 2) = (q11EdgeS002G032082F00AtanDown * q11EdgeS002G032082F00AtanDown) := pow_two q11EdgeS002G032082F00AtanDown
  have hBridge10 : (q11EdgeS002G032082F00AtanDown ^ 2) = N3.frac (5605602335830197572481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5534921008956684178997966961765555436777502452102891321269177574151418715851751257608688212929260331788886401 : Int) * (5605602335830197572481 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (31026566136443222733158488025008943933663915686429507455807582321751862303169110554912763371022610741087326302121368461284472730881 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G032082F00AtanP5 * (q11EdgeS002G032082F00AtanDown ^ 2)) = N3.frac (31026566136443222733158488025008943933663915686429507455807582321751862303169110554912763371022610741087326302121368461284472730881) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (31026566136443222733158488025008943933663915686429507455807582321751862303169110554912763371022610741087326302121368461284472730881 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (31026566136443222733158488025008943933663915686429507455807582321751862303169110554912763371022610741087326302121368461284472730881 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G032082F00AtanP5 * (q11EdgeS002G032082F00AtanDown ^ 2)) = q11EdgeS002G032082F00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G032082F00AtanDown ^ 2) 5 q11EdgeS002G032082F00AtanP5 q11EdgeS002G032082F00AtanP6 q11EdgeS002G032082F00AtanP5_exact hBridge19
def q11EdgeS002G032082F00AtanSeries : QI := ⟨((1168001057626216785095962425712803775194563064595514844579422694343595124744630533164522245178176784987502868539600305345780395704270943592648306597899568666689 : Rat) / (5005 * 2 ^ 520)), ((1168001057641842925282359990811161953357140948721080489707056265600109902564343760618677407594737572401460071915941814862900134250403607632932178239600675006399 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS002G032082F00AtanShifted : QI := ⟨((1168001057626216785095962425712803775194563064595514844579422694343595124744630533164522245178176784987502868539600305345780395704270943592648306597899568666689 : Rat) / (5005 * 2 ^ 520)), ((1168001057641842925282359990811161953357140948721080489707056265600109902564343760618677407594737572401460071915941814862900134250403607632932178239600675006399 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS002G032082F00AtanPositive : QI := ⟨((492419325094954922911097453651482100896873687923272691973101056457794344006823822350584918623608340460696317350031051062429012489415079642485730582144155209105592159547906173 : Rat) / (95462799072265625 * 2 ^ 520)), ((492419325095252967883942404247733444284883501572909372151909600243834800526041531920272080479283541090238491324642675963938739178609159390190682069047299298716928534383732611 : Rat) / (95462799072265625 * 2 ^ 520))⟩
def q11EdgeS002G032082F00AtanValue : QI := ⟨((103272103489 : Rat) / 68719476736), ((826176827913 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_fdda3aa57ea606b8 : q11EdgeS002G032082F00AtanSeries.lo = N3.frac (1168001057626216785095962425712803775194563064595514844579422694343595124744630533164522245178176784987502868539600305345780395704270943592648306597899568666689) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G032082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d3e57ff7823a2b17 : q11EdgeS002G032082F00AtanSeries.hi = N3.frac (1168001057641842925282359990811161953357140948721080489707056265600109902564343760618677407594737572401460071915941814862900134250403607632932178239600675006399) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G032082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G032082F00AtanSeries_exact : atser q11EdgeS002G032082F00AtanRatio = q11EdgeS002G032082F00AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G032082F00AtanRatio q11EdgeS002G032082F00AtanDown q11EdgeS002G032082F00AtanUp q11EdgeS002G032082F00AtanH0 q11EdgeS002G032082F00AtanP6 q11EdgeS002G032082F00AtanSeries
    q11EdgeS002G032082F00AtanDown_exact q11EdgeS002G032082F00AtanUp_exact q11EdgeS002G032082F00AtanH0_exact q11EdgeS002G032082F00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G032082F00AtanDown = N3.frac (74870570559) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G032082F00AtanUp = N3.frac (1169852665) (17179869184) := rfl
  have hBridge6 : q11EdgeS002G032082F00AtanH0 = N3.frac (992633865550980553726504614123470147541561750063245813819108129926768076687307850385942659994975380584989382108267538918237) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_f59995c246bdbd58
  have hBridge7 : q11EdgeS002G032082F00AtanP6 = N3.frac (31026566136443222733158488025008943933663915686429507455807582321751862303169110554912763371022610741087326302121368461284472730881) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_e03782f05e89046e
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (74870570559 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 74870570559 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G032082F00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (74870570559 : Int) * (992633865550980553726504614123470147541561750063245813819108129926768076687307850385942659994975380584989382108267538918237 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (74319063869987608959417154100170339619440639393165768416104912504132628788445805392075335306881950817556326229402856949827141840384483 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G032082F00AtanDown * q11EdgeS002G032082F00AtanH0) = N3.frac (74319063869987608959417154100170339619440639393165768416104912504132628788445805392075335306881950817556326229402856949827141840384483) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (74870570559 : Int) * (31026566136443222733158488025008943933663915686429507455807582321751862303169110554912763371022610741087326302121368461284472730881 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (2322976709122052328940295406606188693391459214793047356749658166547923847059075141110867694059819073474969944283634468762236375368537328732479 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G032082F00AtanDown * q11EdgeS002G032082F00AtanP6) = N3.frac (2322976709122052328940295406606188693391459214793047356749658166547923847059075141110867694059819073474969944283634468762236375368537328732479) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (2322976709122052328940295406606188693391459214793047356749658166547923847059075141110867694059819073474969944283634468762236375368537328732479 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (2322976709122052328940295406606188693391459214793047356749658166547923847059075141110867694059819073474969944283634468762236375368537328732479 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G032082F00AtanDown * q11EdgeS002G032082F00AtanP6) / (13 : Rat)) = N3.frac (2322976709122052328940295406606188693391459214793047356749658166547923847059075141110867694059819073474969944283634468762236375368537328732479) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((74319063869987608959417154100170339619440639393165768416104912504132628788445805392075335306881950817556326229402856949827141840384483 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (2322976709122052328940295406606188693391459214793047356749658166547923847059075141110867694059819073474969944283634468762236375368537328732479 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1168001057626216785095962425712803775194563064595514844579422694343595124744630533164522245178176784987502868539600305345780395704270943592648306597899568666689 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G032082F00AtanDown * q11EdgeS002G032082F00AtanH0) - ((q11EdgeS002G032082F00AtanDown * q11EdgeS002G032082F00AtanP6) / (13 : Rat))) = N3.frac (1168001057626216785095962425712803775194563064595514844579422694343595124744630533164522245178176784987502868539600305345780395704270943592648306597899568666689) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((74319063869987608959417154100170339619440639393165768416104912504132628788445805392075335306881950817556326229402856949827141840384483 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (2322976709122052328940295406606188693391459214793047356749658166547923847059075141110867694059819073474969944283634468762236375368537328732479 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1168001057626218573788028449693097059222026151360808756003018084990059821981418775065884480666035440355627294600286881072637494102811890514657340371642692675519 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G032082F00AtanDown * q11EdgeS002G032082F00AtanH0) + ((q11EdgeS002G032082F00AtanDown * q11EdgeS002G032082F00AtanP6) / (13 : Rat))) = N3.frac (1168001057626218573788028449693097059222026151360808756003018084990059821981418775065884480666035440355627294600286881072637494102811890514657340371642692675519) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1169852665 : Int) * 1099511627776 - (74870570559 : Int) * 17179869184) * (1099511627776 : Int) = (1 : Int) * 17179869184 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS002G032082F00AtanUp - q11EdgeS002G032082F00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((1168001057626218573788028449693097059222026151360808756003018084990059821981418775065884480666035440355627294600286881072637494102811890514657340371642692675519 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1168001057641842925282359990811161953357140948721080489707056265600109902564343760618677407594737572401460071915941814862900134250403607632932178239600675006399 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G032082F00AtanDown * q11EdgeS002G032082F00AtanH0) + ((q11EdgeS002G032082F00AtanDown * q11EdgeS002G032082F00AtanP6) / (13 : Rat))) + (q11EdgeS002G032082F00AtanUp - q11EdgeS002G032082F00AtanDown)) = N3.frac (1168001057641842925282359990811161953357140948721080489707056265600109902564343760618677407594737572401460071915941814862900134250403607632932178239600675006399) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G032082F00AtanSeries.lo = N3.frac (1168001057626216785095962425712803775194563064595514844579422694343595124744630533164522245178176784987502868539600305345780395704270943592648306597899568666689) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fdda3aa57ea606b8
  have hBridge52 : q11EdgeS002G032082F00AtanSeries.hi = N3.frac (1168001057641842925282359990811161953357140948721080489707056265600109902564343760618677407594737572401460071915941814862900134250403607632932178239600675006399) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d3e57ff7823a2b17
  have hInt53 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (1168001057626216785095962425712803775194563064595514844579422694343595124744630533164522245178176784987502868539600305345780395704270943592648306597899568666689 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1168001057626216785095962425712803775194563064595514844579422694343595124744630533164522245178176784987502868539600305345780395704270943592648306597899568666689 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G032082F00AtanDown * q11EdgeS002G032082F00AtanH0) - ((q11EdgeS002G032082F00AtanDown * q11EdgeS002G032082F00AtanP6) / (13 : Rat))) = q11EdgeS002G032082F00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (1168001057641842925282359990811161953357140948721080489707056265600109902564343760618677407594737572401460071915941814862900134250403607632932178239600675006399 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1168001057641842925282359990811161953357140948721080489707056265600109902564343760618677407594737572401460071915941814862900134250403607632932178239600675006399 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G032082F00AtanDown * q11EdgeS002G032082F00AtanH0) + ((q11EdgeS002G032082F00AtanDown * q11EdgeS002G032082F00AtanP6) / (13 : Rat))) + (q11EdgeS002G032082F00AtanUp - q11EdgeS002G032082F00AtanDown)) = q11EdgeS002G032082F00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_65fed227e4af5af4 : q11EdgeS002G032082F00AtanShifted.lo = N3.frac (1168001057626216785095962425712803775194563064595514844579422694343595124744630533164522245178176784987502868539600305345780395704270943592648306597899568666689) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G032082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_cdffa8aac0643cf3 : q11EdgeS002G032082F00AtanShifted.hi = N3.frac (1168001057641842925282359990811161953357140948721080489707056265600109902564343760618677407594737572401460071915941814862900134250403607632932178239600675006399) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G032082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G032082F00AtanShifted_exact : atanS q11EdgeS002G032082F00AtanReduced = q11EdgeS002G032082F00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G032082F00AtanReduced q11EdgeS002G032082F00AtanRatio q11EdgeS002G032082F00AtanIndex q11EdgeS002G032082F00AtanSeries q11EdgeS002G032082F00AtanShifted
    q11EdgeS002G032082F00AtanIndex_exact q11EdgeS002G032082F00AtanRatio_exact q11EdgeS002G032082F00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G032082F00AtanSeries.lo = N3.frac (1168001057626216785095962425712803775194563064595514844579422694343595124744630533164522245178176784987502868539600305345780395704270943592648306597899568666689) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fdda3aa57ea606b8
  have hBridge5 : q11EdgeS002G032082F00AtanSeries.hi = N3.frac (1168001057641842925282359990811161953357140948721080489707056265600109902564343760618677407594737572401460071915941814862900134250403607632932178239600675006399) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d3e57ff7823a2b17
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (1168001057626216785095962425712803775194563064595514844579422694343595124744630533164522245178176784987502868539600305345780395704270943592648306597899568666689 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1168001057626216785095962425712803775194563064595514844579422694343595124744630533164522245178176784987502868539600305345780395704270943592648306597899568666689 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G032082F00AtanSeries.lo) = N3.frac (1168001057626216785095962425712803775194563064595514844579422694343595124744630533164522245178176784987502868539600305345780395704270943592648306597899568666689) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (1168001057641842925282359990811161953357140948721080489707056265600109902564343760618677407594737572401460071915941814862900134250403607632932178239600675006399 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1168001057641842925282359990811161953357140948721080489707056265600109902564343760618677407594737572401460071915941814862900134250403607632932178239600675006399 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G032082F00AtanSeries.hi) = N3.frac (1168001057641842925282359990811161953357140948721080489707056265600109902564343760618677407594737572401460071915941814862900134250403607632932178239600675006399) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G032082F00AtanShifted.lo = N3.frac (1168001057626216785095962425712803775194563064595514844579422694343595124744630533164522245178176784987502868539600305345780395704270943592648306597899568666689) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_65fed227e4af5af4
  have hBridge17 : q11EdgeS002G032082F00AtanShifted.hi = N3.frac (1168001057641842925282359990811161953357140948721080489707056265600109902564343760618677407594737572401460071915941814862900134250403607632932178239600675006399) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cdffa8aac0643cf3
  have hInt18 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (1168001057626216785095962425712803775194563064595514844579422694343595124744630533164522245178176784987502868539600305345780395704270943592648306597899568666689 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1168001057626216785095962425712803775194563064595514844579422694343595124744630533164522245178176784987502868539600305345780395704270943592648306597899568666689 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G032082F00AtanSeries.lo) = q11EdgeS002G032082F00AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (1168001057641842925282359990811161953357140948721080489707056265600109902564343760618677407594737572401460071915941814862900134250403607632932178239600675006399 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1168001057641842925282359990811161953357140948721080489707056265600109902564343760618677407594737572401460071915941814862900134250403607632932178239600675006399 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G032082F00AtanSeries.hi) = q11EdgeS002G032082F00AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G032082F00AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_24aac2d9dcb8156b : q11EdgeS002G032082F00AtanPositive.lo = N3.frac (492419325094954922911097453651482100896873687923272691973101056457794344006823822350584918623608340460696317350031051062429012489415079642485730582144155209105592159547906173) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G032082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_94fc0039539bae74 : q11EdgeS002G032082F00AtanPositive.hi = N3.frac (492419325095252967883942404247733444284883501572909372151909600243834800526041531920272080479283541090238491324642675963938739178609159390190682069047299298716928534383732611) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G032082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G032082F00AtanPositive_exact : atanP q11EdgeS002G032082F00AtanMagnitude = q11EdgeS002G032082F00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G032082F00AtanMagnitude q11EdgeS002G032082F00AtanReduced q11EdgeS002G032082F00AtanShifted q11EdgeS002G032082F00AtanPositive
    q11EdgeS002G032082F00AtanReduced_exact q11EdgeS002G032082F00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G032082F00AtanMagnitude = N3.frac (14545086819252662168541) (990438774350000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (990438774350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 990438774349999999999 rfl
  have hInt7 : (1 : Int) * 990438774350000000000 < (14545086819252662168541 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13554648044902662168540 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G032082F00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G032082F00AtanShifted.lo = N3.frac (1168001057626216785095962425712803775194563064595514844579422694343595124744630533164522245178176784987502868539600305345780395704270943592648306597899568666689) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_65fed227e4af5af4
  have hBridge24 : q11EdgeS002G032082F00AtanShifted.hi = N3.frac (1168001057641842925282359990811161953357140948721080489707056265600109902564343760618677407594737572401460071915941814862900134250403607632932178239600675006399) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cdffa8aac0643cf3
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (1168001057641842925282359990811161953357140948721080489707056265600109902564343760618677407594737572401460071915941814862900134250403607632932178239600675006399 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (492419325094954922911097453651482100896873687923272691973101056457794344006823822350584918623608340460696317350031051062429012489415079642485730582144155209105592159547906173 : Int) * 100000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G032082F00AtanShifted.hi) = N3.frac (492419325094954922911097453651482100896873687923272691973101056457794344006823822350584918623608340460696317350031051062429012489415079642485730582144155209105592159547906173) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (1168001057626216785095962425712803775194563064595514844579422694343595124744630533164522245178176784987502868539600305345780395704270943592648306597899568666689 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (492419325095252967883942404247733444284883501572909372151909600243834800526041531920272080479283541090238491324642675963938739178609159390190682069047299298716928534383732611 : Int) * 200000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G032082F00AtanShifted.lo) = N3.frac (492419325095252967883942404247733444284883501572909372151909600243834800526041531920272080479283541090238491324642675963938739178609159390190682069047299298716928534383732611) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G032082F00AtanPositive.lo = N3.frac (492419325094954922911097453651482100896873687923272691973101056457794344006823822350584918623608340460696317350031051062429012489415079642485730582144155209105592159547906173) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_24aac2d9dcb8156b
  have hBridge46 : q11EdgeS002G032082F00AtanPositive.hi = N3.frac (492419325095252967883942404247733444284883501572909372151909600243834800526041531920272080479283541090238491324642675963938739178609159390190682069047299298716928534383732611) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_94fc0039539bae74
  have hInt47 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (492419325094954922911097453651482100896873687923272691973101056457794344006823822350584918623608340460696317350031051062429012489415079642485730582144155209105592159547906173 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (492419325094954922911097453651482100896873687923272691973101056457794344006823822350584918623608340460696317350031051062429012489415079642485730582144155209105592159547906173 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G032082F00AtanShifted.hi) = q11EdgeS002G032082F00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (492419325095252967883942404247733444284883501572909372151909600243834800526041531920272080479283541090238491324642675963938739178609159390190682069047299298716928534383732611 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (492419325095252967883942404247733444284883501572909372151909600243834800526041531920272080479283541090238491324642675963938739178609159390190682069047299298716928534383732611 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G032082F00AtanShifted.lo) = q11EdgeS002G032082F00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G032082F00AtanValue_exact : atanI q11EdgeS002G032082F00AtanArgument = q11EdgeS002G032082F00AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G032082F00AtanArgument q11EdgeS002G032082F00AtanMagnitude q11EdgeS002G032082F00AtanPositive q11EdgeS002G032082F00AtanValue
    q11EdgeS002G032082F00AtanMagnitude_exact q11EdgeS002G032082F00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G032082F00AtanArgument = N3.frac (14545086819252662168541) (990438774350000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (990438774350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 990438774349999999999 rfl
  have hInt7 : (0 : Int) * 990438774350000000000 ≤ (14545086819252662168541 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14545086819252662168541 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G032082F00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G032082F00AtanPositive.lo = N3.frac (492419325094954922911097453651482100896873687923272691973101056457794344006823822350584918623608340460696317350031051062429012489415079642485730582144155209105592159547906173) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_24aac2d9dcb8156b
  have hBridge10 : q11EdgeS002G032082F00AtanPositive.hi = N3.frac (492419325095252967883942404247733444284883501572909372151909600243834800526041531920272080479283541090238491324642675963938739178609159390190682069047299298716928534383732611) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_94fc0039539bae74
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1652353655824 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) ≤ (492419325094954922911097453651482100896873687923272691973101056457794344006823822350584918623608340460696317350031051062429012489415079642485730582144155209105592159547906173 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 9925459178253354215202962026103160933601776248647044668037188921609745105315431626058776047056487357678489542055696153439663789650267188854576005204310008901416527748661248 rfl
  have hInt13 : (492419325094954922911097453651482100896873687923272691973101056457794344006823822350584918623608340460696317350031051062429012489415079642485730582144155209105592159547906173 : Int) * 1099511627776 < ((1652353655824 : Int)+1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 317740940672150446973117326626339514203284092560263740759240277024813247914792491317756560194766518773125267539113066954582983590592860655783609606492227591098583472251338751 rfl
  have hBridge14 : (rdn q11EdgeS002G032082F00AtanPositive.lo) = N3.frac (1652353655824) 1099511627776 := root129_rdn_cert (1652353655824 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1652353655826 : Int)-1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) < (492419325095252967883942404247733444284883501572909372151909600243834800526041531920272080479283541090238491324642675963938739178609159390190682069047299298716928534383732611 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 9962972571054900773499005551065452771165481838232977686271936210401627178351347705260067548529141693886125332182204978070869390833748884203893614341841087319828135344603135 rfl
  have hInt17 : (492419325095252967883942404247733444284883501572909372151909600243834800526041531920272080479283541090238491324642675963938739178609159390190682069047299298716928534383732611 : Int) * 1099511627776 ≤ (1652353655826 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 317703427279348900414821283101377222365720386970677807741005529736021365841756575238555268693293864436917631748986558129951777989409378960434291997354696512680171864655396864 rfl
  have hBridge18 : (rup q11EdgeS002G032082F00AtanPositive.hi) = N3.frac (1652353655826) 1099511627776 := root129_rup_cert (1652353655826 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G032082F00AtanValue.lo = N3.frac (103272103489) (68719476736) := rfl
  have hBridge20 : q11EdgeS002G032082F00AtanValue.hi = N3.frac (826176827913) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1652353655824 : Int) * 68719476736 = (103272103489 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G032082F00AtanPositive.lo) = q11EdgeS002G032082F00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1652353655826 : Int) * 549755813888 = (826176827913 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G032082F00AtanPositive.hi) = q11EdgeS002G032082F00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G032082F00 : EV := ⟨⟨((523853394909 : Rat) / 1099511627776), ((261926697457 : Rat) / 549755813888)⟩, ⟨((1168422209939 : Rat) / 1099511627776), ((292105552485 : Rat) / 274877906944)⟩, ⟨((103272103489 : Rat) / 68719476736), ((826176827913 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS002G032082F00AtU_exact : edge q11EdgeS002G032082F00U q11EdgeS002G032082Y = q11EdgeS002G032082F00 := by
  refine q11Edge082_exact q11EdgeS002G032082F00U q11EdgeS002G032082Y q11EdgeS002G032082F00LogArgument q11EdgeS002G032082F00AtanArgument q11EdgeS002G032082F00LogValue q11EdgeS002G032082F00AtanValue q11EdgeS002G032082F00
    q11EdgeS002G032082F00LogArgument_exact q11EdgeS002G032082F00AtanArgument_exact q11EdgeS002G032082F00LogValue_exact q11EdgeS002G032082F00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G032082F00U = N3.frac (14545086819252662168541) (5037412290602236045000) := rfl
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
  have hInt18 : (0 : Int) * 5037412290602236045000 ≤ (14545086819252662168541 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14545086819252662168541 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G032082F00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1007482458120447209 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1007482458120447208 rfl
  have hInt22 : (0 : Int) * 1007482458120447209 ≤ (198087754870000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 198087754870000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G032082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G032082F00LogValue.lo = N3.frac (1168422209939) (549755813888) := rfl
  have hBridge25 : q11EdgeS002G032082F00LogValue.hi = N3.frac (292105552485) (137438953472) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1168422209939 : Int) * (1099511627776 : Int) = (1168422209939 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G032082F00LogValue.lo) = N3.frac (1168422209939) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (292105552485 : Int) * (274877906944 : Int) = (292105552485 : Int) * 2 * 137438953472 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G032082F00LogValue.hi) = N3.frac (292105552485) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G032082F00AtanValue.lo = N3.frac (103272103489) (68719476736) := rfl
  have hBridge37 : q11EdgeS002G032082F00AtanValue.hi = N3.frac (826176827913) (549755813888) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1168422209939 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (68910582163 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G032082F00LogValue.lo) - (1 : Rat)) = N3.frac (68910582163) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5037412290602236045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5538693387418893301183330385920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (14545086819252662168541 : Int) * (68910582163 : Int) * (5538693387418893301183330385920000 : Int) = (1002310400326078906621726334334183 : Int) * 5037412290602236045000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS002G032082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G032082F00LogValue.lo) - (1 : Rat))) = N3.frac (1002310400326078906621726334334183) (5538693387418893301183330385920000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1007482458120447209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (540888026115126298943684608 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (198087754870000000 : Int) * (103272103489 : Int) * (540888026115126298943684608 : Int) = (159819836881549247979921875 : Int) * 1007482458120447209 * 68719476736 := rfl
  have hBridge52 : (q11EdgeS002G032082Y * q11EdgeS002G032082F00AtanValue.lo) = N3.frac (159819836881549247979921875) (540888026115126298943684608) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (5538693387418893301183330385920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (540888026115126298943684608 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (5538693387418893301183330385920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((1002310400326078906621726334334183 : Int) * 540888026115126298943684608 + (159819836881549247979921875 : Int) * 5538693387418893301183330385920000) * (5538693387418893301183330385920000 : Int) = (2638865529993143205936126334334183 : Int) * 5538693387418893301183330385920000 * 540888026115126298943684608 := rfl
  have hBridge57 : ((q11EdgeS002G032082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G032082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS002G032082Y * q11EdgeS002G032082F00AtanValue.lo)) = N3.frac (2638865529993143205936126334334183) (5538693387418893301183330385920000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((292105552485 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (17227645541 : Int) * 274877906944 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G032082F00LogValue.hi) - (1 : Rat)) = N3.frac (17227645541) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5037412290602236045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (1384673346854723325295832596480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (14545086819252662168541 : Int) * (17227645541 : Int) * (1384673346854723325295832596480000 : Int) = (250577600085155998360244749125681 : Int) * 5037412290602236045000 * 274877906944 := rfl
  have hBridge67 : (q11EdgeS002G032082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G032082F00LogValue.hi) - (1 : Rat))) = N3.frac (250577600085155998360244749125681) (1384673346854723325295832596480000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1007482458120447209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4327104208921010391549476864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (198087754870000000 : Int) * (826176827913 : Int) * (4327104208921010391549476864 : Int) = (1278558695053941544424296875 : Int) * 1007482458120447209 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS002G032082Y * q11EdgeS002G032082F00AtanValue.hi) = N3.frac (1278558695053941544424296875) (4327104208921010391549476864) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1384673346854723325295832596480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4327104208921010391549476864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1384673346854723325295832596480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((250577600085155998360244749125681 : Int) * 4327104208921010391549476864 + (1278558695053941544424296875 : Int) * 1384673346854723325295832596480000) * (1384673346854723325295832596480000 : Int) = (659716382502417292576019749125681 : Int) * 1384673346854723325295832596480000 * 4327104208921010391549476864 := rfl
  have hBridge77 : ((q11EdgeS002G032082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G032082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS002G032082Y * q11EdgeS002G032082F00AtanValue.hi)) = N3.frac (659716382502417292576019749125681) (1384673346854723325295832596480000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (5538693387418893301183330385920000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (523853394909 : Int) * 5538693387418893301183330385920000 ≤ (2638865529993143205936126334334183 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5321391764979602084588414207787008 rfl
  have hInt80 : (2638865529993143205936126334334183 : Int) * 1099511627776 < ((523853394909 : Int)+1) * 5538693387418893301183330385920000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 217301622439291216594916178132991 rfl
  have hBridge81 : (rdn ((q11EdgeS002G032082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G032082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS002G032082Y * q11EdgeS002G032082F00AtanValue.lo))) = N3.frac (523853394909) 1099511627776 := root129_rdn_cert (523853394909 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1384673346854723325295832596480000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((523853394914 : Int)-1) * 1384673346854723325295832596480000 < (659716382502417292576019749125681 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 334277049519958867325055408275455 rfl
  have hInt84 : (659716382502417292576019749125681 : Int) * 1099511627776 ≤ (523853394914 : Int) * 1384673346854723325295832596480000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1050396297334764457970777188204544 rfl
  have hBridge85 : (rup ((q11EdgeS002G032082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G032082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS002G032082Y * q11EdgeS002G032082F00AtanValue.hi))) = N3.frac (523853394914) 1099511627776 := root129_rup_cert (523853394914 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G032082F00.g.lo = N3.frac (523853394909) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (523853394909 : Int) * 1099511627776 = (523853394909 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G032082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G032082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS002G032082Y * q11EdgeS002G032082F00AtanValue.lo))) = q11EdgeS002G032082F00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G032082F00.g.hi = N3.frac (261926697457) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (523853394914 : Int) * 549755813888 = (261926697457 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G032082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G032082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS002G032082Y * q11EdgeS002G032082F00AtanValue.hi))) = q11EdgeS002G032082F00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G032082F00.l.lo = N3.frac (1168422209939) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1168422209939 : Int) * 1099511627776 = (1168422209939 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G032082F00LogValue.lo) = q11EdgeS002G032082F00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G032082F00.l.hi = N3.frac (292105552485) (274877906944) := rfl
  have hInt102 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (292105552485 : Int) * 274877906944 = (292105552485 : Int) * 274877906944 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G032082F00LogValue.hi) = q11EdgeS002G032082F00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G032082F00.a.lo = N3.frac (103272103489) (68719476736) := rfl
  have hInt107 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (103272103489 : Int) * 68719476736 = (103272103489 : Int) * 68719476736 := rfl
  have hBridge110 : q11EdgeS002G032082F00AtanValue.lo = q11EdgeS002G032082F00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G032082F00.a.hi = N3.frac (826176827913) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (826176827913 : Int) * 549755813888 = (826176827913 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS002G032082F00AtanValue.hi = q11EdgeS002G032082F00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G032082F00_exact : edge (q11EdgeS002G032082X + frequencyEdge 0) q11EdgeS002G032082Y = q11EdgeS002G032082F00 := by
  rw [q11EdgeS002G032082F00U_exact]
  exact q11EdgeS002G032082F00AtU_exact

end Li2Lean.P0.Q11Data
end
