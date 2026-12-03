/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S003G023.Coordinates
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
def q11EdgeS003G023082F00U : Rat := ((14569675252004053246869 : Rat) / 5107705122938974405000)
def q11EdgeS003G023082F00LogArgument : Rat := ((215099519124880750871497548000786181058303161 : Rat) / 26088651622897043640572477753245104025000000)
def q11EdgeS003G023082F00AtanArgument : Rat := ((14569675252004053246869 : Rat) / 1680500573050000000000)
theorem q11EdgeS003G023082F00U_exact : q11EdgeS003G023082X + frequencyEdge 0 = q11EdgeS003G023082F00U := by
  have hBridge1 : q11EdgeS003G023082X = N3.frac (12015822690534566044369) (5107705122938974405000) := rfl
  have hBridge2 : frequencyEdge 0 = N3.frac (1) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, Nat.cast_one, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5107705122938974405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5107705122938974405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12015822690534566044369 : Int) * 2 + (1 : Int) * 5107705122938974405000) * (5107705122938974405000 : Int) = (14569675252004053246869 : Int) * 5107705122938974405000 * 2 := rfl
  have hBridge7 : (q11EdgeS003G023082X + frequencyEdge 0) = N3.frac (14569675252004053246869) (5107705122938974405000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G023082F00U = N3.frac (14569675252004053246869) (5107705122938974405000) := rfl
  have hInt9 : (5107705122938974405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5107705122938974405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (14569675252004053246869 : Int) * 5107705122938974405000 = (14569675252004053246869 : Int) * 5107705122938974405000 := rfl
  have hBridge12 : (q11EdgeS003G023082X + frequencyEdge 0) = q11EdgeS003G023082F00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G023082F00LogArgument_exact : q11EdgeS003G023082F00U ^ 2 + q11EdgeS003G023082Y ^ 2 = q11EdgeS003G023082F00LogArgument := by
  have hBridge1 : q11EdgeS003G023082F00U = N3.frac (14569675252004053246869) (5107705122938974405000) := rfl
  have hInt2 : (5107705122938974405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5107705122938974405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (26088651622897043640572477753245104025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (14569675252004053246869 : Int) * (14569675252004053246869 : Int) * (26088651622897043640572477753245104025000000 : Int) = (212275436948859372485195048000786181058303161 : Int) * 5107705122938974405000 * 5107705122938974405000 := rfl
  have hBridge6 : (q11EdgeS003G023082F00U * q11EdgeS003G023082F00U) = N3.frac (212275436948859372485195048000786181058303161) (26088651622897043640572477753245104025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G023082F00U ^ 2) = (q11EdgeS003G023082F00U * q11EdgeS003G023082F00U) := pow_two q11EdgeS003G023082F00U
  have hBridge8 : (q11EdgeS003G023082F00U ^ 2) = N3.frac (212275436948859372485195048000786181058303161) (26088651622897043640572477753245104025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G023082Y = N3.frac (336100114610000000) (1021541024587794881) := rfl
  have hInt10 : (1021541024587794881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1021541024587794881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1043546064915881745622899110129804161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (336100114610000000 : Int) * (336100114610000000 : Int) * (1043546064915881745622899110129804161 : Int) = (112963287040855135452100000000000000 : Int) * 1021541024587794881 * 1021541024587794881 := rfl
  have hBridge14 : (q11EdgeS003G023082Y * q11EdgeS003G023082Y) = N3.frac (112963287040855135452100000000000000) (1043546064915881745622899110129804161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS003G023082Y ^ 2) = (q11EdgeS003G023082Y * q11EdgeS003G023082Y) := pow_two q11EdgeS003G023082Y
  have hBridge16 : (q11EdgeS003G023082Y ^ 2) = N3.frac (112963287040855135452100000000000000) (1043546064915881745622899110129804161) := hBridge15.trans hBridge14
  have hInt17 : (26088651622897043640572477753245104025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1043546064915881745622899110129804161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (26088651622897043640572477753245104025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((212275436948859372485195048000786181058303161 : Int) * 1043546064915881745622899110129804161 + (112963287040855135452100000000000000 : Int) * 26088651622897043640572477753245104025000000) * (26088651622897043640572477753245104025000000 : Int) = (215099519124880750871497548000786181058303161 : Int) * 26088651622897043640572477753245104025000000 * 1043546064915881745622899110129804161 := rfl
  have hBridge21 : ((q11EdgeS003G023082F00U ^ 2) + (q11EdgeS003G023082Y ^ 2)) = N3.frac (215099519124880750871497548000786181058303161) (26088651622897043640572477753245104025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G023082F00LogArgument = N3.frac (215099519124880750871497548000786181058303161) (26088651622897043640572477753245104025000000) := rfl
  have hInt23 : (26088651622897043640572477753245104025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (26088651622897043640572477753245104025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (215099519124880750871497548000786181058303161 : Int) * 26088651622897043640572477753245104025000000 = (215099519124880750871497548000786181058303161 : Int) * 26088651622897043640572477753245104025000000 := rfl
  have hBridge26 : ((q11EdgeS003G023082F00U ^ 2) + (q11EdgeS003G023082Y ^ 2)) = q11EdgeS003G023082F00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G023082F00AtanArgument_exact : q11EdgeS003G023082F00U / q11EdgeS003G023082Y = q11EdgeS003G023082F00AtanArgument := by
  have hBridge1 : q11EdgeS003G023082F00U = N3.frac (14569675252004053246869) (5107705122938974405000) := rfl
  have hBridge2 : q11EdgeS003G023082Y = N3.frac (336100114610000000) (1021541024587794881) := rfl
  have hInt3 : (5107705122938974405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1021541024587794881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1680500573050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (336100114610000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (14569675252004053246869 : Int) * 1021541024587794881 * (1680500573050000000000 : Int) = (14569675252004053246869 : Int) * 5107705122938974405000 * (336100114610000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G023082F00U / q11EdgeS003G023082Y) = N3.frac (14569675252004053246869) (1680500573050000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G023082F00AtanArgument = N3.frac (14569675252004053246869) (1680500573050000000000) := rfl
  have hInt10 : (1680500573050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1680500573050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (14569675252004053246869 : Int) * 1680500573050000000000 = (14569675252004053246869 : Int) * 1680500573050000000000 := rfl
  have hBridge13 : (q11EdgeS003G023082F00U / q11EdgeS003G023082Y) = q11EdgeS003G023082F00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G023082F00LogK : Int := 3
def q11EdgeS003G023082F00LogDown : Rat := ((566588362407 : Rat) / 549755813888)
def q11EdgeS003G023082F00LogUp : Rat := ((1133176724815 : Rat) / 1099511627776)
def q11EdgeS003G023082F00LogY : Rat := ((16832548519 : Rat) / 1116344176295)
theorem q11EdgeS003G023082F00LogK_exact : logRed q11EdgeS003G023082F00LogArgument = q11EdgeS003G023082F00LogK := by
  have hBridge1 : q11EdgeS003G023082F00LogArgument = N3.frac (215099519124880750871497548000786181058303161) (26088651622897043640572477753245104025000000) := rfl
  have hInt2 : (26088651622897043640572477753245104025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (8880234912232535227160578350514079693946441 : Int) * 215099519124880750871497548000786181058303161 + (-73217055712482351038209557913796871282962363 : Int) * 26088651622897043640572477753245104025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G023082F00LogArgument.num = (215099519124880750871497548000786181058303161 : Int) ∧ q11EdgeS003G023082F00LogArgument.den = (26088651622897043640572477753245104025000000 : Nat) := N3.canonical hInt2 (8880234912232535227160578350514079693946441) (-73217055712482351038209557913796871282962363) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 147 ≤ 215099519124880750871497548000786181058303161 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (215099519124880750871497548000786181058303161 : Nat) < 2 ^ (147 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 215099519124880750871497548000786181058303161 = 147 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 26088651622897043640572477753245104025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (26088651622897043640572477753245104025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 26088651622897043640572477753245104025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt12 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt13 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge14 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (3 : Int) = (8 : Rat) := hBridge14
  have hBridge16 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge15.trans hBridge11
  have hInt17 : (26088651622897043640572477753245104025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (208709212983176349124579822025960832200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (215099519124880750871497548000786181058303161 : Int) * 1 * (208709212983176349124579822025960832200000000 : Int) = (215099519124880750871497548000786181058303161 : Int) * 26088651622897043640572477753245104025000000 * (8 : Int) := rfl
  have hBridge22 : (q11EdgeS003G023082F00LogArgument / pow2z (3 : Int)) = N3.frac (215099519124880750871497548000786181058303161) (208709212983176349124579822025960832200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (208709212983176349124579822025960832200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 208709212983176349124579822025960832199999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (215099519124880750871497548000786181058303161 : Int) * 3 ≤ (4 : Int) * 208709212983176349124579822025960832200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 189538294558063143883826644101484785625090517 rfl
  have hBridge42 : (q11EdgeS003G023082F00LogArgument / pow2z (3 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (208709212983176349124579822025960832200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 208709212983176349124579822025960832199999999 rfl
  have hInt45 : (2 : Int) * 208709212983176349124579822025960832200000000 ≤ (215099519124880750871497548000786181058303161 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 227880131408289554365332999950436878774909483 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G023082F00LogArgument / pow2z (3 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (147 : Int) - 144 = 3 := rfl
  have he : (Nat.log2 q11EdgeS003G023082F00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G023082F00LogArgument.den : Int) = 3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 215099519124880750871497548000786181058303161 : Int) - (Nat.log2 26088651622897043640572477753245104025000000 : Int)) = 3
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G023082F00LogArgument (3) he hBridge42 hBridge46
theorem q11EdgeS003G023082F00LogDown_exact : rdn (q11EdgeS003G023082F00LogArgument / pow2z q11EdgeS003G023082F00LogK) = q11EdgeS003G023082F00LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G023082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS003G023082F00LogK]
  have hBridge8 : pow2z q11EdgeS003G023082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G023082F00LogArgument = N3.frac (215099519124880750871497548000786181058303161) (26088651622897043640572477753245104025000000) := rfl
  have hInt10 : (26088651622897043640572477753245104025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (208709212983176349124579822025960832200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (215099519124880750871497548000786181058303161 : Int) * 1 * (208709212983176349124579822025960832200000000 : Int) = (215099519124880750871497548000786181058303161 : Int) * 26088651622897043640572477753245104025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS003G023082F00LogArgument / pow2z q11EdgeS003G023082F00LogK) = N3.frac (215099519124880750871497548000786181058303161) (208709212983176349124579822025960832200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (208709212983176349124579822025960832200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1133176724814 : Int) * 208709212983176349124579822025960832200000000 ≤ (215099519124880750871497548000786181058303161 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 49135629032220817847794549299736700796199936 rfl
  have hInt18 : (215099519124880750871497548000786181058303161 : Int) * 1099511627776 < ((1133176724814 : Int)+1) * 208709212983176349124579822025960832200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 159573583950955531276785272726224131403800063 rfl
  have hBridge19 : (rdn (q11EdgeS003G023082F00LogArgument / pow2z q11EdgeS003G023082F00LogK)) = N3.frac (1133176724814) 1099511627776 := root129_rdn_cert (1133176724814 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G023082F00LogDown = N3.frac (566588362407) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1133176724814 : Int) * 549755813888 = (566588362407 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G023082F00LogArgument / pow2z q11EdgeS003G023082F00LogK)) = q11EdgeS003G023082F00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G023082F00LogUp_exact : rup (q11EdgeS003G023082F00LogArgument / pow2z q11EdgeS003G023082F00LogK) = q11EdgeS003G023082F00LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G023082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS003G023082F00LogK]
  have hBridge8 : pow2z q11EdgeS003G023082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G023082F00LogArgument = N3.frac (215099519124880750871497548000786181058303161) (26088651622897043640572477753245104025000000) := rfl
  have hInt10 : (26088651622897043640572477753245104025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (208709212983176349124579822025960832200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (215099519124880750871497548000786181058303161 : Int) * 1 * (208709212983176349124579822025960832200000000 : Int) = (215099519124880750871497548000786181058303161 : Int) * 26088651622897043640572477753245104025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS003G023082F00LogArgument / pow2z q11EdgeS003G023082F00LogK) = N3.frac (215099519124880750871497548000786181058303161) (208709212983176349124579822025960832200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (208709212983176349124579822025960832200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1133176724815 : Int)-1) * 208709212983176349124579822025960832200000000 < (215099519124880750871497548000786181058303161 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 49135629032220817847794549299736700796199935 rfl
  have hInt18 : (215099519124880750871497548000786181058303161 : Int) * 1099511627776 ≤ (1133176724815 : Int) * 208709212983176349124579822025960832200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 159573583950955531276785272726224131403800064 rfl
  have hBridge19 : (rup (q11EdgeS003G023082F00LogArgument / pow2z q11EdgeS003G023082F00LogK)) = N3.frac (1133176724815) 1099511627776 := root129_rup_cert (1133176724815 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G023082F00LogUp = N3.frac (1133176724815) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1133176724815 : Int) * 1099511627776 = (1133176724815 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G023082F00LogArgument / pow2z q11EdgeS003G023082F00LogK)) = q11EdgeS003G023082F00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G023082F00LogY_exact : logCoordinate q11EdgeS003G023082F00LogDown = q11EdgeS003G023082F00LogY := by
  have hBridge1 : q11EdgeS003G023082F00LogDown = N3.frac (566588362407) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((566588362407 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (16832548519 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS003G023082F00LogDown - (1 : Rat)) = N3.frac (16832548519) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((566588362407 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1116344176295 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS003G023082F00LogDown + (1 : Rat)) = N3.frac (1116344176295) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1116344176295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1116344176295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (16832548519 : Int) * 549755813888 * (1116344176295 : Int) = (16832548519 : Int) * 549755813888 * (1116344176295 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G023082F00LogDown - (1 : Rat)) / (q11EdgeS003G023082F00LogDown + (1 : Rat))) = N3.frac (16832548519) (1116344176295) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G023082F00LogDown = ((q11EdgeS003G023082F00LogDown - (1 : Rat)) / (q11EdgeS003G023082F00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G023082F00LogDown = N3.frac (16832548519) (1116344176295) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G023082F00LogY = N3.frac (16832548519) (1116344176295) := rfl
  have hInt23 : (1116344176295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1116344176295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (16832548519 : Int) * 1116344176295 = (16832548519 : Int) * 1116344176295 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G023082F00LogDown = q11EdgeS003G023082F00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G023082F00LogH0 : Rat := ((2083278164344636264167933415668302778638489162166218562093577674434475891235140296232800609431121613758390165465687239219388 : Rat) / 2083120273892798308007762514096584079423012033059058975605771396719779494842281000346352786865027213902034192097606376953125)
def q11EdgeS003G023082F00LogH1 : Rat := ((557257750669596329143669530987227257367596513349897666140475425101906664417878600331568677521669383 : Rat) / 1671545194993559762309894016369695669483433011882071368518711053261823152521837261871637977208203125)
def q11EdgeS003G023082F00LogH2 : Rat := ((268301086505829329337593703851698493920546005789033837401661771092911336928 : Rat) / 1341287574185380918466241645885611215207719360850016217475039394823931453125)
def q11EdgeS003G023082F00LogH3 : Rat := ((153781624155576180852904052866593325133656591659023 : Rat) / 1076281013551078543451490299723229911075256467983125)
def q11EdgeS003G023082F00LogH4 : Rat := ((13711017531632182841037524 : Rat) / 123376207674828441952775475)
def q11EdgeS003G023082F00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G023082F00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G023082F00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G023082F00LogP1 : Rat := ((283334689644489093361 : Rat) / 1246224319947762039927025)
def q11EdgeS003G023082F00LogP2 : Rat := ((80278546355938955078027990919283774276321 : Rat) / 1553075055629261967462467964968585730267325350625)
def q11EdgeS003G023082F00LogP3 : Rat := ((22745697016870694697296139096510059166677151213993295180604881 : Rat) / 1935479905029409694756481451494388477933216970923544325360807207538140625)
def q11EdgeS003G023082F00LogP4 : Rat := ((6444645005022639683539347058641037623797583514170987106982722097297899507261295041 : Rat) / 2412042128417835154848331913953384804449398285544114528887028936885747694836706005586779187890625)
def q11EdgeS003G023082F00LogP5 : Rat := ((1825991492366996469015217659046376899169471762848758121610699069921042974022475953543497926100815322801 : Rat) / 3005945561172869131324332632174003000610406974111196212995341120807762618820030303530090601536835806496441835638681640625)
def q11EdgeS003G023082F00LogP6 : Rat := ((517366732783280419813029737887519192893842907818662006750478124410332790171112235490490035399592425801554189163913041024161 : Rat) / 3746082462772652771427572365890911651189070560616318820859807999184325167061965377733818292135649714863114280004888331552877131048564082275390625)
theorem q11EdgeS003G023082F00LogH6_exact : hsum (q11EdgeS003G023082F00LogY ^ 2) 6 0 = q11EdgeS003G023082F00LogH6 := by
  have hBridge1 : q11EdgeS003G023082F00LogY = N3.frac (16832548519) (1116344176295) := rfl
  have hInt2 : (1116344176295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1116344176295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1246224319947762039927025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (16832548519 : Int) * (16832548519 : Int) * (1246224319947762039927025 : Int) = (283334689644489093361 : Int) * 1116344176295 * 1116344176295 := rfl
  have hBridge6 : (q11EdgeS003G023082F00LogY * q11EdgeS003G023082F00LogY) = N3.frac (283334689644489093361) (1246224319947762039927025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G023082F00LogY ^ 2) = (q11EdgeS003G023082F00LogY * q11EdgeS003G023082F00LogY) := pow_two q11EdgeS003G023082F00LogY
  have hBridge8 : (q11EdgeS003G023082F00LogY ^ 2) = N3.frac (283334689644489093361) (1246224319947762039927025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G023082F00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G023082F00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G023082F00LogH5_exact : hsum (q11EdgeS003G023082F00LogY ^ 2) 5 1 = q11EdgeS003G023082F00LogH5 := by
  have hBridge1 : q11EdgeS003G023082F00LogY = N3.frac (16832548519) (1116344176295) := rfl
  have hInt2 : (1116344176295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1116344176295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1246224319947762039927025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (16832548519 : Int) * (16832548519 : Int) * (1246224319947762039927025 : Int) = (283334689644489093361 : Int) * 1116344176295 * 1116344176295 := rfl
  have hBridge6 : (q11EdgeS003G023082F00LogY * q11EdgeS003G023082F00LogY) = N3.frac (283334689644489093361) (1246224319947762039927025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G023082F00LogY ^ 2) = (q11EdgeS003G023082F00LogY * q11EdgeS003G023082F00LogY) := pow_two q11EdgeS003G023082F00LogY
  have hBridge8 : (q11EdgeS003G023082F00LogY ^ 2) = N3.frac (283334689644489093361) (1246224319947762039927025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G023082F00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G023082F00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1246224319947762039927025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (283334689644489093361 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1246224319947762039927025 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G023082F00LogY ^ 2) * q11EdgeS003G023082F00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G023082F00LogY ^ 2) * q11EdgeS003G023082F00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G023082F00LogY ^ 2) * q11EdgeS003G023082F00LogH6)) = q11EdgeS003G023082F00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G023082F00LogY ^ 2) 5 0 q11EdgeS003G023082F00LogH6 q11EdgeS003G023082F00LogH5 q11EdgeS003G023082F00LogH6_exact hBridge32
theorem q11EdgeS003G023082F00LogH4_exact : hsum (q11EdgeS003G023082F00LogY ^ 2) 4 2 = q11EdgeS003G023082F00LogH4 := by
  have hBridge1 : q11EdgeS003G023082F00LogY = N3.frac (16832548519) (1116344176295) := rfl
  have hInt2 : (1116344176295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1116344176295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1246224319947762039927025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (16832548519 : Int) * (16832548519 : Int) * (1246224319947762039927025 : Int) = (283334689644489093361 : Int) * 1116344176295 * 1116344176295 := rfl
  have hBridge6 : (q11EdgeS003G023082F00LogY * q11EdgeS003G023082F00LogY) = N3.frac (283334689644489093361) (1246224319947762039927025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G023082F00LogY ^ 2) = (q11EdgeS003G023082F00LogY * q11EdgeS003G023082F00LogY) := pow_two q11EdgeS003G023082F00LogY
  have hBridge8 : (q11EdgeS003G023082F00LogY ^ 2) = N3.frac (283334689644489093361) (1246224319947762039927025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G023082F00LogH4 = N3.frac (13711017531632182841037524) (123376207674828441952775475) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G023082F00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1246224319947762039927025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (13708467519425382439197275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (283334689644489093361 : Int) * (1 : Int) * (13708467519425382439197275 : Int) = (283334689644489093361 : Int) * 1246224319947762039927025 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G023082F00LogY ^ 2) * q11EdgeS003G023082F00LogH5) = N3.frac (283334689644489093361) (13708467519425382439197275) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (13708467519425382439197275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (123376207674828441952775475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 13708467519425382439197275 + (283334689644489093361 : Int) * 9) * (123376207674828441952775475 : Int) = (13711017531632182841037524 : Int) * 9 * 13708467519425382439197275 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G023082F00LogY ^ 2) * q11EdgeS003G023082F00LogH5)) = N3.frac (13711017531632182841037524) (123376207674828441952775475) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (123376207674828441952775475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (123376207674828441952775475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (13711017531632182841037524 : Int) * 123376207674828441952775475 = (13711017531632182841037524 : Int) * 123376207674828441952775475 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G023082F00LogY ^ 2) * q11EdgeS003G023082F00LogH5)) = q11EdgeS003G023082F00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G023082F00LogY ^ 2) 4 1 q11EdgeS003G023082F00LogH5 q11EdgeS003G023082F00LogH4 q11EdgeS003G023082F00LogH5_exact hBridge32
theorem q11EdgeS003G023082F00LogH3_exact : hsum (q11EdgeS003G023082F00LogY ^ 2) 3 3 = q11EdgeS003G023082F00LogH3 := by
  have hBridge1 : q11EdgeS003G023082F00LogY = N3.frac (16832548519) (1116344176295) := rfl
  have hInt2 : (1116344176295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1116344176295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1246224319947762039927025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (16832548519 : Int) * (16832548519 : Int) * (1246224319947762039927025 : Int) = (283334689644489093361 : Int) * 1116344176295 * 1116344176295 := rfl
  have hBridge6 : (q11EdgeS003G023082F00LogY * q11EdgeS003G023082F00LogY) = N3.frac (283334689644489093361) (1246224319947762039927025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G023082F00LogY ^ 2) = (q11EdgeS003G023082F00LogY * q11EdgeS003G023082F00LogY) := pow_two q11EdgeS003G023082F00LogY
  have hBridge8 : (q11EdgeS003G023082F00LogY ^ 2) = N3.frac (283334689644489093361) (1246224319947762039927025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G023082F00LogH3 = N3.frac (153781624155576180852904052866593325133656591659023) (1076281013551078543451490299723229911075256467983125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G023082F00LogH4 = N3.frac (13711017531632182841037524) (123376207674828441952775475) := rfl
  have hInt19 : (1246224319947762039927025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (123376207674828441952775475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (153754430507296934778784328531889987296465209711875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (283334689644489093361 : Int) * (13711017531632182841037524 : Int) * (153754430507296934778784328531889987296465209711875 : Int) = (3884806897035153445674904957619691027340278164 : Int) * 1246224319947762039927025 * 123376207674828441952775475 := rfl
  have hBridge23 : ((q11EdgeS003G023082F00LogY ^ 2) * q11EdgeS003G023082F00LogH4) = N3.frac (3884806897035153445674904957619691027340278164) (153754430507296934778784328531889987296465209711875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (153754430507296934778784328531889987296465209711875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1076281013551078543451490299723229911075256467983125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 153754430507296934778784328531889987296465209711875 + (3884806897035153445674904957619691027340278164 : Int) * 7) * (1076281013551078543451490299723229911075256467983125 : Int) = (153781624155576180852904052866593325133656591659023 : Int) * 7 * 153754430507296934778784328531889987296465209711875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G023082F00LogY ^ 2) * q11EdgeS003G023082F00LogH4)) = N3.frac (153781624155576180852904052866593325133656591659023) (1076281013551078543451490299723229911075256467983125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1076281013551078543451490299723229911075256467983125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1076281013551078543451490299723229911075256467983125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (153781624155576180852904052866593325133656591659023 : Int) * 1076281013551078543451490299723229911075256467983125 = (153781624155576180852904052866593325133656591659023 : Int) * 1076281013551078543451490299723229911075256467983125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G023082F00LogY ^ 2) * q11EdgeS003G023082F00LogH4)) = q11EdgeS003G023082F00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G023082F00LogY ^ 2) 3 2 q11EdgeS003G023082F00LogH4 q11EdgeS003G023082F00LogH3 q11EdgeS003G023082F00LogH4_exact hBridge32
theorem q11EdgeS003G023082F00LogH2_exact : hsum (q11EdgeS003G023082F00LogY ^ 2) 2 4 = q11EdgeS003G023082F00LogH2 := by
  have hBridge1 : q11EdgeS003G023082F00LogY = N3.frac (16832548519) (1116344176295) := rfl
  have hInt2 : (1116344176295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1116344176295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1246224319947762039927025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (16832548519 : Int) * (16832548519 : Int) * (1246224319947762039927025 : Int) = (283334689644489093361 : Int) * 1116344176295 * 1116344176295 := rfl
  have hBridge6 : (q11EdgeS003G023082F00LogY * q11EdgeS003G023082F00LogY) = N3.frac (283334689644489093361) (1246224319947762039927025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G023082F00LogY ^ 2) = (q11EdgeS003G023082F00LogY * q11EdgeS003G023082F00LogY) := pow_two q11EdgeS003G023082F00LogY
  have hBridge8 : (q11EdgeS003G023082F00LogY ^ 2) = N3.frac (283334689644489093361) (1246224319947762039927025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G023082F00LogH2 = N3.frac (268301086505829329337593703851698493920546005789033837401661771092911336928) (1341287574185380918466241645885611215207719360850016217475039394823931453125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G023082F00LogH3 = N3.frac (153781624155576180852904052866593325133656591659023) (1076281013551078543451490299723229911075256467983125) := rfl
  have hInt19 : (1246224319947762039927025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1076281013551078543451490299723229911075256467983125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1341287574185380918466241645885611215207719360850016217475039394823931453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (283334689644489093361 : Int) * (153781624155576180852904052866593325133656591659023 : Int) * (1341287574185380918466241645885611215207719360850016217475039394823931453125 : Int) = (43571668753145644345374674576250879002133619030593906653892128125046303 : Int) * 1246224319947762039927025 * 1076281013551078543451490299723229911075256467983125 := rfl
  have hBridge23 : ((q11EdgeS003G023082F00LogY ^ 2) * q11EdgeS003G023082F00LogH3) = N3.frac (43571668753145644345374674576250879002133619030593906653892128125046303) (1341287574185380918466241645885611215207719360850016217475039394823931453125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1341287574185380918466241645885611215207719360850016217475039394823931453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1341287574185380918466241645885611215207719360850016217475039394823931453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1341287574185380918466241645885611215207719360850016217475039394823931453125 + (43571668753145644345374674576250879002133619030593906653892128125046303 : Int) * 5) * (1341287574185380918466241645885611215207719360850016217475039394823931453125 : Int) = (268301086505829329337593703851698493920546005789033837401661771092911336928 : Int) * 5 * 1341287574185380918466241645885611215207719360850016217475039394823931453125 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G023082F00LogY ^ 2) * q11EdgeS003G023082F00LogH3)) = N3.frac (268301086505829329337593703851698493920546005789033837401661771092911336928) (1341287574185380918466241645885611215207719360850016217475039394823931453125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1341287574185380918466241645885611215207719360850016217475039394823931453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1341287574185380918466241645885611215207719360850016217475039394823931453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (268301086505829329337593703851698493920546005789033837401661771092911336928 : Int) * 1341287574185380918466241645885611215207719360850016217475039394823931453125 = (268301086505829329337593703851698493920546005789033837401661771092911336928 : Int) * 1341287574185380918466241645885611215207719360850016217475039394823931453125 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G023082F00LogY ^ 2) * q11EdgeS003G023082F00LogH3)) = q11EdgeS003G023082F00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G023082F00LogY ^ 2) 2 3 q11EdgeS003G023082F00LogH3 q11EdgeS003G023082F00LogH2 q11EdgeS003G023082F00LogH3_exact hBridge32
theorem q11EdgeS003G023082F00LogH1_exact : hsum (q11EdgeS003G023082F00LogY ^ 2) 1 5 = q11EdgeS003G023082F00LogH1 := by
  have hBridge1 : q11EdgeS003G023082F00LogY = N3.frac (16832548519) (1116344176295) := rfl
  have hInt2 : (1116344176295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1116344176295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1246224319947762039927025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (16832548519 : Int) * (16832548519 : Int) * (1246224319947762039927025 : Int) = (283334689644489093361 : Int) * 1116344176295 * 1116344176295 := rfl
  have hBridge6 : (q11EdgeS003G023082F00LogY * q11EdgeS003G023082F00LogY) = N3.frac (283334689644489093361) (1246224319947762039927025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G023082F00LogY ^ 2) = (q11EdgeS003G023082F00LogY * q11EdgeS003G023082F00LogY) := pow_two q11EdgeS003G023082F00LogY
  have hBridge8 : (q11EdgeS003G023082F00LogY ^ 2) = N3.frac (283334689644489093361) (1246224319947762039927025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G023082F00LogH1 = N3.frac (557257750669596329143669530987227257367596513349897666140475425101906664417878600331568677521669383) (1671545194993559762309894016369695669483433011882071368518711053261823152521837261871637977208203125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G023082F00LogH2 = N3.frac (268301086505829329337593703851698493920546005789033837401661771092911336928) (1341287574185380918466241645885611215207719360850016217475039394823931453125) := rfl
  have hInt19 : (1246224319947762039927025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1341287574185380918466241645885611215207719360850016217475039394823931453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1671545194993559762309894016369695669483433011882071368518711053261823152521837261871637977208203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (283334689644489093361 : Int) * (268301086505829329337593703851698493920546005789033837401661771092911336928 : Int) * (1671545194993559762309894016369695669483433011882071368518711053261823152521837261871637977208203125 : Int) = (76019005076408373704858863995367539785509389207209967571740681298946910599513041022685118935008 : Int) * 1246224319947762039927025 * 1341287574185380918466241645885611215207719360850016217475039394823931453125 := rfl
  have hBridge23 : ((q11EdgeS003G023082F00LogY ^ 2) * q11EdgeS003G023082F00LogH2) = N3.frac (76019005076408373704858863995367539785509389207209967571740681298946910599513041022685118935008) (1671545194993559762309894016369695669483433011882071368518711053261823152521837261871637977208203125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1671545194993559762309894016369695669483433011882071368518711053261823152521837261871637977208203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1671545194993559762309894016369695669483433011882071368518711053261823152521837261871637977208203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1671545194993559762309894016369695669483433011882071368518711053261823152521837261871637977208203125 + (76019005076408373704858863995367539785509389207209967571740681298946910599513041022685118935008 : Int) * 3) * (1671545194993559762309894016369695669483433011882071368518711053261823152521837261871637977208203125 : Int) = (557257750669596329143669530987227257367596513349897666140475425101906664417878600331568677521669383 : Int) * 3 * 1671545194993559762309894016369695669483433011882071368518711053261823152521837261871637977208203125 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G023082F00LogY ^ 2) * q11EdgeS003G023082F00LogH2)) = N3.frac (557257750669596329143669530987227257367596513349897666140475425101906664417878600331568677521669383) (1671545194993559762309894016369695669483433011882071368518711053261823152521837261871637977208203125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1671545194993559762309894016369695669483433011882071368518711053261823152521837261871637977208203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1671545194993559762309894016369695669483433011882071368518711053261823152521837261871637977208203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (557257750669596329143669530987227257367596513349897666140475425101906664417878600331568677521669383 : Int) * 1671545194993559762309894016369695669483433011882071368518711053261823152521837261871637977208203125 = (557257750669596329143669530987227257367596513349897666140475425101906664417878600331568677521669383 : Int) * 1671545194993559762309894016369695669483433011882071368518711053261823152521837261871637977208203125 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G023082F00LogY ^ 2) * q11EdgeS003G023082F00LogH2)) = q11EdgeS003G023082F00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G023082F00LogY ^ 2) 1 4 q11EdgeS003G023082F00LogH2 q11EdgeS003G023082F00LogH1 q11EdgeS003G023082F00LogH2_exact hBridge32
theorem q11EdgeS003G023082F00LogH0_exact : hsum (q11EdgeS003G023082F00LogY ^ 2) 0 6 = q11EdgeS003G023082F00LogH0 := by
  have hBridge1 : q11EdgeS003G023082F00LogY = N3.frac (16832548519) (1116344176295) := rfl
  have hInt2 : (1116344176295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1116344176295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1246224319947762039927025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (16832548519 : Int) * (16832548519 : Int) * (1246224319947762039927025 : Int) = (283334689644489093361 : Int) * 1116344176295 * 1116344176295 := rfl
  have hBridge6 : (q11EdgeS003G023082F00LogY * q11EdgeS003G023082F00LogY) = N3.frac (283334689644489093361) (1246224319947762039927025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G023082F00LogY ^ 2) = (q11EdgeS003G023082F00LogY * q11EdgeS003G023082F00LogY) := pow_two q11EdgeS003G023082F00LogY
  have hBridge8 : (q11EdgeS003G023082F00LogY ^ 2) = N3.frac (283334689644489093361) (1246224319947762039927025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G023082F00LogH0 = N3.frac (2083278164344636264167933415668302778638489162166218562093577674434475891235140296232800609431121613758390165465687239219388) (2083120273892798308007762514096584079423012033059058975605771396719779494842281000346352786865027213902034192097606376953125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G023082F00LogH1 = N3.frac (557257750669596329143669530987227257367596513349897666140475425101906664417878600331568677521669383) (1671545194993559762309894016369695669483433011882071368518711053261823152521837261871637977208203125) := rfl
  have hInt19 : (1246224319947762039927025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1671545194993559762309894016369695669483433011882071368518711053261823152521837261871637977208203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2083120273892798308007762514096584079423012033059058975605771396719779494842281000346352786865027213902034192097606376953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (283334689644489093361 : Int) * (557257750669596329143669530987227257367596513349897666140475425101906664417878600331568677521669383 : Int) * (2083120273892798308007762514096584079423012033059058975605771396719779494842281000346352786865027213902034192097606376953125 : Int) = (157890451837956160170901571718699215477129107159586487806277714696396392859295886447822566094399856355973368080862266263 : Int) * 1246224319947762039927025 * 1671545194993559762309894016369695669483433011882071368518711053261823152521837261871637977208203125 := rfl
  have hBridge23 : ((q11EdgeS003G023082F00LogY ^ 2) * q11EdgeS003G023082F00LogH1) = N3.frac (157890451837956160170901571718699215477129107159586487806277714696396392859295886447822566094399856355973368080862266263) (2083120273892798308007762514096584079423012033059058975605771396719779494842281000346352786865027213902034192097606376953125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2083120273892798308007762514096584079423012033059058975605771396719779494842281000346352786865027213902034192097606376953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2083120273892798308007762514096584079423012033059058975605771396719779494842281000346352786865027213902034192097606376953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2083120273892798308007762514096584079423012033059058975605771396719779494842281000346352786865027213902034192097606376953125 + (157890451837956160170901571718699215477129107159586487806277714696396392859295886447822566094399856355973368080862266263 : Int) * 1) * (2083120273892798308007762514096584079423012033059058975605771396719779494842281000346352786865027213902034192097606376953125 : Int) = (2083278164344636264167933415668302778638489162166218562093577674434475891235140296232800609431121613758390165465687239219388 : Int) * 1 * 2083120273892798308007762514096584079423012033059058975605771396719779494842281000346352786865027213902034192097606376953125 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G023082F00LogY ^ 2) * q11EdgeS003G023082F00LogH1)) = N3.frac (2083278164344636264167933415668302778638489162166218562093577674434475891235140296232800609431121613758390165465687239219388) (2083120273892798308007762514096584079423012033059058975605771396719779494842281000346352786865027213902034192097606376953125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2083120273892798308007762514096584079423012033059058975605771396719779494842281000346352786865027213902034192097606376953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2083120273892798308007762514096584079423012033059058975605771396719779494842281000346352786865027213902034192097606376953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2083278164344636264167933415668302778638489162166218562093577674434475891235140296232800609431121613758390165465687239219388 : Int) * 2083120273892798308007762514096584079423012033059058975605771396719779494842281000346352786865027213902034192097606376953125 = (2083278164344636264167933415668302778638489162166218562093577674434475891235140296232800609431121613758390165465687239219388 : Int) * 2083120273892798308007762514096584079423012033059058975605771396719779494842281000346352786865027213902034192097606376953125 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G023082F00LogY ^ 2) * q11EdgeS003G023082F00LogH1)) = q11EdgeS003G023082F00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G023082F00LogY ^ 2) 0 5 q11EdgeS003G023082F00LogH1 q11EdgeS003G023082F00LogH0 q11EdgeS003G023082F00LogH1_exact hBridge32
theorem q11EdgeS003G023082F00LogP0_exact : (q11EdgeS003G023082F00LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G023082F00LogP0 := by
  have hBridge1 : q11EdgeS003G023082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G023082F00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G023082F00LogP1_exact : (q11EdgeS003G023082F00LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G023082F00LogP1 := by
  have hBridge1 : q11EdgeS003G023082F00LogP1 = N3.frac (283334689644489093361) (1246224319947762039927025) := rfl
  have hBridge2 : q11EdgeS003G023082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G023082F00LogY = N3.frac (16832548519) (1116344176295) := rfl
  have hInt4 : (1116344176295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1116344176295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1246224319947762039927025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (16832548519 : Int) * (16832548519 : Int) * (1246224319947762039927025 : Int) = (283334689644489093361 : Int) * 1116344176295 * 1116344176295 := rfl
  have hBridge8 : (q11EdgeS003G023082F00LogY * q11EdgeS003G023082F00LogY) = N3.frac (283334689644489093361) (1246224319947762039927025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G023082F00LogY ^ 2) = (q11EdgeS003G023082F00LogY * q11EdgeS003G023082F00LogY) := pow_two q11EdgeS003G023082F00LogY
  have hBridge10 : (q11EdgeS003G023082F00LogY ^ 2) = N3.frac (283334689644489093361) (1246224319947762039927025) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1246224319947762039927025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1246224319947762039927025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (283334689644489093361 : Int) * (1246224319947762039927025 : Int) = (283334689644489093361 : Int) * 1 * 1246224319947762039927025 := rfl
  have hBridge15 : (q11EdgeS003G023082F00LogP0 * (q11EdgeS003G023082F00LogY ^ 2)) = N3.frac (283334689644489093361) (1246224319947762039927025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1246224319947762039927025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1246224319947762039927025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (283334689644489093361 : Int) * 1246224319947762039927025 = (283334689644489093361 : Int) * 1246224319947762039927025 := rfl
  have hBridge19 : (q11EdgeS003G023082F00LogP0 * (q11EdgeS003G023082F00LogY ^ 2)) = q11EdgeS003G023082F00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G023082F00LogY ^ 2) 0 q11EdgeS003G023082F00LogP0 q11EdgeS003G023082F00LogP1 q11EdgeS003G023082F00LogP0_exact hBridge19
theorem q11EdgeS003G023082F00LogP2_exact : (q11EdgeS003G023082F00LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G023082F00LogP2 := by
  have hBridge1 : q11EdgeS003G023082F00LogP2 = N3.frac (80278546355938955078027990919283774276321) (1553075055629261967462467964968585730267325350625) := rfl
  have hBridge2 : q11EdgeS003G023082F00LogP1 = N3.frac (283334689644489093361) (1246224319947762039927025) := rfl
  have hBridge3 : q11EdgeS003G023082F00LogY = N3.frac (16832548519) (1116344176295) := rfl
  have hInt4 : (1116344176295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1116344176295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1246224319947762039927025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (16832548519 : Int) * (16832548519 : Int) * (1246224319947762039927025 : Int) = (283334689644489093361 : Int) * 1116344176295 * 1116344176295 := rfl
  have hBridge8 : (q11EdgeS003G023082F00LogY * q11EdgeS003G023082F00LogY) = N3.frac (283334689644489093361) (1246224319947762039927025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G023082F00LogY ^ 2) = (q11EdgeS003G023082F00LogY * q11EdgeS003G023082F00LogY) := pow_two q11EdgeS003G023082F00LogY
  have hBridge10 : (q11EdgeS003G023082F00LogY ^ 2) = N3.frac (283334689644489093361) (1246224319947762039927025) := hBridge9.trans hBridge8
  have hInt11 : (1246224319947762039927025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1246224319947762039927025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1553075055629261967462467964968585730267325350625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (283334689644489093361 : Int) * (283334689644489093361 : Int) * (1553075055629261967462467964968585730267325350625 : Int) = (80278546355938955078027990919283774276321 : Int) * 1246224319947762039927025 * 1246224319947762039927025 := rfl
  have hBridge15 : (q11EdgeS003G023082F00LogP1 * (q11EdgeS003G023082F00LogY ^ 2)) = N3.frac (80278546355938955078027990919283774276321) (1553075055629261967462467964968585730267325350625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1553075055629261967462467964968585730267325350625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1553075055629261967462467964968585730267325350625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (80278546355938955078027990919283774276321 : Int) * 1553075055629261967462467964968585730267325350625 = (80278546355938955078027990919283774276321 : Int) * 1553075055629261967462467964968585730267325350625 := rfl
  have hBridge19 : (q11EdgeS003G023082F00LogP1 * (q11EdgeS003G023082F00LogY ^ 2)) = q11EdgeS003G023082F00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G023082F00LogY ^ 2) 1 q11EdgeS003G023082F00LogP1 q11EdgeS003G023082F00LogP2 q11EdgeS003G023082F00LogP1_exact hBridge19
theorem q11EdgeS003G023082F00LogP3_exact : (q11EdgeS003G023082F00LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G023082F00LogP3 := by
  have hBridge1 : q11EdgeS003G023082F00LogP3 = N3.frac (22745697016870694697296139096510059166677151213993295180604881) (1935479905029409694756481451494388477933216970923544325360807207538140625) := rfl
  have hBridge2 : q11EdgeS003G023082F00LogP2 = N3.frac (80278546355938955078027990919283774276321) (1553075055629261967462467964968585730267325350625) := rfl
  have hBridge3 : q11EdgeS003G023082F00LogY = N3.frac (16832548519) (1116344176295) := rfl
  have hInt4 : (1116344176295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1116344176295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1246224319947762039927025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (16832548519 : Int) * (16832548519 : Int) * (1246224319947762039927025 : Int) = (283334689644489093361 : Int) * 1116344176295 * 1116344176295 := rfl
  have hBridge8 : (q11EdgeS003G023082F00LogY * q11EdgeS003G023082F00LogY) = N3.frac (283334689644489093361) (1246224319947762039927025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G023082F00LogY ^ 2) = (q11EdgeS003G023082F00LogY * q11EdgeS003G023082F00LogY) := pow_two q11EdgeS003G023082F00LogY
  have hBridge10 : (q11EdgeS003G023082F00LogY ^ 2) = N3.frac (283334689644489093361) (1246224319947762039927025) := hBridge9.trans hBridge8
  have hInt11 : (1553075055629261967462467964968585730267325350625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1246224319947762039927025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1935479905029409694756481451494388477933216970923544325360807207538140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (80278546355938955078027990919283774276321 : Int) * (283334689644489093361 : Int) * (1935479905029409694756481451494388477933216970923544325360807207538140625 : Int) = (22745697016870694697296139096510059166677151213993295180604881 : Int) * 1553075055629261967462467964968585730267325350625 * 1246224319947762039927025 := rfl
  have hBridge15 : (q11EdgeS003G023082F00LogP2 * (q11EdgeS003G023082F00LogY ^ 2)) = N3.frac (22745697016870694697296139096510059166677151213993295180604881) (1935479905029409694756481451494388477933216970923544325360807207538140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1935479905029409694756481451494388477933216970923544325360807207538140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1935479905029409694756481451494388477933216970923544325360807207538140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (22745697016870694697296139096510059166677151213993295180604881 : Int) * 1935479905029409694756481451494388477933216970923544325360807207538140625 = (22745697016870694697296139096510059166677151213993295180604881 : Int) * 1935479905029409694756481451494388477933216970923544325360807207538140625 := rfl
  have hBridge19 : (q11EdgeS003G023082F00LogP2 * (q11EdgeS003G023082F00LogY ^ 2)) = q11EdgeS003G023082F00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G023082F00LogY ^ 2) 2 q11EdgeS003G023082F00LogP2 q11EdgeS003G023082F00LogP3 q11EdgeS003G023082F00LogP2_exact hBridge19
theorem q11EdgeS003G023082F00LogP4_exact : (q11EdgeS003G023082F00LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G023082F00LogP4 := by
  have hBridge1 : q11EdgeS003G023082F00LogP4 = N3.frac (6444645005022639683539347058641037623797583514170987106982722097297899507261295041) (2412042128417835154848331913953384804449398285544114528887028936885747694836706005586779187890625) := rfl
  have hBridge2 : q11EdgeS003G023082F00LogP3 = N3.frac (22745697016870694697296139096510059166677151213993295180604881) (1935479905029409694756481451494388477933216970923544325360807207538140625) := rfl
  have hBridge3 : q11EdgeS003G023082F00LogY = N3.frac (16832548519) (1116344176295) := rfl
  have hInt4 : (1116344176295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1116344176295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1246224319947762039927025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (16832548519 : Int) * (16832548519 : Int) * (1246224319947762039927025 : Int) = (283334689644489093361 : Int) * 1116344176295 * 1116344176295 := rfl
  have hBridge8 : (q11EdgeS003G023082F00LogY * q11EdgeS003G023082F00LogY) = N3.frac (283334689644489093361) (1246224319947762039927025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G023082F00LogY ^ 2) = (q11EdgeS003G023082F00LogY * q11EdgeS003G023082F00LogY) := pow_two q11EdgeS003G023082F00LogY
  have hBridge10 : (q11EdgeS003G023082F00LogY ^ 2) = N3.frac (283334689644489093361) (1246224319947762039927025) := hBridge9.trans hBridge8
  have hInt11 : (1935479905029409694756481451494388477933216970923544325360807207538140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1246224319947762039927025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2412042128417835154848331913953384804449398285544114528887028936885747694836706005586779187890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (22745697016870694697296139096510059166677151213993295180604881 : Int) * (283334689644489093361 : Int) * (2412042128417835154848331913953384804449398285544114528887028936885747694836706005586779187890625 : Int) = (6444645005022639683539347058641037623797583514170987106982722097297899507261295041 : Int) * 1935479905029409694756481451494388477933216970923544325360807207538140625 * 1246224319947762039927025 := rfl
  have hBridge15 : (q11EdgeS003G023082F00LogP3 * (q11EdgeS003G023082F00LogY ^ 2)) = N3.frac (6444645005022639683539347058641037623797583514170987106982722097297899507261295041) (2412042128417835154848331913953384804449398285544114528887028936885747694836706005586779187890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2412042128417835154848331913953384804449398285544114528887028936885747694836706005586779187890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2412042128417835154848331913953384804449398285544114528887028936885747694836706005586779187890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6444645005022639683539347058641037623797583514170987106982722097297899507261295041 : Int) * 2412042128417835154848331913953384804449398285544114528887028936885747694836706005586779187890625 = (6444645005022639683539347058641037623797583514170987106982722097297899507261295041 : Int) * 2412042128417835154848331913953384804449398285544114528887028936885747694836706005586779187890625 := rfl
  have hBridge19 : (q11EdgeS003G023082F00LogP3 * (q11EdgeS003G023082F00LogY ^ 2)) = q11EdgeS003G023082F00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G023082F00LogY ^ 2) 3 q11EdgeS003G023082F00LogP3 q11EdgeS003G023082F00LogP4 q11EdgeS003G023082F00LogP3_exact hBridge19
theorem q11EdgeS003G023082F00LogP5_exact : (q11EdgeS003G023082F00LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G023082F00LogP5 := by
  have hBridge1 : q11EdgeS003G023082F00LogP5 = N3.frac (1825991492366996469015217659046376899169471762848758121610699069921042974022475953543497926100815322801) (3005945561172869131324332632174003000610406974111196212995341120807762618820030303530090601536835806496441835638681640625) := rfl
  have hBridge2 : q11EdgeS003G023082F00LogP4 = N3.frac (6444645005022639683539347058641037623797583514170987106982722097297899507261295041) (2412042128417835154848331913953384804449398285544114528887028936885747694836706005586779187890625) := rfl
  have hBridge3 : q11EdgeS003G023082F00LogY = N3.frac (16832548519) (1116344176295) := rfl
  have hInt4 : (1116344176295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1116344176295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1246224319947762039927025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (16832548519 : Int) * (16832548519 : Int) * (1246224319947762039927025 : Int) = (283334689644489093361 : Int) * 1116344176295 * 1116344176295 := rfl
  have hBridge8 : (q11EdgeS003G023082F00LogY * q11EdgeS003G023082F00LogY) = N3.frac (283334689644489093361) (1246224319947762039927025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G023082F00LogY ^ 2) = (q11EdgeS003G023082F00LogY * q11EdgeS003G023082F00LogY) := pow_two q11EdgeS003G023082F00LogY
  have hBridge10 : (q11EdgeS003G023082F00LogY ^ 2) = N3.frac (283334689644489093361) (1246224319947762039927025) := hBridge9.trans hBridge8
  have hInt11 : (2412042128417835154848331913953384804449398285544114528887028936885747694836706005586779187890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1246224319947762039927025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3005945561172869131324332632174003000610406974111196212995341120807762618820030303530090601536835806496441835638681640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6444645005022639683539347058641037623797583514170987106982722097297899507261295041 : Int) * (283334689644489093361 : Int) * (3005945561172869131324332632174003000610406974111196212995341120807762618820030303530090601536835806496441835638681640625 : Int) = (1825991492366996469015217659046376899169471762848758121610699069921042974022475953543497926100815322801 : Int) * 2412042128417835154848331913953384804449398285544114528887028936885747694836706005586779187890625 * 1246224319947762039927025 := rfl
  have hBridge15 : (q11EdgeS003G023082F00LogP4 * (q11EdgeS003G023082F00LogY ^ 2)) = N3.frac (1825991492366996469015217659046376899169471762848758121610699069921042974022475953543497926100815322801) (3005945561172869131324332632174003000610406974111196212995341120807762618820030303530090601536835806496441835638681640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3005945561172869131324332632174003000610406974111196212995341120807762618820030303530090601536835806496441835638681640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3005945561172869131324332632174003000610406974111196212995341120807762618820030303530090601536835806496441835638681640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1825991492366996469015217659046376899169471762848758121610699069921042974022475953543497926100815322801 : Int) * 3005945561172869131324332632174003000610406974111196212995341120807762618820030303530090601536835806496441835638681640625 = (1825991492366996469015217659046376899169471762848758121610699069921042974022475953543497926100815322801 : Int) * 3005945561172869131324332632174003000610406974111196212995341120807762618820030303530090601536835806496441835638681640625 := rfl
  have hBridge19 : (q11EdgeS003G023082F00LogP4 * (q11EdgeS003G023082F00LogY ^ 2)) = q11EdgeS003G023082F00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G023082F00LogY ^ 2) 4 q11EdgeS003G023082F00LogP4 q11EdgeS003G023082F00LogP5 q11EdgeS003G023082F00LogP4_exact hBridge19
theorem q11EdgeS003G023082F00LogP6_exact : (q11EdgeS003G023082F00LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G023082F00LogP6 := by
  have hBridge1 : q11EdgeS003G023082F00LogP6 = N3.frac (517366732783280419813029737887519192893842907818662006750478124410332790171112235490490035399592425801554189163913041024161) (3746082462772652771427572365890911651189070560616318820859807999184325167061965377733818292135649714863114280004888331552877131048564082275390625) := rfl
  have hBridge2 : q11EdgeS003G023082F00LogP5 = N3.frac (1825991492366996469015217659046376899169471762848758121610699069921042974022475953543497926100815322801) (3005945561172869131324332632174003000610406974111196212995341120807762618820030303530090601536835806496441835638681640625) := rfl
  have hBridge3 : q11EdgeS003G023082F00LogY = N3.frac (16832548519) (1116344176295) := rfl
  have hInt4 : (1116344176295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1116344176295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1246224319947762039927025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (16832548519 : Int) * (16832548519 : Int) * (1246224319947762039927025 : Int) = (283334689644489093361 : Int) * 1116344176295 * 1116344176295 := rfl
  have hBridge8 : (q11EdgeS003G023082F00LogY * q11EdgeS003G023082F00LogY) = N3.frac (283334689644489093361) (1246224319947762039927025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G023082F00LogY ^ 2) = (q11EdgeS003G023082F00LogY * q11EdgeS003G023082F00LogY) := pow_two q11EdgeS003G023082F00LogY
  have hBridge10 : (q11EdgeS003G023082F00LogY ^ 2) = N3.frac (283334689644489093361) (1246224319947762039927025) := hBridge9.trans hBridge8
  have hInt11 : (3005945561172869131324332632174003000610406974111196212995341120807762618820030303530090601536835806496441835638681640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1246224319947762039927025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3746082462772652771427572365890911651189070560616318820859807999184325167061965377733818292135649714863114280004888331552877131048564082275390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1825991492366996469015217659046376899169471762848758121610699069921042974022475953543497926100815322801 : Int) * (283334689644489093361 : Int) * (3746082462772652771427572365890911651189070560616318820859807999184325167061965377733818292135649714863114280004888331552877131048564082275390625 : Int) = (517366732783280419813029737887519192893842907818662006750478124410332790171112235490490035399592425801554189163913041024161 : Int) * 3005945561172869131324332632174003000610406974111196212995341120807762618820030303530090601536835806496441835638681640625 * 1246224319947762039927025 := rfl
  have hBridge15 : (q11EdgeS003G023082F00LogP5 * (q11EdgeS003G023082F00LogY ^ 2)) = N3.frac (517366732783280419813029737887519192893842907818662006750478124410332790171112235490490035399592425801554189163913041024161) (3746082462772652771427572365890911651189070560616318820859807999184325167061965377733818292135649714863114280004888331552877131048564082275390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3746082462772652771427572365890911651189070560616318820859807999184325167061965377733818292135649714863114280004888331552877131048564082275390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3746082462772652771427572365890911651189070560616318820859807999184325167061965377733818292135649714863114280004888331552877131048564082275390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (517366732783280419813029737887519192893842907818662006750478124410332790171112235490490035399592425801554189163913041024161 : Int) * 3746082462772652771427572365890911651189070560616318820859807999184325167061965377733818292135649714863114280004888331552877131048564082275390625 = (517366732783280419813029737887519192893842907818662006750478124410332790171112235490490035399592425801554189163913041024161 : Int) * 3746082462772652771427572365890911651189070560616318820859807999184325167061965377733818292135649714863114280004888331552877131048564082275390625 := rfl
  have hBridge19 : (q11EdgeS003G023082F00LogP5 * (q11EdgeS003G023082F00LogY ^ 2)) = q11EdgeS003G023082F00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G023082F00LogY ^ 2) 5 q11EdgeS003G023082F00LogP5 q11EdgeS003G023082F00LogP6 q11EdgeS003G023082F00LogP5_exact hBridge19
def q11EdgeS003G023082F00LogPositive : QI := ⟨((2319530152859 : Rat) / 1099511627776), ((2319530152861 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G023082F00LogPositive_exact : logPos q11EdgeS003G023082F00LogArgument q11EdgeS003G023082F00LogK = q11EdgeS003G023082F00LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G023082F00LogArgument q11EdgeS003G023082F00LogK q11EdgeS003G023082F00LogDown q11EdgeS003G023082F00LogUp q11EdgeS003G023082F00LogY q11EdgeS003G023082F00LogH0 q11EdgeS003G023082F00LogP6 q11EdgeS003G023082F00LogPositive
    q11EdgeS003G023082F00LogDown_exact q11EdgeS003G023082F00LogUp_exact q11EdgeS003G023082F00LogY_exact q11EdgeS003G023082F00LogH0_exact q11EdgeS003G023082F00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G023082F00LogDown = N3.frac (566588362407) (549755813888) := rfl
  have hBridge5 : q11EdgeS003G023082F00LogUp = N3.frac (1133176724815) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G023082F00LogY = N3.frac (16832548519) (1116344176295) := rfl
  have hBridge7 : q11EdgeS003G023082F00LogH0 = N3.frac (2083278164344636264167933415668302778638489162166218562093577674434475891235140296232800609431121613758390165465687239219388) (2083120273892798308007762514096584079423012033059058975605771396719779494842281000346352786865027213902034192097606376953125) := rfl
  have hBridge8 : q11EdgeS003G023082F00LogP6 = N3.frac (517366732783280419813029737887519192893842907818662006750478124410332790171112235490490035399592425801554189163913041024161) (3746082462772652771427572365890911651189070560616318820859807999184325167061965377733818292135649714863114280004888331552877131048564082275390625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (566588362407 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 566588362406 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G023082F00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (1116344176295 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1116344176294 rfl
  have hInt15 : (0 : Int) * 1116344176295 ≤ (16832548519 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16832548519 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS003G023082F00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (1116344176295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2083120273892798308007762514096584079423012033059058975605771396719779494842281000346352786865027213902034192097606376953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2325479186282270720285495346265129480216693226913188501210451368519213905103737384270577811560316500446225133002128189120875599951171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16832548519 : Int) * (2083278164344636264167933415668302778638489162166218562093577674434475891235140296232800609431121613758390165465687239219388 : Int) * (2325479186282270720285495346265129480216693226913188501210451368519213905103737384270577811560316500446225133002128189120875599951171875 : Int) = (35066880779904345754013640383198101331814885583018533089198560423213501325551265874110649177502123552177680403533618683839508195486372 : Int) * 1116344176295 * 2083120273892798308007762514096584079423012033059058975605771396719779494842281000346352786865027213902034192097606376953125 := rfl
  have hBridge21 : (q11EdgeS003G023082F00LogY * q11EdgeS003G023082F00LogH0) = N3.frac (35066880779904345754013640383198101331814885583018533089198560423213501325551265874110649177502123552177680403533618683839508195486372) (2325479186282270720285495346265129480216693226913188501210451368519213905103737384270577811560316500446225133002128189120875599951171875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (2325479186282270720285495346265129480216693226913188501210451368519213905103737384270577811560316500446225133002128189120875599951171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2325479186282270720285495346265129480216693226913188501210451368519213905103737384270577811560316500446225133002128189120875599951171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (35066880779904345754013640383198101331814885583018533089198560423213501325551265874110649177502123552177680403533618683839508195486372 : Int) * (2325479186282270720285495346265129480216693226913188501210451368519213905103737384270577811560316500446225133002128189120875599951171875 : Int) = (70133761559808691508027280766396202663629771166037066178397120846427002651102531748221298355004247104355360807067237367679016390972744 : Int) * 1 * 2325479186282270720285495346265129480216693226913188501210451368519213905103737384270577811560316500446225133002128189120875599951171875 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS003G023082F00LogY * q11EdgeS003G023082F00LogH0)) = N3.frac (70133761559808691508027280766396202663629771166037066178397120846427002651102531748221298355004247104355360807067237367679016390972744) (2325479186282270720285495346265129480216693226913188501210451368519213905103737384270577811560316500446225133002128189120875599951171875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (1116344176295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (3746082462772652771427572365890911651189070560616318820859807999184325167061965377733818292135649714863114280004888331552877131048564082275390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (4181917341237082059971362184051994121073281332297858301607848024521277510499228004830067915099375557343514929590509053060853479097752040070243556614990234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (16832548519 : Int) * (517366732783280419813029737887519192893842907818662006750478124410332790171112235490490035399592425801554189163913041024161 : Int) * (4181917341237082059971362184051994121073281332297858301607848024521277510499228004830067915099375557343514929590509053060853479097752040070243556614990234375 : Int) = (8708600631691075578485511971381519378929330762221672682289328555585044955491893016088227283949667060129568354709270306936027483767559 : Int) * 1116344176295 * 3746082462772652771427572365890911651189070560616318820859807999184325167061965377733818292135649714863114280004888331552877131048564082275390625 := rfl
  have hBridge31 : (q11EdgeS003G023082F00LogY * q11EdgeS003G023082F00LogP6) = N3.frac (8708600631691075578485511971381519378929330762221672682289328555585044955491893016088227283949667060129568354709270306936027483767559) (4181917341237082059971362184051994121073281332297858301607848024521277510499228004830067915099375557343514929590509053060853479097752040070243556614990234375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (1116344176295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1116344176295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1246224319947762039927025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (16832548519 : Int) * (16832548519 : Int) * (1246224319947762039927025 : Int) = (283334689644489093361 : Int) * 1116344176295 * 1116344176295 := rfl
  have hBridge36 : (q11EdgeS003G023082F00LogY * q11EdgeS003G023082F00LogY) = N3.frac (283334689644489093361) (1246224319947762039927025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS003G023082F00LogY ^ 2) = (q11EdgeS003G023082F00LogY * q11EdgeS003G023082F00LogY) := pow_two q11EdgeS003G023082F00LogY
  have hBridge38 : (q11EdgeS003G023082F00LogY ^ 2) = N3.frac (283334689644489093361) (1246224319947762039927025) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1246224319947762039927025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1246224319947762039927025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 1246224319947762039927025 - (283334689644489093361 : Int) * 1) * (1246224319947762039927025 : Int) = (1245940985258117550833664 : Int) * 1 * 1246224319947762039927025 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS003G023082F00LogY ^ 2)) = N3.frac (1245940985258117550833664) (1246224319947762039927025) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (4181917341237082059971362184051994121073281332297858301607848024521277510499228004830067915099375557343514929590509053060853479097752040070243556614990234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1246224319947762039927025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4180966563569665023588760692710161317177732809232504788624269973058293628658129054164384351385768155847879126638962245536025009100335203768021811200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1245940985258117550833664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (8708600631691075578485511971381519378929330762221672682289328555585044955491893016088227283949667060129568354709270306936027483767559 : Int) * 1246224319947762039927025 * (4180966563569665023588760692710161317177732809232504788624269973058293628658129054164384351385768155847879126638962245536025009100335203768021811200000000000 : Int) = (8708600631691075578485511971381519378929330762221672682289328555585044955491893016088227283949667060129568354709270306936027483767559 : Int) * 4181917341237082059971362184051994121073281332297858301607848024521277510499228004830067915099375557343514929590509053060853479097752040070243556614990234375 * (1245940985258117550833664 : Int) := rfl
  have hBridge49 : ((q11EdgeS003G023082F00LogY * q11EdgeS003G023082F00LogP6) / ((1 : Rat) - (q11EdgeS003G023082F00LogY ^ 2))) = N3.frac (8708600631691075578485511971381519378929330762221672682289328555585044955491893016088227283949667060129568354709270306936027483767559) (4180966563569665023588760692710161317177732809232504788624269973058293628658129054164384351385768155847879126638962245536025009100335203768021811200000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (4180966563569665023588760692710161317177732809232504788624269973058293628658129054164384351385768155847879126638962245536025009100335203768021811200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (2090483281784832511794380346355080658588866404616252394312134986529146814329064527082192175692884077923939563319481122768012504550167601884010905600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (8708600631691075578485511971381519378929330762221672682289328555585044955491893016088227283949667060129568354709270306936027483767559 : Int) * (2090483281784832511794380346355080658588866404616252394312134986529146814329064527082192175692884077923939563319481122768012504550167601884010905600000000000 : Int) = (8708600631691075578485511971381519378929330762221672682289328555585044955491893016088227283949667060129568354709270306936027483767559 : Int) * 1 * 4180966563569665023588760692710161317177732809232504788624269973058293628658129054164384351385768155847879126638962245536025009100335203768021811200000000000 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS003G023082F00LogY * q11EdgeS003G023082F00LogP6) / ((1 : Rat) - (q11EdgeS003G023082F00LogY ^ 2)))) = N3.frac (8708600631691075578485511971381519378929330762221672682289328555585044955491893016088227283949667060129568354709270306936027483767559) (2090483281784832511794380346355080658588866404616252394312134986529146814329064527082192175692884077923939563319481122768012504550167601884010905600000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge60 : (q11EdgeS003G023082F00LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS003G023082F00LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS003G023082F00LogK : Rat) = N3.frac (3) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (3 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS003G023082F00LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1133176724815 : Int) * 549755813888 - (566588362407 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge70 : (q11EdgeS003G023082F00LogUp - q11EdgeS003G023082F00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1133176724814 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (566588362407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 549755813888 * (1133176724814 : Int) = (1 : Int) * 1099511627776 * (566588362407 : Int) := rfl
  have hBridge76 : ((q11EdgeS003G023082F00LogUp - q11EdgeS003G023082F00LogDown) / q11EdgeS003G023082F00LogDown) = N3.frac (1) (1133176724814) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (2325479186282270720285495346265129480216693226913188501210451368519213905103737384270577811560316500446225133002128189120875599951171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (2090483281784832511794380346355080658588866404616252394312134986529146814329064527082192175692884077923939563319481122768012504550167601884010905600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (482901638092296310224501860008023632134028139466354303086103181888232914110013905755986392585056222000430039126800139359410888551088716035206519193600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((70133761559808691508027280766396202663629771166037066178397120846427002651102531748221298355004247104355360807067237367679016390972744 : Int) * 2090483281784832511794380346355080658588866404616252394312134986529146814329064527082192175692884077923939563319481122768012504550167601884010905600000000000 - (8708600631691075578485511971381519378929330762221672682289328555585044955491893016088227283949667060129568354709270306936027483767559 : Int) * 2325479186282270720285495346265129480216693226913188501210451368519213905103737384270577811560316500446225133002128189120875599951171875) * (482901638092296310224501860008023632134028139466354303086103181888232914110013905755986392585056222000430039126800139359410888551088716035206519193600000000000 : Int) = (14563754662947655378938427600372312643027180832670166755462246449440617778975928044076064438313566494870917454161542527910164461789459498167318830754766636207 : Int) * 2325479186282270720285495346265129480216693226913188501210451368519213905103737384270577811560316500446225133002128189120875599951171875 * 2090483281784832511794380346355080658588866404616252394312134986529146814329064527082192175692884077923939563319481122768012504550167601884010905600000000000 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS003G023082F00LogY * q11EdgeS003G023082F00LogH0)) - ((2 : Rat) * ((q11EdgeS003G023082F00LogY * q11EdgeS003G023082F00LogP6) / ((1 : Rat) - (q11EdgeS003G023082F00LogY ^ 2))))) = N3.frac (14563754662947655378938427600372312643027180832670166755462246449440617778975928044076064438313566494870917454161542527910164461789459498167318830754766636207) (482901638092296310224501860008023632134028139466354303086103181888232914110013905755986392585056222000430039126800139359410888551088716035206519193600000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS003G023082F00LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (482901638092296310224501860008023632134028139466354303086103181888232914110013905755986392585056222000430039126800139359410888551088716035206519193600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (4715836309495081154536150976640855782558868549476116241075226385627274551855604548398304615088439667972949600847657610931746958506725742531313664000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((14563754662947655378938427600372312643027180832670166755462246449440617778975928044076064438313566494870917454161542527910164461789459498167318830754766636207 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 482901638092296310224501860008023632134028139466354303086103181888232914110013905755986392585056222000430039126800139359410888551088716035206519193600000000000) * (4715836309495081154536150976640855782558868549476116241075226385627274551855604548398304615088439667972949600847657610931746958506725742531313664000000000000000000000 : Int) = (9948530092356547639914017130922262996238853261345023912643292657241212002931400408777394900044461830529979109700884789916120289408260725866940225179558597131588906039 : Int) * 482901638092296310224501860008023632134028139466354303086103181888232914110013905755986392585056222000430039126800139359410888551088716035206519193600000000000 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS003G023082F00LogY * q11EdgeS003G023082F00LogH0)) - ((2 : Rat) * ((q11EdgeS003G023082F00LogY * q11EdgeS003G023082F00LogP6) / ((1 : Rat) - (q11EdgeS003G023082F00LogY ^ 2))))) + ((q11EdgeS003G023082F00LogK : Rat) * L2.lo)) = N3.frac (9948530092356547639914017130922262996238853261345023912643292657241212002931400408777394900044461830529979109700884789916120289408260725866940225179558597131588906039) (4715836309495081154536150976640855782558868549476116241075226385627274551855604548398304615088439667972949600847657610931746958506725742531313664000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (2325479186282270720285495346265129480216693226913188501210451368519213905103737384270577811560316500446225133002128189120875599951171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (2090483281784832511794380346355080658588866404616252394312134986529146814329064527082192175692884077923939563319481122768012504550167601884010905600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (96580327618459262044900372001604726426805627893270860617220636377646582822002781151197278517011244400086007825360027871882177710217743207041303838720000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((70133761559808691508027280766396202663629771166037066178397120846427002651102531748221298355004247104355360807067237367679016390972744 : Int) * 2090483281784832511794380346355080658588866404616252394312134986529146814329064527082192175692884077923939563319481122768012504550167601884010905600000000000 + (8708600631691075578485511971381519378929330762221672682289328555585044955491893016088227283949667060129568354709270306936027483767559 : Int) * 2325479186282270720285495346265129480216693226913188501210451368519213905103737384270577811560316500446225133002128189120875599951171875) * (96580327618459262044900372001604726426805627893270860617220636377646582822002781151197278517011244400086007825360027871882177710217743207041303838720000000000 : Int) = (2912750932589531075788490194772830783988888227840189003483062360050552838351029142773748945816600749888870043033345454818388864473867036209824655090453449693 : Int) * 2325479186282270720285495346265129480216693226913188501210451368519213905103737384270577811560316500446225133002128189120875599951171875 * 2090483281784832511794380346355080658588866404616252394312134986529146814329064527082192175692884077923939563319481122768012504550167601884010905600000000000 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS003G023082F00LogY * q11EdgeS003G023082F00LogH0)) + ((2 : Rat) * ((q11EdgeS003G023082F00LogY * q11EdgeS003G023082F00LogP6) / ((1 : Rat) - (q11EdgeS003G023082F00LogY ^ 2))))) = N3.frac (2912750932589531075788490194772830783988888227840189003483062360050552838351029142773748945816600749888870043033345454818388864473867036209824655090453449693) (96580327618459262044900372001604726426805627893270860617220636377646582822002781151197278517011244400086007825360027871882177710217743207041303838720000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (96580327618459262044900372001604726426805627893270860617220636377646582822002781151197278517011244400086007825360027871882177710217743207041303838720000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1133176724814 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (96580327618459262044900372001604726426805627893270860617220636377646582822002781151197278517011244400086007825360027871882177710217743207041303838720000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((2912750932589531075788490194772830783988888227840189003483062360050552838351029142773748945816600749888870043033345454818388864473867036209824655090453449693 : Int) * 1133176724814 + (1 : Int) * 96580327618459262044900372001604726426805627893270860617220636377646582822002781151197278517011244400086007825360027871882177710217743207041303838720000000000) * (96580327618459262044900372001604726426805627893270860617220636377646582822002781151197278517011244400086007825360027871882177710217743207041303838720000000000 : Int) = (2912750932674760789304104441755184416376036403735537708787440827410827142702504066891500408667286330822628422560391482363113266570284006387315107570453449693 : Int) * 96580327618459262044900372001604726426805627893270860617220636377646582822002781151197278517011244400086007825360027871882177710217743207041303838720000000000 * 1133176724814 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS003G023082F00LogY * q11EdgeS003G023082F00LogH0)) + ((2 : Rat) * ((q11EdgeS003G023082F00LogY * q11EdgeS003G023082F00LogP6) / ((1 : Rat) - (q11EdgeS003G023082F00LogY ^ 2))))) + ((q11EdgeS003G023082F00LogUp - q11EdgeS003G023082F00LogDown) / q11EdgeS003G023082F00LogDown)) = N3.frac (2912750932674760789304104441755184416376036403735537708787440827410827142702504066891500408667286330822628422560391482363113266570284006387315107570453449693) (96580327618459262044900372001604726426805627893270860617220636377646582822002781151197278517011244400086007825360027871882177710217743207041303838720000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS003G023082F00LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (96580327618459262044900372001604726426805627893270860617220636377646582822002781151197278517011244400086007825360027871882177710217743207041303838720000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (4715836309495081154536150976640855782558868549476116241075226385627274551855604548398304615088439667972949600847657610931746958506725742531313664000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((2912750932674760789304104441755184416376036403735537708787440827410827142702504066891500408667286330822628422560391482363113266570284006387315107570453449693 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 96580327618459262044900372001604726426805627893270860617220636377646582822002781151197278517011244400086007825360027871882177710217743207041303838720000000000) * (4715836309495081154536150976640855782558868549476116241075226385627274551855604548398304615088439667972949600847657610931746958506725742531313664000000000000000000000 : Int) = (9948530092360709247033458532510939738128760553982051184956545021557741112734084997020032950311580061745898873728185410520677828357893157037325863585327803775764878281 : Int) * 96580327618459262044900372001604726426805627893270860617220636377646582822002781151197278517011244400086007825360027871882177710217743207041303838720000000000 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS003G023082F00LogY * q11EdgeS003G023082F00LogH0)) + ((2 : Rat) * ((q11EdgeS003G023082F00LogY * q11EdgeS003G023082F00LogP6) / ((1 : Rat) - (q11EdgeS003G023082F00LogY ^ 2))))) + ((q11EdgeS003G023082F00LogUp - q11EdgeS003G023082F00LogDown) / q11EdgeS003G023082F00LogDown)) + ((q11EdgeS003G023082F00LogK : Rat) * L2.hi)) = N3.frac (9948530092360709247033458532510939738128760553982051184956545021557741112734084997020032950311580061745898873728185410520677828357893157037325863585327803775764878281) (4715836309495081154536150976640855782558868549476116241075226385627274551855604548398304615088439667972949600847657610931746958506725742531313664000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (4715836309495081154536150976640855782558868549476116241075226385627274551855604548398304615088439667972949600847657610931746958506725742531313664000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (2319530152859 : Int) * 4715836309495081154536150976640855782558868549476116241075226385627274551855604548398304615088439667972949600847657610931746958506725742531313664000000000000000000000 ≤ (9948530092356547639914017130922262996238853261345023912643292657241212002931400408777394900044461830529979109700884789916120289408260725866940225179558597131588906039 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4319287843703608210220339448806082344650072317198783639571220949022206875890097128113421202822989343224813571503437828883070565722495119673089637328322548204006539264 rfl
  have hInt114 : (9948530092356547639914017130922262996238853261345023912643292657241212002931400408777394900044461830529979109700884789916120289408260725866940225179558597131588906039 : Int) * 1099511627776 < ((2319530152859 : Int)+1) * 4715836309495081154536150976640855782558868549476116241075226385627274551855604548398304615088439667972949600847657610931746958506725742531313664000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 396548465791472944315811527834773437908796232277332601504005436605067675965507420284883412265450324748136029344219782048676392784230622858224026671677451795993460735 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS003G023082F00LogY * q11EdgeS003G023082F00LogH0)) - ((2 : Rat) * ((q11EdgeS003G023082F00LogY * q11EdgeS003G023082F00LogP6) / ((1 : Rat) - (q11EdgeS003G023082F00LogY ^ 2))))) + ((q11EdgeS003G023082F00LogK : Rat) * L2.lo))) = N3.frac (2319530152859) 1099511627776 := root129_rdn_cert (2319530152859 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (4715836309495081154536150976640855782558868549476116241075226385627274551855604548398304615088439667972949600847657610931746958506725742531313664000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((2319530152861 : Int)-1) * 4715836309495081154536150976640855782558868549476116241075226385627274551855604548398304615088439667972949600847657610931746958506725742531313664000000000000000000000 < (9948530092360709247033458532510939738128760553982051184956545021557741112734084997020032950311580061745898873728185410520677828357893157037325863585327803775764878281 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4179186952269732972297065357409400475162239478571991464843493785032902117405766477309194600596425145918978634867845072714199280246763466322017960042360218192818733055 rfl
  have hInt118 : (9948530092360709247033458532510939738128760553982051184956545021557741112734084997020032950311580061745898873728185410520677828357893157037325863585327803775764878281 : Int) * 1099511627776 ≤ (2319530152861 : Int) * 4715836309495081154536150976640855782558868549476116241075226385627274551855604548398304615088439667972949600847657610931746958506725742531313664000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 536649357225348182239085619231455307396629070904124776231732600594372434449838071089110014492014522053970965979812538217547678259962276209295703957639781807181266944 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS003G023082F00LogY * q11EdgeS003G023082F00LogH0)) + ((2 : Rat) * ((q11EdgeS003G023082F00LogY * q11EdgeS003G023082F00LogP6) / ((1 : Rat) - (q11EdgeS003G023082F00LogY ^ 2))))) + ((q11EdgeS003G023082F00LogUp - q11EdgeS003G023082F00LogDown) / q11EdgeS003G023082F00LogDown)) + ((q11EdgeS003G023082F00LogK : Rat) * L2.hi))) = N3.frac (2319530152861) 1099511627776 := root129_rup_cert (2319530152861 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS003G023082F00LogPositive.lo = N3.frac (2319530152859) (1099511627776) := rfl
  have hBridge121 : q11EdgeS003G023082F00LogPositive.hi = N3.frac (2319530152861) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (2319530152859 : Int) * 1099511627776 = (2319530152859 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS003G023082F00LogY * q11EdgeS003G023082F00LogH0)) - ((2 : Rat) * ((q11EdgeS003G023082F00LogY * q11EdgeS003G023082F00LogP6) / ((1 : Rat) - (q11EdgeS003G023082F00LogY ^ 2))))) + ((q11EdgeS003G023082F00LogK : Rat) * L2.lo))) = q11EdgeS003G023082F00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (2319530152861 : Int) * 1099511627776 = (2319530152861 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS003G023082F00LogY * q11EdgeS003G023082F00LogH0)) + ((2 : Rat) * ((q11EdgeS003G023082F00LogY * q11EdgeS003G023082F00LogP6) / ((1 : Rat) - (q11EdgeS003G023082F00LogY ^ 2))))) + ((q11EdgeS003G023082F00LogUp - q11EdgeS003G023082F00LogDown) / q11EdgeS003G023082F00LogDown)) + ((q11EdgeS003G023082F00LogK : Rat) * L2.hi))) = q11EdgeS003G023082F00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS003G023082F00LogValue : QI := ⟨((2319530152859 : Rat) / 1099511627776), ((2319530152861 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G023082F00LogValue_exact : logI q11EdgeS003G023082F00LogArgument = q11EdgeS003G023082F00LogValue := by
  refine q11LogI082_exact q11EdgeS003G023082F00LogArgument q11EdgeS003G023082F00LogK q11EdgeS003G023082F00LogPositive q11EdgeS003G023082F00LogValue q11EdgeS003G023082F00LogK_exact q11EdgeS003G023082F00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G023082F00LogArgument = N3.frac (215099519124880750871497548000786181058303161) (26088651622897043640572477753245104025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (26088651622897043640572477753245104025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26088651622897043640572477753245104024999999 rfl
  have hInt7 : (0 : Int) * 26088651622897043640572477753245104025000000 < (215099519124880750871497548000786181058303161 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 215099519124880750871497548000786181058303160 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G023082F00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G023082F00LogPositive.lo = N3.frac (2319530152859) (1099511627776) := rfl
  have hBridge10 : q11EdgeS003G023082F00LogPositive.hi = N3.frac (2319530152861) (1099511627776) := rfl
  have hBridge11 : q11EdgeS003G023082F00LogValue.lo = N3.frac (2319530152859) (1099511627776) := rfl
  have hBridge12 : q11EdgeS003G023082F00LogValue.hi = N3.frac (2319530152861) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2319530152859 : Int) * 1099511627776 = (2319530152859 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS003G023082F00LogPositive.lo = q11EdgeS003G023082F00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2319530152861 : Int) * 1099511627776 = (2319530152861 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS003G023082F00LogPositive.hi = q11EdgeS003G023082F00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G023082F00AtanMagnitude : Rat := ((14569675252004053246869 : Rat) / 1680500573050000000000)
def q11EdgeS003G023082F00AtanReduced : Rat := ((1680500573050000000000 : Rat) / 14569675252004053246869)
def q11EdgeS003G023082F00AtanRatio : Rat := ((1680500573050000000000 : Rat) / 14569675252004053246869)
def q11EdgeS003G023082F00AtanDown : Rat := ((126820254301 : Rat) / 1099511627776)
def q11EdgeS003G023082F00AtanUp : Rat := ((63410127151 : Rat) / 549755813888)
def q11EdgeS003G023082F00AtanIndex : Nat := 0
theorem q11EdgeS003G023082F00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G023082F00AtanArgument = q11EdgeS003G023082F00AtanMagnitude := by
  have hBridge1 : q11EdgeS003G023082F00AtanArgument = N3.frac (14569675252004053246869) (1680500573050000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1680500573050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1680500573049999999999 rfl
  have hInt5 : (0 : Int) * 1680500573050000000000 ≤ (14569675252004053246869 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14569675252004053246869 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G023082F00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G023082F00AtanMagnitude = N3.frac (14569675252004053246869) (1680500573050000000000) := rfl
  have hInt8 : (1680500573050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1680500573050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (14569675252004053246869 : Int) * 1680500573050000000000 = (14569675252004053246869 : Int) * 1680500573050000000000 := rfl
  have hBridge11 : q11EdgeS003G023082F00AtanArgument = q11EdgeS003G023082F00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G023082F00AtanReduced_exact : q11AtanPArg082 q11EdgeS003G023082F00AtanMagnitude = q11EdgeS003G023082F00AtanReduced := by
  have hBridge1 : q11EdgeS003G023082F00AtanMagnitude = N3.frac (14569675252004053246869) (1680500573050000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1680500573050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1680500573049999999999 rfl
  have hInt5 : (1 : Int) * 1680500573050000000000 < (14569675252004053246869 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12889174678954053246868 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G023082F00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1680500573050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (14569675252004053246869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (14569675252004053246869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 1680500573050000000000 * (14569675252004053246869 : Int) = (1680500573050000000000 : Int) * 1 * (14569675252004053246869 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G023082F00AtanMagnitude) = N3.frac (1680500573050000000000) (14569675252004053246869) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G023082F00AtanReduced = N3.frac (1680500573050000000000) (14569675252004053246869) := rfl
  have hInt14 : (14569675252004053246869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (14569675252004053246869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1680500573050000000000 : Int) * 14569675252004053246869 = (1680500573050000000000 : Int) * 14569675252004053246869 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G023082F00AtanMagnitude) = q11EdgeS003G023082F00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G023082F00AtanIndex_exact : atIdx q11EdgeS003G023082F00AtanReduced = q11EdgeS003G023082F00AtanIndex := by
  have hBridge1 : q11EdgeS003G023082F00AtanReduced = N3.frac (1680500573050000000000) (14569675252004053246869) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (14569675252004053246869 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14569675252004053246868 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (1680500573050000000000 : Int) * 8 < (1 : Int) * 14569675252004053246869 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1125670667604053246868 rfl
  have hBridge13 : q11EdgeS003G023082F00AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS003G023082F00AtanIndex]
theorem q11EdgeS003G023082F00AtanRatio_exact : (q11EdgeS003G023082F00AtanReduced - (q11EdgeS003G023082F00AtanIndex : Rat) / 4) / (1 + q11EdgeS003G023082F00AtanReduced * ((q11EdgeS003G023082F00AtanIndex : Rat) / 4)) = q11EdgeS003G023082F00AtanRatio := by
  have hBridge1 : q11EdgeS003G023082F00AtanReduced = N3.frac (1680500573050000000000) (14569675252004053246869) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS003G023082F00AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS003G023082F00AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS003G023082F00AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G023082F00AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (14569675252004053246869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14569675252004053246869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1680500573050000000000 : Int) * 1 - (0 : Int) * 14569675252004053246869) * (14569675252004053246869 : Int) = (1680500573050000000000 : Int) * 14569675252004053246869 * 1 := rfl
  have hBridge16 : (q11EdgeS003G023082F00AtanReduced - ((q11EdgeS003G023082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (1680500573050000000000) (14569675252004053246869) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (14569675252004053246869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1680500573050000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 14569675252004053246869 * 1 := rfl
  have hBridge22 : (q11EdgeS003G023082F00AtanReduced * ((q11EdgeS003G023082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G023082F00AtanReduced * ((q11EdgeS003G023082F00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (14569675252004053246869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (14569675252004053246869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1680500573050000000000 : Int) * 1 * (14569675252004053246869 : Int) = (1680500573050000000000 : Int) * 14569675252004053246869 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G023082F00AtanReduced - ((q11EdgeS003G023082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G023082F00AtanReduced * ((q11EdgeS003G023082F00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (1680500573050000000000) (14569675252004053246869) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G023082F00AtanRatio = N3.frac (1680500573050000000000) (14569675252004053246869) := rfl
  have hInt35 : (14569675252004053246869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (14569675252004053246869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (1680500573050000000000 : Int) * 14569675252004053246869 = (1680500573050000000000 : Int) * 14569675252004053246869 := rfl
  have hBridge38 : ((q11EdgeS003G023082F00AtanReduced - ((q11EdgeS003G023082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G023082F00AtanReduced * ((q11EdgeS003G023082F00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G023082F00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G023082F00AtanDown_exact : rdn q11EdgeS003G023082F00AtanRatio = q11EdgeS003G023082F00AtanDown := by
  have hBridge1 : q11EdgeS003G023082F00AtanRatio = N3.frac (1680500573050000000000) (14569675252004053246869) := rfl
  have hInt2 : 0 < (14569675252004053246869 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (126820254301 : Int) * 14569675252004053246869 ≤ (1680500573050000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10566004386128687966431 rfl
  have hInt4 : (1680500573050000000000 : Int) * 1099511627776 < ((126820254301 : Int)+1) * 14569675252004053246869 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4003670865875365280437 rfl
  have hBridge5 : (rdn q11EdgeS003G023082F00AtanRatio) = N3.frac (126820254301) 1099511627776 := root129_rdn_cert (126820254301 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G023082F00AtanDown = N3.frac (126820254301) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (126820254301 : Int) * 1099511627776 = (126820254301 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G023082F00AtanRatio) = q11EdgeS003G023082F00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G023082F00AtanUp_exact : rup q11EdgeS003G023082F00AtanRatio = q11EdgeS003G023082F00AtanUp := by
  have hBridge1 : q11EdgeS003G023082F00AtanRatio = N3.frac (1680500573050000000000) (14569675252004053246869) := rfl
  have hInt2 : 0 < (14569675252004053246869 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((126820254302 : Int)-1) * 14569675252004053246869 < (1680500573050000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10566004386128687966430 rfl
  have hInt4 : (1680500573050000000000 : Int) * 1099511627776 ≤ (126820254302 : Int) * 14569675252004053246869 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4003670865875365280438 rfl
  have hBridge5 : (rup q11EdgeS003G023082F00AtanRatio) = N3.frac (126820254302) 1099511627776 := root129_rup_cert (126820254302 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G023082F00AtanUp = N3.frac (63410127151) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (126820254302 : Int) * 549755813888 = (63410127151 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G023082F00AtanRatio) = q11EdgeS003G023082F00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G023082F00AtanH0 : Rat := ((8908130840081700214501627726368944711657817664866626781218502588668990457396896599812028946607933014601160912854869207586253 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS003G023082F00AtanH1 : Rat := ((2447557358869278361948307432156604692065019407837595585248739296856944895498106527080715006458703387 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS003G023082F00AtanH2 : Rat := ((1212908690723767531733463858426509018450812023381300054798278110584976972093 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS003G023082F00AtanH3 : Rat := ((143207800682181732362466899365778212437790084455535 : Rat) / (693 * 2 ^ 160))
def q11EdgeS003G023082F00AtanH4 : Rat := ((13153433623652188140780527 : Rat) / (99 * 2 ^ 80))
def q11EdgeS003G023082F00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G023082F00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G023082F00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G023082F00AtanP1 : Rat := ((16083376900970308998601 : Rat) / (1 * 2 ^ 80))
def q11EdgeS003G023082F00AtanP2 : Rat := ((258675012538665300668864410986566075419957201 : Rat) / (1 * 2 ^ 160))
def q11EdgeS003G023082F00AtanP3 : Rat := ((4160367721522574545988661863578555429857220076656514212232588875801 : Rat) / (1 * 2 ^ 240))
def q11EdgeS003G023082F00AtanP4 : Rat := ((66912762111878650519164525221323920450284090272556540224533572113769500093476200671754401 : Rat) / (1 * 2 ^ 320))
def q11EdgeS003G023082F00AtanP5 : Rat := ((1076183172530310358561507639556190308814203157070713103629510688706504895777980069062896483683573036340124593001 : Rat) / (1 * 2 ^ 400))
def q11EdgeS003G023082F00AtanP6 : Rat := ((17308659578286938387168001854547111189388799722954269206545234713173010975362906776843629666406561389703152310839016352770373003391601 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS003G023082F00AtanH6_exact : hsum (-q11EdgeS003G023082F00AtanDown ^ 2) 6 0 = q11EdgeS003G023082F00AtanH6 := by
  have hBridge1 : q11EdgeS003G023082F00AtanDown = N3.frac (126820254301) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (126820254301 : Int) * (126820254301 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16083376900970308998601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G023082F00AtanDown * q11EdgeS003G023082F00AtanDown) = N3.frac (16083376900970308998601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G023082F00AtanDown ^ 2) = (q11EdgeS003G023082F00AtanDown * q11EdgeS003G023082F00AtanDown) := pow_two q11EdgeS003G023082F00AtanDown
  have hBridge8 : (q11EdgeS003G023082F00AtanDown ^ 2) = N3.frac (16083376900970308998601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G023082F00AtanDown ^ 2)) = N3.frac (-16083376900970308998601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (16083376900970308998601) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G023082F00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G023082F00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G023082F00AtanH5_exact : hsum (-q11EdgeS003G023082F00AtanDown ^ 2) 5 1 = q11EdgeS003G023082F00AtanH5 := by
  have hBridge1 : q11EdgeS003G023082F00AtanDown = N3.frac (126820254301) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (126820254301 : Int) * (126820254301 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16083376900970308998601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G023082F00AtanDown * q11EdgeS003G023082F00AtanDown) = N3.frac (16083376900970308998601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G023082F00AtanDown ^ 2) = (q11EdgeS003G023082F00AtanDown * q11EdgeS003G023082F00AtanDown) := pow_two q11EdgeS003G023082F00AtanDown
  have hBridge8 : (q11EdgeS003G023082F00AtanDown ^ 2) = N3.frac (16083376900970308998601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G023082F00AtanDown ^ 2)) = N3.frac (-16083376900970308998601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (16083376900970308998601) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G023082F00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G023082F00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-16083376900970308998601 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G023082F00AtanDown ^ 2)) * q11EdgeS003G023082F00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G023082F00AtanDown ^ 2)) * q11EdgeS003G023082F00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G023082F00AtanDown ^ 2)) * q11EdgeS003G023082F00AtanH6)) = q11EdgeS003G023082F00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G023082F00AtanDown ^ 2) 5 0 q11EdgeS003G023082F00AtanH6 q11EdgeS003G023082F00AtanH5 q11EdgeS003G023082F00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_87be9a8e3494295a : q11EdgeS003G023082F00AtanH4 = N3.frac (13153433623652188140780527) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G023082F00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G023082F00AtanH4_exact : hsum (-q11EdgeS003G023082F00AtanDown ^ 2) 4 2 = q11EdgeS003G023082F00AtanH4 := by
  have hBridge1 : q11EdgeS003G023082F00AtanDown = N3.frac (126820254301) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (126820254301 : Int) * (126820254301 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16083376900970308998601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G023082F00AtanDown * q11EdgeS003G023082F00AtanDown) = N3.frac (16083376900970308998601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G023082F00AtanDown ^ 2) = (q11EdgeS003G023082F00AtanDown * q11EdgeS003G023082F00AtanDown) := pow_two q11EdgeS003G023082F00AtanDown
  have hBridge8 : (q11EdgeS003G023082F00AtanDown ^ 2) = N3.frac (16083376900970308998601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G023082F00AtanDown ^ 2)) = N3.frac (-16083376900970308998601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (16083376900970308998601) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G023082F00AtanH4 = N3.frac (13153433623652188140780527) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_87be9a8e3494295a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G023082F00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-16083376900970308998601 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-16083376900970308998601 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G023082F00AtanDown ^ 2)) * q11EdgeS003G023082F00AtanH5) = N3.frac (-16083376900970308998601) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-16083376900970308998601 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13153433623652188140780527 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G023082F00AtanDown ^ 2)) * q11EdgeS003G023082F00AtanH5)) = N3.frac (13153433623652188140780527) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13153433623652188140780527 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13153433623652188140780527 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G023082F00AtanDown ^ 2)) * q11EdgeS003G023082F00AtanH5)) = q11EdgeS003G023082F00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G023082F00AtanDown ^ 2) 4 1 q11EdgeS003G023082F00AtanH5 q11EdgeS003G023082F00AtanH4 q11EdgeS003G023082F00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_4d1a087b66e06496 : q11EdgeS003G023082F00AtanH3 = N3.frac (143207800682181732362466899365778212437790084455535) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G023082F00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G023082F00AtanH3_exact : hsum (-q11EdgeS003G023082F00AtanDown ^ 2) 3 3 = q11EdgeS003G023082F00AtanH3 := by
  have hBridge1 : q11EdgeS003G023082F00AtanDown = N3.frac (126820254301) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (126820254301 : Int) * (126820254301 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16083376900970308998601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G023082F00AtanDown * q11EdgeS003G023082F00AtanDown) = N3.frac (16083376900970308998601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G023082F00AtanDown ^ 2) = (q11EdgeS003G023082F00AtanDown * q11EdgeS003G023082F00AtanDown) := pow_two q11EdgeS003G023082F00AtanDown
  have hBridge8 : (q11EdgeS003G023082F00AtanDown ^ 2) = N3.frac (16083376900970308998601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G023082F00AtanDown ^ 2)) = N3.frac (-16083376900970308998601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (16083376900970308998601) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G023082F00AtanH3 = N3.frac (143207800682181732362466899365778212437790084455535) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_4d1a087b66e06496
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G023082F00AtanH4 = N3.frac (13153433623652188140780527) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_87be9a8e3494295a
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-16083376900970308998601 : Int) * (13153433623652188140780527 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-211551630511093791385414153304829501163891042727 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G023082F00AtanDown ^ 2)) * q11EdgeS003G023082F00AtanH4) = N3.frac (-211551630511093791385414153304829501163891042727) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-211551630511093791385414153304829501163891042727 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (143207800682181732362466899365778212437790084455535 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G023082F00AtanDown ^ 2)) * q11EdgeS003G023082F00AtanH4)) = N3.frac (143207800682181732362466899365778212437790084455535) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (143207800682181732362466899365778212437790084455535 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (143207800682181732362466899365778212437790084455535 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G023082F00AtanDown ^ 2)) * q11EdgeS003G023082F00AtanH4)) = q11EdgeS003G023082F00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G023082F00AtanDown ^ 2) 3 2 q11EdgeS003G023082F00AtanH4 q11EdgeS003G023082F00AtanH3 q11EdgeS003G023082F00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_551b5d27dd6a2caf : q11EdgeS003G023082F00AtanH2 = N3.frac (1212908690723767531733463858426509018450812023381300054798278110584976972093) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G023082F00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G023082F00AtanH2_exact : hsum (-q11EdgeS003G023082F00AtanDown ^ 2) 2 4 = q11EdgeS003G023082F00AtanH2 := by
  have hBridge1 : q11EdgeS003G023082F00AtanDown = N3.frac (126820254301) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (126820254301 : Int) * (126820254301 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16083376900970308998601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G023082F00AtanDown * q11EdgeS003G023082F00AtanDown) = N3.frac (16083376900970308998601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G023082F00AtanDown ^ 2) = (q11EdgeS003G023082F00AtanDown * q11EdgeS003G023082F00AtanDown) := pow_two q11EdgeS003G023082F00AtanDown
  have hBridge8 : (q11EdgeS003G023082F00AtanDown ^ 2) = N3.frac (16083376900970308998601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G023082F00AtanDown ^ 2)) = N3.frac (-16083376900970308998601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (16083376900970308998601) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G023082F00AtanH2 = N3.frac (1212908690723767531733463858426509018450812023381300054798278110584976972093) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_551b5d27dd6a2caf
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G023082F00AtanH3 = N3.frac (143207800682181732362466899365778212437790084455535) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_4d1a087b66e06496
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-16083376900970308998601 : Int) * (143207800682181732362466899365778212437790084455535 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-2303265033530561733552261917666702603526863430700776635998997382161706535 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G023082F00AtanDown ^ 2)) * q11EdgeS003G023082F00AtanH3) = N3.frac (-2303265033530561733552261917666702603526863430700776635998997382161706535) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-2303265033530561733552261917666702603526863430700776635998997382161706535 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1212908690723767531733463858426509018450812023381300054798278110584976972093 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G023082F00AtanDown ^ 2)) * q11EdgeS003G023082F00AtanH3)) = N3.frac (1212908690723767531733463858426509018450812023381300054798278110584976972093) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1212908690723767531733463858426509018450812023381300054798278110584976972093 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1212908690723767531733463858426509018450812023381300054798278110584976972093 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G023082F00AtanDown ^ 2)) * q11EdgeS003G023082F00AtanH3)) = q11EdgeS003G023082F00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G023082F00AtanDown ^ 2) 2 3 q11EdgeS003G023082F00AtanH3 q11EdgeS003G023082F00AtanH2 q11EdgeS003G023082F00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_da4edd98ca831c96 : q11EdgeS003G023082F00AtanH1 = N3.frac (2447557358869278361948307432156604692065019407837595585248739296856944895498106527080715006458703387) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G023082F00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G023082F00AtanH1_exact : hsum (-q11EdgeS003G023082F00AtanDown ^ 2) 1 5 = q11EdgeS003G023082F00AtanH1 := by
  have hBridge1 : q11EdgeS003G023082F00AtanDown = N3.frac (126820254301) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (126820254301 : Int) * (126820254301 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16083376900970308998601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G023082F00AtanDown * q11EdgeS003G023082F00AtanDown) = N3.frac (16083376900970308998601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G023082F00AtanDown ^ 2) = (q11EdgeS003G023082F00AtanDown * q11EdgeS003G023082F00AtanDown) := pow_two q11EdgeS003G023082F00AtanDown
  have hBridge8 : (q11EdgeS003G023082F00AtanDown ^ 2) = N3.frac (16083376900970308998601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G023082F00AtanDown ^ 2)) = N3.frac (-16083376900970308998601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (16083376900970308998601) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G023082F00AtanH1 = N3.frac (2447557358869278361948307432156604692065019407837595585248739296856944895498106527080715006458703387) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_da4edd98ca831c96
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G023082F00AtanH2 = N3.frac (1212908690723767531733463858426509018450812023381300054798278110584976972093) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_551b5d27dd6a2caf
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-16083376900970308998601 : Int) * (1212908690723767531733463858426509018450812023381300054798278110584976972093 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-19507667619372783217942638469228000301104315484338364040093760177718887778533308195806203953041893 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G023082F00AtanDown ^ 2)) * q11EdgeS003G023082F00AtanH2) = N3.frac (-19507667619372783217942638469228000301104315484338364040093760177718887778533308195806203953041893) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-19507667619372783217942638469228000301104315484338364040093760177718887778533308195806203953041893 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2447557358869278361948307432156604692065019407837595585248739296856944895498106527080715006458703387 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G023082F00AtanDown ^ 2)) * q11EdgeS003G023082F00AtanH2)) = N3.frac (2447557358869278361948307432156604692065019407837595585248739296856944895498106527080715006458703387) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2447557358869278361948307432156604692065019407837595585248739296856944895498106527080715006458703387 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2447557358869278361948307432156604692065019407837595585248739296856944895498106527080715006458703387 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G023082F00AtanDown ^ 2)) * q11EdgeS003G023082F00AtanH2)) = q11EdgeS003G023082F00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G023082F00AtanDown ^ 2) 1 4 q11EdgeS003G023082F00AtanH2 q11EdgeS003G023082F00AtanH1 q11EdgeS003G023082F00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_da6ccf0e4cce3f3d : q11EdgeS003G023082F00AtanH0 = N3.frac (8908130840081700214501627726368944711657817664866626781218502588668990457396896599812028946607933014601160912854869207586253) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G023082F00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G023082F00AtanH0_exact : hsum (-q11EdgeS003G023082F00AtanDown ^ 2) 0 6 = q11EdgeS003G023082F00AtanH0 := by
  have hBridge1 : q11EdgeS003G023082F00AtanDown = N3.frac (126820254301) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (126820254301 : Int) * (126820254301 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16083376900970308998601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G023082F00AtanDown * q11EdgeS003G023082F00AtanDown) = N3.frac (16083376900970308998601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G023082F00AtanDown ^ 2) = (q11EdgeS003G023082F00AtanDown * q11EdgeS003G023082F00AtanDown) := pow_two q11EdgeS003G023082F00AtanDown
  have hBridge8 : (q11EdgeS003G023082F00AtanDown ^ 2) = N3.frac (16083376900970308998601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G023082F00AtanDown ^ 2)) = N3.frac (-16083376900970308998601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (16083376900970308998601) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G023082F00AtanH0 = N3.frac (8908130840081700214501627726368944711657817664866626781218502588668990457396896599812028946607933014601160912854869207586253) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_da6ccf0e4cce3f3d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G023082F00AtanH1 = N3.frac (2447557358869278361948307432156604692065019407837595585248739296856944895498106527080715006458703387) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_da4edd98ca831c96
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-16083376900970308998601 : Int) * (2447557358869278361948307432156604692065019407837595585248739296856944895498106527080715006458703387 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-39364987489438048656132204621491432894612907286632690739732081744353552891458139579692202507744571324243578030700856961587 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G023082F00AtanDown ^ 2)) * q11EdgeS003G023082F00AtanH1) = N3.frac (-39364987489438048656132204621491432894612907286632690739732081744353552891458139579692202507744571324243578030700856961587) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-39364987489438048656132204621491432894612907286632690739732081744353552891458139579692202507744571324243578030700856961587 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8908130840081700214501627726368944711657817664866626781218502588668990457396896599812028946607933014601160912854869207586253 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G023082F00AtanDown ^ 2)) * q11EdgeS003G023082F00AtanH1)) = N3.frac (8908130840081700214501627726368944711657817664866626781218502588668990457396896599812028946607933014601160912854869207586253) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8908130840081700214501627726368944711657817664866626781218502588668990457396896599812028946607933014601160912854869207586253 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8908130840081700214501627726368944711657817664866626781218502588668990457396896599812028946607933014601160912854869207586253 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G023082F00AtanDown ^ 2)) * q11EdgeS003G023082F00AtanH1)) = q11EdgeS003G023082F00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G023082F00AtanDown ^ 2) 0 5 q11EdgeS003G023082F00AtanH1 q11EdgeS003G023082F00AtanH0 q11EdgeS003G023082F00AtanH1_exact hBridge33
theorem q11EdgeS003G023082F00AtanP0_exact : (q11EdgeS003G023082F00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G023082F00AtanP0 := by
  have hBridge1 : q11EdgeS003G023082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G023082F00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_2233c2034aeef835 : q11EdgeS003G023082F00AtanP1 = N3.frac (16083376900970308998601) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G023082F00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G023082F00AtanP1_exact : (q11EdgeS003G023082F00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G023082F00AtanP1 := by
  have hBridge1 : q11EdgeS003G023082F00AtanP1 = N3.frac (16083376900970308998601) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_2233c2034aeef835
  have hBridge2 : q11EdgeS003G023082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G023082F00AtanDown = N3.frac (126820254301) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (126820254301 : Int) * (126820254301 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16083376900970308998601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G023082F00AtanDown * q11EdgeS003G023082F00AtanDown) = N3.frac (16083376900970308998601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G023082F00AtanDown ^ 2) = (q11EdgeS003G023082F00AtanDown * q11EdgeS003G023082F00AtanDown) := pow_two q11EdgeS003G023082F00AtanDown
  have hBridge10 : (q11EdgeS003G023082F00AtanDown ^ 2) = N3.frac (16083376900970308998601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (16083376900970308998601 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16083376900970308998601 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G023082F00AtanP0 * (q11EdgeS003G023082F00AtanDown ^ 2)) = N3.frac (16083376900970308998601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (16083376900970308998601 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (16083376900970308998601 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G023082F00AtanP0 * (q11EdgeS003G023082F00AtanDown ^ 2)) = q11EdgeS003G023082F00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G023082F00AtanDown ^ 2) 0 q11EdgeS003G023082F00AtanP0 q11EdgeS003G023082F00AtanP1 q11EdgeS003G023082F00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_98ffe0f08a0adcba : q11EdgeS003G023082F00AtanP2 = N3.frac (258675012538665300668864410986566075419957201) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G023082F00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G023082F00AtanP2_exact : (q11EdgeS003G023082F00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G023082F00AtanP2 := by
  have hBridge1 : q11EdgeS003G023082F00AtanP2 = N3.frac (258675012538665300668864410986566075419957201) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_98ffe0f08a0adcba
  have hBridge2 : q11EdgeS003G023082F00AtanP1 = N3.frac (16083376900970308998601) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_2233c2034aeef835
  have hBridge3 : q11EdgeS003G023082F00AtanDown = N3.frac (126820254301) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (126820254301 : Int) * (126820254301 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16083376900970308998601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G023082F00AtanDown * q11EdgeS003G023082F00AtanDown) = N3.frac (16083376900970308998601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G023082F00AtanDown ^ 2) = (q11EdgeS003G023082F00AtanDown * q11EdgeS003G023082F00AtanDown) := pow_two q11EdgeS003G023082F00AtanDown
  have hBridge10 : (q11EdgeS003G023082F00AtanDown ^ 2) = N3.frac (16083376900970308998601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (16083376900970308998601 : Int) * (16083376900970308998601 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (258675012538665300668864410986566075419957201 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G023082F00AtanP1 * (q11EdgeS003G023082F00AtanDown ^ 2)) = N3.frac (258675012538665300668864410986566075419957201) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (258675012538665300668864410986566075419957201 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (258675012538665300668864410986566075419957201 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G023082F00AtanP1 * (q11EdgeS003G023082F00AtanDown ^ 2)) = q11EdgeS003G023082F00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G023082F00AtanDown ^ 2) 1 q11EdgeS003G023082F00AtanP1 q11EdgeS003G023082F00AtanP2 q11EdgeS003G023082F00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_5fccd01d22389148 : q11EdgeS003G023082F00AtanP3 = N3.frac (4160367721522574545988661863578555429857220076656514212232588875801) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G023082F00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G023082F00AtanP3_exact : (q11EdgeS003G023082F00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G023082F00AtanP3 := by
  have hBridge1 : q11EdgeS003G023082F00AtanP3 = N3.frac (4160367721522574545988661863578555429857220076656514212232588875801) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_5fccd01d22389148
  have hBridge2 : q11EdgeS003G023082F00AtanP2 = N3.frac (258675012538665300668864410986566075419957201) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_98ffe0f08a0adcba
  have hBridge3 : q11EdgeS003G023082F00AtanDown = N3.frac (126820254301) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (126820254301 : Int) * (126820254301 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16083376900970308998601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G023082F00AtanDown * q11EdgeS003G023082F00AtanDown) = N3.frac (16083376900970308998601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G023082F00AtanDown ^ 2) = (q11EdgeS003G023082F00AtanDown * q11EdgeS003G023082F00AtanDown) := pow_two q11EdgeS003G023082F00AtanDown
  have hBridge10 : (q11EdgeS003G023082F00AtanDown ^ 2) = N3.frac (16083376900970308998601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (258675012538665300668864410986566075419957201 : Int) * (16083376900970308998601 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (4160367721522574545988661863578555429857220076656514212232588875801 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G023082F00AtanP2 * (q11EdgeS003G023082F00AtanDown ^ 2)) = N3.frac (4160367721522574545988661863578555429857220076656514212232588875801) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4160367721522574545988661863578555429857220076656514212232588875801 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (4160367721522574545988661863578555429857220076656514212232588875801 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G023082F00AtanP2 * (q11EdgeS003G023082F00AtanDown ^ 2)) = q11EdgeS003G023082F00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G023082F00AtanDown ^ 2) 2 q11EdgeS003G023082F00AtanP2 q11EdgeS003G023082F00AtanP3 q11EdgeS003G023082F00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_363c6507dad00cd4 : q11EdgeS003G023082F00AtanP4 = N3.frac (66912762111878650519164525221323920450284090272556540224533572113769500093476200671754401) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G023082F00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G023082F00AtanP4_exact : (q11EdgeS003G023082F00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G023082F00AtanP4 := by
  have hBridge1 : q11EdgeS003G023082F00AtanP4 = N3.frac (66912762111878650519164525221323920450284090272556540224533572113769500093476200671754401) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_363c6507dad00cd4
  have hBridge2 : q11EdgeS003G023082F00AtanP3 = N3.frac (4160367721522574545988661863578555429857220076656514212232588875801) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_5fccd01d22389148
  have hBridge3 : q11EdgeS003G023082F00AtanDown = N3.frac (126820254301) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (126820254301 : Int) * (126820254301 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16083376900970308998601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G023082F00AtanDown * q11EdgeS003G023082F00AtanDown) = N3.frac (16083376900970308998601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G023082F00AtanDown ^ 2) = (q11EdgeS003G023082F00AtanDown * q11EdgeS003G023082F00AtanDown) := pow_two q11EdgeS003G023082F00AtanDown
  have hBridge10 : (q11EdgeS003G023082F00AtanDown ^ 2) = N3.frac (16083376900970308998601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4160367721522574545988661863578555429857220076656514212232588875801 : Int) * (16083376900970308998601 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (66912762111878650519164525221323920450284090272556540224533572113769500093476200671754401 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G023082F00AtanP3 * (q11EdgeS003G023082F00AtanDown ^ 2)) = N3.frac (66912762111878650519164525221323920450284090272556540224533572113769500093476200671754401) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (66912762111878650519164525221323920450284090272556540224533572113769500093476200671754401 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (66912762111878650519164525221323920450284090272556540224533572113769500093476200671754401 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G023082F00AtanP3 * (q11EdgeS003G023082F00AtanDown ^ 2)) = q11EdgeS003G023082F00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G023082F00AtanDown ^ 2) 3 q11EdgeS003G023082F00AtanP3 q11EdgeS003G023082F00AtanP4 q11EdgeS003G023082F00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_89190a15837bd37d : q11EdgeS003G023082F00AtanP5 = N3.frac (1076183172530310358561507639556190308814203157070713103629510688706504895777980069062896483683573036340124593001) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G023082F00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G023082F00AtanP5_exact : (q11EdgeS003G023082F00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G023082F00AtanP5 := by
  have hBridge1 : q11EdgeS003G023082F00AtanP5 = N3.frac (1076183172530310358561507639556190308814203157070713103629510688706504895777980069062896483683573036340124593001) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_89190a15837bd37d
  have hBridge2 : q11EdgeS003G023082F00AtanP4 = N3.frac (66912762111878650519164525221323920450284090272556540224533572113769500093476200671754401) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_363c6507dad00cd4
  have hBridge3 : q11EdgeS003G023082F00AtanDown = N3.frac (126820254301) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (126820254301 : Int) * (126820254301 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16083376900970308998601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G023082F00AtanDown * q11EdgeS003G023082F00AtanDown) = N3.frac (16083376900970308998601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G023082F00AtanDown ^ 2) = (q11EdgeS003G023082F00AtanDown * q11EdgeS003G023082F00AtanDown) := pow_two q11EdgeS003G023082F00AtanDown
  have hBridge10 : (q11EdgeS003G023082F00AtanDown ^ 2) = N3.frac (16083376900970308998601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (66912762111878650519164525221323920450284090272556540224533572113769500093476200671754401 : Int) * (16083376900970308998601 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (1076183172530310358561507639556190308814203157070713103629510688706504895777980069062896483683573036340124593001 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G023082F00AtanP4 * (q11EdgeS003G023082F00AtanDown ^ 2)) = N3.frac (1076183172530310358561507639556190308814203157070713103629510688706504895777980069062896483683573036340124593001) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1076183172530310358561507639556190308814203157070713103629510688706504895777980069062896483683573036340124593001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (1076183172530310358561507639556190308814203157070713103629510688706504895777980069062896483683573036340124593001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G023082F00AtanP4 * (q11EdgeS003G023082F00AtanDown ^ 2)) = q11EdgeS003G023082F00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G023082F00AtanDown ^ 2) 4 q11EdgeS003G023082F00AtanP4 q11EdgeS003G023082F00AtanP5 q11EdgeS003G023082F00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_02ef0771eada8bcb : q11EdgeS003G023082F00AtanP6 = N3.frac (17308659578286938387168001854547111189388799722954269206545234713173010975362906776843629666406561389703152310839016352770373003391601) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS003G023082F00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G023082F00AtanP6_exact : (q11EdgeS003G023082F00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G023082F00AtanP6 := by
  have hBridge1 : q11EdgeS003G023082F00AtanP6 = N3.frac (17308659578286938387168001854547111189388799722954269206545234713173010975362906776843629666406561389703152310839016352770373003391601) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_02ef0771eada8bcb
  have hBridge2 : q11EdgeS003G023082F00AtanP5 = N3.frac (1076183172530310358561507639556190308814203157070713103629510688706504895777980069062896483683573036340124593001) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_89190a15837bd37d
  have hBridge3 : q11EdgeS003G023082F00AtanDown = N3.frac (126820254301) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (126820254301 : Int) * (126820254301 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16083376900970308998601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G023082F00AtanDown * q11EdgeS003G023082F00AtanDown) = N3.frac (16083376900970308998601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G023082F00AtanDown ^ 2) = (q11EdgeS003G023082F00AtanDown * q11EdgeS003G023082F00AtanDown) := pow_two q11EdgeS003G023082F00AtanDown
  have hBridge10 : (q11EdgeS003G023082F00AtanDown ^ 2) = N3.frac (16083376900970308998601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1076183172530310358561507639556190308814203157070713103629510688706504895777980069062896483683573036340124593001 : Int) * (16083376900970308998601 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (17308659578286938387168001854547111189388799722954269206545234713173010975362906776843629666406561389703152310839016352770373003391601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G023082F00AtanP5 * (q11EdgeS003G023082F00AtanDown ^ 2)) = N3.frac (17308659578286938387168001854547111189388799722954269206545234713173010975362906776843629666406561389703152310839016352770373003391601) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (17308659578286938387168001854547111189388799722954269206545234713173010975362906776843629666406561389703152310839016352770373003391601 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (17308659578286938387168001854547111189388799722954269206545234713173010975362906776843629666406561389703152310839016352770373003391601 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G023082F00AtanP5 * (q11EdgeS003G023082F00AtanDown ^ 2)) = q11EdgeS003G023082F00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G023082F00AtanDown ^ 2) 5 q11EdgeS003G023082F00AtanP5 q11EdgeS003G023082F00AtanP6 q11EdgeS003G023082F00AtanP5_exact hBridge19
def q11EdgeS003G023082F00AtanSeries : QI := ⟨((1365761481036688182663309508262696889148022587467482405664902657691920526448983151460947490124292881326057707310402829599131894733712621276083697412812040757623 : Rat) / (3465 * 2 ^ 520)), ((1365761481048675192471896081143153895702909575677037209488054451657388276353215174916133542461901197898616587531411557119391125849586893209884033126163809640073 : Rat) / (3465 * 2 ^ 520))⟩
def q11EdgeS003G023082F00AtanShifted : QI := ⟨((1365761481036688182663309508262696889148022587467482405664902657691920526448983151460947490124292881326057707310402829599131894733712621276083697412812040757623 : Rat) / (3465 * 2 ^ 520)), ((1365761481048675192471896081143153895702909575677037209488054451657388276353215174916133542461901197898616587531411557119391125849586893209884033126163809640073 : Rat) / (3465 * 2 ^ 520))⟩
def q11EdgeS003G023082F00AtanPositive : QI := ⟨((330278982116976756736019877601718726348282073005108986634903958450001371028712316552598630245133701063365820014758326927611894552163946892675986682337763729654516707098370139 : Rat) / (66089630126953125 * 2 ^ 520)), ((330278982117205390804853283718420585120768143712079151364360827141502208984437253289094236098477483719540871763191222160818644666858598970666459570033063151145689927161995173 : Rat) / (66089630126953125 * 2 ^ 520))⟩
def q11EdgeS003G023082F00AtanValue : QI := ⟨((1600846524383 : Rat) / 1099511627776), ((1600846524385 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_2de210276dba2226 : q11EdgeS003G023082F00AtanSeries.lo = N3.frac (1365761481036688182663309508262696889148022587467482405664902657691920526448983151460947490124292881326057707310402829599131894733712621276083697412812040757623) (((3465 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G023082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b40fd05c5be9083b : q11EdgeS003G023082F00AtanSeries.hi = N3.frac (1365761481048675192471896081143153895702909575677037209488054451657388276353215174916133542461901197898616587531411557119391125849586893209884033126163809640073) (((3465 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G023082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G023082F00AtanSeries_exact : atser q11EdgeS003G023082F00AtanRatio = q11EdgeS003G023082F00AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G023082F00AtanRatio q11EdgeS003G023082F00AtanDown q11EdgeS003G023082F00AtanUp q11EdgeS003G023082F00AtanH0 q11EdgeS003G023082F00AtanP6 q11EdgeS003G023082F00AtanSeries
    q11EdgeS003G023082F00AtanDown_exact q11EdgeS003G023082F00AtanUp_exact q11EdgeS003G023082F00AtanH0_exact q11EdgeS003G023082F00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G023082F00AtanDown = N3.frac (126820254301) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G023082F00AtanUp = N3.frac (63410127151) (549755813888) := rfl
  have hBridge6 : q11EdgeS003G023082F00AtanH0 = N3.frac (8908130840081700214501627726368944711657817664866626781218502588668990457396896599812028946607933014601160912854869207586253) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_da6ccf0e4cce3f3d
  have hBridge7 : q11EdgeS003G023082F00AtanP6 = N3.frac (17308659578286938387168001854547111189388799722954269206545234713173010975362906776843629666406561389703152310839016352770373003391601) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_02ef0771eada8bcb
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (126820254301 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 126820254301 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS003G023082F00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (126820254301 : Int) * (8908130840081700214501627726368944711657817664866626781218502588668990457396896599812028946607933014601160912854869207586253 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (1129731418485741984819542676236542011681453555553075601642187588941428170920016733276363739807591216255692773058075812812182963851724153 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G023082F00AtanDown * q11EdgeS003G023082F00AtanH0) = N3.frac (1129731418485741984819542676236542011681453555553075601642187588941428170920016733276363739807591216255692773058075812812182963851724153) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (126820254301 : Int) * (17308659578286938387168001854547111189388799722954269206545234713173010975362906776843629666406561389703152310839016352770373003391601 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (2195088609327788944207364790403704254223210153626218767767680159984334046505387883201865372405547912297121738961939852531036230148747974307525901 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS003G023082F00AtanDown * q11EdgeS003G023082F00AtanP6) = N3.frac (2195088609327788944207364790403704254223210153626218767767680159984334046505387883201865372405547912297121738961939852531036230148747974307525901) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (2195088609327788944207364790403704254223210153626218767767680159984334046505387883201865372405547912297121738961939852531036230148747974307525901 : Int) * 1 * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (168852969948291457246720368492592634940246934894324520597513858460333388192722144861681951723503685561317056843226142502387402319134459562117377 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS003G023082F00AtanDown * q11EdgeS003G023082F00AtanP6) / (13 : Rat)) = N3.frac (168852969948291457246720368492592634940246934894324520597513858460333388192722144861681951723503685561317056843226142502387402319134459562117377) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt31 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : ((1129731418485741984819542676236542011681453555553075601642187588941428170920016733276363739807591216255692773058075812812182963851724153 : Int) * ((1 * 2 ^ 520 : Nat) : Int) - (168852969948291457246720368492592634940246934894324520597513858460333388192722144861681951723503685561317056843226142502387402319134459562117377 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((3465 * 2 ^ 520 : Nat) : Int) : Int) = (1365761481036688182663309508262696889148022587467482405664902657691920526448983151460947490124292881326057707310402829599131894733712621276083697412812040757623 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((1 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS003G023082F00AtanDown * q11EdgeS003G023082F00AtanH0) - ((q11EdgeS003G023082F00AtanDown * q11EdgeS003G023082F00AtanP6) / (13 : Rat))) = N3.frac (1365761481036688182663309508262696889148022587467482405664902657691920526448983151460947490124292881326057707310402829599131894733712621276083697412812040757623) (((3465 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt36 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt37 : ((1129731418485741984819542676236542011681453555553075601642187588941428170920016733276363739807591216255692773058075812812182963851724153 : Int) * ((1 * 2 ^ 520 : Nat) : Int) + (168852969948291457246720368492592634940246934894324520597513858460333388192722144861681951723503685561317056843226142502387402319134459562117377 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((3465 * 2 ^ 520 : Nat) : Int) : Int) = (1365761481037858333745051168061416661301676254427618316923720326619661297488113261841123054588184337251501587851342756803055451901254165974155299217577514180233 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((1 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS003G023082F00AtanDown * q11EdgeS003G023082F00AtanH0) + ((q11EdgeS003G023082F00AtanDown * q11EdgeS003G023082F00AtanP6) / (13 : Rat))) = N3.frac (1365761481037858333745051168061416661301676254427618316923720326619661297488113261841123054588184337251501587851342756803055451901254165974155299217577514180233) (((3465 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((63410127151 : Int) * 1099511627776 - (126820254301 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS003G023082F00AtanUp - q11EdgeS003G023082F00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt47 : ((1365761481037858333745051168061416661301676254427618316923720326619661297488113261841123054588184337251501587851342756803055451901254165974155299217577514180233 : Int) * 1099511627776 + (1 : Int) * ((3465 * 2 ^ 520 : Nat) : Int)) * (((3465 * 2 ^ 520 : Nat) : Int) : Int) = (1365761481048675192471896081143153895702909575677037209488054451657388276353215174916133542461901197898616587531411557119391125849586893209884033126163809640073 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS003G023082F00AtanDown * q11EdgeS003G023082F00AtanH0) + ((q11EdgeS003G023082F00AtanDown * q11EdgeS003G023082F00AtanP6) / (13 : Rat))) + (q11EdgeS003G023082F00AtanUp - q11EdgeS003G023082F00AtanDown)) = N3.frac (1365761481048675192471896081143153895702909575677037209488054451657388276353215174916133542461901197898616587531411557119391125849586893209884033126163809640073) (((3465 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS003G023082F00AtanSeries.lo = N3.frac (1365761481036688182663309508262696889148022587467482405664902657691920526448983151460947490124292881326057707310402829599131894733712621276083697412812040757623) (((3465 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2de210276dba2226
  have hBridge52 : q11EdgeS003G023082F00AtanSeries.hi = N3.frac (1365761481048675192471896081143153895702909575677037209488054451657388276353215174916133542461901197898616587531411557119391125849586893209884033126163809640073) (((3465 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b40fd05c5be9083b
  have hInt53 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt54 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt55 : (1365761481036688182663309508262696889148022587467482405664902657691920526448983151460947490124292881326057707310402829599131894733712621276083697412812040757623 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) = (1365761481036688182663309508262696889148022587467482405664902657691920526448983151460947490124292881326057707310402829599131894733712621276083697412812040757623 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS003G023082F00AtanDown * q11EdgeS003G023082F00AtanH0) - ((q11EdgeS003G023082F00AtanDown * q11EdgeS003G023082F00AtanP6) / (13 : Rat))) = q11EdgeS003G023082F00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt58 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt59 : (1365761481048675192471896081143153895702909575677037209488054451657388276353215174916133542461901197898616587531411557119391125849586893209884033126163809640073 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) = (1365761481048675192471896081143153895702909575677037209488054451657388276353215174916133542461901197898616587531411557119391125849586893209884033126163809640073 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS003G023082F00AtanDown * q11EdgeS003G023082F00AtanH0) + ((q11EdgeS003G023082F00AtanDown * q11EdgeS003G023082F00AtanP6) / (13 : Rat))) + (q11EdgeS003G023082F00AtanUp - q11EdgeS003G023082F00AtanDown)) = q11EdgeS003G023082F00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_7920fd6ad400762f : q11EdgeS003G023082F00AtanShifted.lo = N3.frac (1365761481036688182663309508262696889148022587467482405664902657691920526448983151460947490124292881326057707310402829599131894733712621276083697412812040757623) (((3465 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G023082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1f74b725123d294f : q11EdgeS003G023082F00AtanShifted.hi = N3.frac (1365761481048675192471896081143153895702909575677037209488054451657388276353215174916133542461901197898616587531411557119391125849586893209884033126163809640073) (((3465 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G023082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G023082F00AtanShifted_exact : atanS q11EdgeS003G023082F00AtanReduced = q11EdgeS003G023082F00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G023082F00AtanReduced q11EdgeS003G023082F00AtanRatio q11EdgeS003G023082F00AtanIndex q11EdgeS003G023082F00AtanSeries q11EdgeS003G023082F00AtanShifted
    q11EdgeS003G023082F00AtanIndex_exact q11EdgeS003G023082F00AtanRatio_exact q11EdgeS003G023082F00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G023082F00AtanSeries.lo = N3.frac (1365761481036688182663309508262696889148022587467482405664902657691920526448983151460947490124292881326057707310402829599131894733712621276083697412812040757623) (((3465 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2de210276dba2226
  have hBridge5 : q11EdgeS003G023082F00AtanSeries.hi = N3.frac (1365761481048675192471896081143153895702909575677037209488054451657388276353215174916133542461901197898616587531411557119391125849586893209884033126163809640073) (((3465 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b40fd05c5be9083b
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt8 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt9 : ((0 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) + (1365761481036688182663309508262696889148022587467482405664902657691920526448983151460947490124292881326057707310402829599131894733712621276083697412812040757623 : Int) * 1) * (((3465 * 2 ^ 520 : Nat) : Int) : Int) = (1365761481036688182663309508262696889148022587467482405664902657691920526448983151460947490124292881326057707310402829599131894733712621276083697412812040757623 : Int) * 1 * ((3465 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS003G023082F00AtanSeries.lo) = N3.frac (1365761481036688182663309508262696889148022587467482405664902657691920526448983151460947490124292881326057707310402829599131894733712621276083697412812040757623) (((3465 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt13 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : ((0 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) + (1365761481048675192471896081143153895702909575677037209488054451657388276353215174916133542461901197898616587531411557119391125849586893209884033126163809640073 : Int) * 1) * (((3465 * 2 ^ 520 : Nat) : Int) : Int) = (1365761481048675192471896081143153895702909575677037209488054451657388276353215174916133542461901197898616587531411557119391125849586893209884033126163809640073 : Int) * 1 * ((3465 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS003G023082F00AtanSeries.hi) = N3.frac (1365761481048675192471896081143153895702909575677037209488054451657388276353215174916133542461901197898616587531411557119391125849586893209884033126163809640073) (((3465 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS003G023082F00AtanShifted.lo = N3.frac (1365761481036688182663309508262696889148022587467482405664902657691920526448983151460947490124292881326057707310402829599131894733712621276083697412812040757623) (((3465 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7920fd6ad400762f
  have hBridge17 : q11EdgeS003G023082F00AtanShifted.hi = N3.frac (1365761481048675192471896081143153895702909575677037209488054451657388276353215174916133542461901197898616587531411557119391125849586893209884033126163809640073) (((3465 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1f74b725123d294f
  have hInt18 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt19 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt20 : (1365761481036688182663309508262696889148022587467482405664902657691920526448983151460947490124292881326057707310402829599131894733712621276083697412812040757623 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) = (1365761481036688182663309508262696889148022587467482405664902657691920526448983151460947490124292881326057707310402829599131894733712621276083697412812040757623 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS003G023082F00AtanSeries.lo) = q11EdgeS003G023082F00AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt24 : (1365761481048675192471896081143153895702909575677037209488054451657388276353215174916133542461901197898616587531411557119391125849586893209884033126163809640073 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) = (1365761481048675192471896081143153895702909575677037209488054451657388276353215174916133542461901197898616587531411557119391125849586893209884033126163809640073 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS003G023082F00AtanSeries.hi) = q11EdgeS003G023082F00AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS003G023082F00AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_f7de0fc867ce1589 : q11EdgeS003G023082F00AtanPositive.lo = N3.frac (330278982116976756736019877601718726348282073005108986634903958450001371028712316552598630245133701063365820014758326927611894552163946892675986682337763729654516707098370139) (((66089630126953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G023082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_3ef4d7a59ef6d7e0 : q11EdgeS003G023082F00AtanPositive.hi = N3.frac (330278982117205390804853283718420585120768143712079151364360827141502208984437253289094236098477483719540871763191222160818644666858598970666459570033063151145689927161995173) (((66089630126953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G023082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G023082F00AtanPositive_exact : atanP q11EdgeS003G023082F00AtanMagnitude = q11EdgeS003G023082F00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G023082F00AtanMagnitude q11EdgeS003G023082F00AtanReduced q11EdgeS003G023082F00AtanShifted q11EdgeS003G023082F00AtanPositive
    q11EdgeS003G023082F00AtanReduced_exact q11EdgeS003G023082F00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G023082F00AtanMagnitude = N3.frac (14569675252004053246869) (1680500573050000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1680500573050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1680500573049999999999 rfl
  have hInt7 : (1 : Int) * 1680500573050000000000 < (14569675252004053246869 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12889174678954053246868 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G023082F00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G023082F00AtanShifted.lo = N3.frac (1365761481036688182663309508262696889148022587467482405664902657691920526448983151460947490124292881326057707310402829599131894733712621276083697412812040757623) (((3465 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7920fd6ad400762f
  have hBridge24 : q11EdgeS003G023082F00AtanShifted.hi = N3.frac (1365761481048675192471896081143153895702909575677037209488054451657388276353215174916133542461901197898616587531411557119391125849586893209884033126163809640073) (((3465 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1f74b725123d294f
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (((66089630126953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt33 : ((157079632679489661923 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) - (1365761481048675192471896081143153895702909575677037209488054451657388276353215174916133542461901197898616587531411557119391125849586893209884033126163809640073 : Int) * 100000000000000000000) * (((66089630126953125 * 2 ^ 520 : Nat) : Int) : Int) = (330278982116976756736019877601718726348282073005108986634903958450001371028712316552598630245133701063365820014758326927611894552163946892675986682337763729654516707098370139 : Int) * 100000000000000000000 * ((3465 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G023082F00AtanShifted.hi) = N3.frac (330278982116976756736019877601718726348282073005108986634903958450001371028712316552598630245133701063365820014758326927611894552163946892675986682337763729654516707098370139) (((66089630126953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt42 : (((66089630126953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt43 : ((314159265358979323847 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) - (1365761481036688182663309508262696889148022587467482405664902657691920526448983151460947490124292881326057707310402829599131894733712621276083697412812040757623 : Int) * 200000000000000000000) * (((66089630126953125 * 2 ^ 520 : Nat) : Int) : Int) = (330278982117205390804853283718420585120768143712079151364360827141502208984437253289094236098477483719540871763191222160818644666858598970666459570033063151145689927161995173 : Int) * 200000000000000000000 * ((3465 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G023082F00AtanShifted.lo) = N3.frac (330278982117205390804853283718420585120768143712079151364360827141502208984437253289094236098477483719540871763191222160818644666858598970666459570033063151145689927161995173) (((66089630126953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G023082F00AtanPositive.lo = N3.frac (330278982116976756736019877601718726348282073005108986634903958450001371028712316552598630245133701063365820014758326927611894552163946892675986682337763729654516707098370139) (((66089630126953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f7de0fc867ce1589
  have hBridge46 : q11EdgeS003G023082F00AtanPositive.hi = N3.frac (330278982117205390804853283718420585120768143712079151364360827141502208984437253289094236098477483719540871763191222160818644666858598970666459570033063151145689927161995173) (((66089630126953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3ef4d7a59ef6d7e0
  have hInt47 : (((66089630126953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt48 : (((66089630126953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt49 : (330278982116976756736019877601718726348282073005108986634903958450001371028712316552598630245133701063365820014758326927611894552163946892675986682337763729654516707098370139 : Int) * ((66089630126953125 * 2 ^ 520 : Nat) : Int) = (330278982116976756736019877601718726348282073005108986634903958450001371028712316552598630245133701063365820014758326927611894552163946892675986682337763729654516707098370139 : Int) * ((66089630126953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G023082F00AtanShifted.hi) = q11EdgeS003G023082F00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((66089630126953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt52 : (((66089630126953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt53 : (330278982117205390804853283718420585120768143712079151364360827141502208984437253289094236098477483719540871763191222160818644666858598970666459570033063151145689927161995173 : Int) * ((66089630126953125 * 2 ^ 520 : Nat) : Int) = (330278982117205390804853283718420585120768143712079151364360827141502208984437253289094236098477483719540871763191222160818644666858598970666459570033063151145689927161995173 : Int) * ((66089630126953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G023082F00AtanShifted.lo) = q11EdgeS003G023082F00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G023082F00AtanValue_exact : atanI q11EdgeS003G023082F00AtanArgument = q11EdgeS003G023082F00AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G023082F00AtanArgument q11EdgeS003G023082F00AtanMagnitude q11EdgeS003G023082F00AtanPositive q11EdgeS003G023082F00AtanValue
    q11EdgeS003G023082F00AtanMagnitude_exact q11EdgeS003G023082F00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G023082F00AtanArgument = N3.frac (14569675252004053246869) (1680500573050000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1680500573050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1680500573049999999999 rfl
  have hInt7 : (0 : Int) * 1680500573050000000000 ≤ (14569675252004053246869 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14569675252004053246869 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G023082F00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G023082F00AtanPositive.lo = N3.frac (330278982116976756736019877601718726348282073005108986634903958450001371028712316552598630245133701063365820014758326927611894552163946892675986682337763729654516707098370139) (((66089630126953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f7de0fc867ce1589
  have hBridge10 : q11EdgeS003G023082F00AtanPositive.hi = N3.frac (330278982117205390804853283718420585120768143712079151364360827141502208984437253289094236098477483719540871763191222160818644666858598970666459570033063151145689927161995173) (((66089630126953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3ef4d7a59ef6d7e0
  have hInt11 : 0 < ((66089630126953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 66089630126953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt12 : (1600846524383 : Int) * ((66089630126953125 * 2 ^ 520 : Nat) : Int) ≤ (330278982116976756736019877601718726348282073005108986634903958450001371028712316552598630245133701063365820014758326927611894552163946892675986682337763729654516707098370139 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 61855439491593423542998252941537267660184514566129767974416399475488968620457488780000857774053595122956601236146285520330646226381678272648624222308412332316365288441380864 rfl
  have hInt13 : (330278982116976756736019877601718726348282073005108986634903958450001371028712316552598630245133701063365820014758326927611894552163946892675986682337763729654516707098370139 : Int) * 1099511627776 < ((1600846524383 : Int)+1) * ((66089630126953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 164990529635609208048915793048615353588428779224654621936775692333573103470386457873409759624131562967599845973893627400608109652248179465947042739635344467683634711558619135 rfl
  have hBridge14 : (rdn q11EdgeS003G023082F00AtanPositive.lo) = N3.frac (1600846524383) 1099511627776 := root129_rdn_cert (1600846524383 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((66089630126953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 66089630126953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt16 : ((1600846524385 : Int)-1) * ((66089630126953125 * 2 ^ 520 : Nat) : Int) < (330278982117205390804853283718420585120768143712079151364360827141502208984437253289094236098477483719540871763191222160818644666858598970666459570033063151145689927161995173 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 86395287552459180692419966372409491718568151527329729439201824833556305788518319807926241196056522952887648993731319558183493821037568303906865287835639940452188709084725247 rfl
  have hInt17 : (330278982117205390804853283718420585120768143712079151364360827141502208984437253289094236098477483719540871763191222160818644666858598970666459570033063151145689927161995173 : Int) * 1099511627776 ≤ (1600846524385 : Int) * ((66089630126953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 140450681574743450899494079617743129530045142263454660471990266975505766302325626845484376202128635137668798216308593362755262057592289434688801674108116859547811290915274752 rfl
  have hBridge18 : (rup q11EdgeS003G023082F00AtanPositive.hi) = N3.frac (1600846524385) 1099511627776 := root129_rup_cert (1600846524385 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G023082F00AtanValue.lo = N3.frac (1600846524383) (1099511627776) := rfl
  have hBridge20 : q11EdgeS003G023082F00AtanValue.hi = N3.frac (1600846524385) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1600846524383 : Int) * 1099511627776 = (1600846524383 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G023082F00AtanPositive.lo) = q11EdgeS003G023082F00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1600846524385 : Int) * 1099511627776 = (1600846524385 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G023082F00AtanPositive.hi) = q11EdgeS003G023082F00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G023082F00 : EV := ⟨⟨((349285696355 : Rat) / 549755813888), ((349285696357 : Rat) / 549755813888)⟩, ⟨((2319530152859 : Rat) / 2199023255552), ((2319530152861 : Rat) / 2199023255552)⟩, ⟨((1600846524383 : Rat) / 1099511627776), ((1600846524385 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS003G023082F00AtU_exact : edge q11EdgeS003G023082F00U q11EdgeS003G023082Y = q11EdgeS003G023082F00 := by
  refine q11Edge082_exact q11EdgeS003G023082F00U q11EdgeS003G023082Y q11EdgeS003G023082F00LogArgument q11EdgeS003G023082F00AtanArgument q11EdgeS003G023082F00LogValue q11EdgeS003G023082F00AtanValue q11EdgeS003G023082F00
    q11EdgeS003G023082F00LogArgument_exact q11EdgeS003G023082F00AtanArgument_exact q11EdgeS003G023082F00LogValue_exact q11EdgeS003G023082F00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G023082F00U = N3.frac (14569675252004053246869) (5107705122938974405000) := rfl
  have hBridge5 : q11EdgeS003G023082Y = N3.frac (336100114610000000) (1021541024587794881) := rfl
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
  have hInt17 : 0 < (5107705122938974405000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5107705122938974404999 rfl
  have hInt18 : (0 : Int) * 5107705122938974405000 ≤ (14569675252004053246869 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14569675252004053246869 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G023082F00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1021541024587794881 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1021541024587794880 rfl
  have hInt22 : (0 : Int) * 1021541024587794881 ≤ (336100114610000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 336100114610000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G023082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G023082F00LogValue.lo = N3.frac (2319530152859) (1099511627776) := rfl
  have hBridge25 : q11EdgeS003G023082F00LogValue.hi = N3.frac (2319530152861) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (2319530152859 : Int) * (2199023255552 : Int) = (2319530152859 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G023082F00LogValue.lo) = N3.frac (2319530152859) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (2319530152861 : Int) * (2199023255552 : Int) = (2319530152861 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G023082F00LogValue.hi) = N3.frac (2319530152861) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G023082F00AtanValue.lo = N3.frac (1600846524383) (1099511627776) := rfl
  have hBridge37 : q11EdgeS003G023082F00AtanValue.hi = N3.frac (1600846524385) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((2319530152859 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (120506897307 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G023082F00LogValue.lo) - (1 : Rat)) = N3.frac (120506897307) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5107705122938974405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (11231962347844891890307102146560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (14569675252004053246869 : Int) * (120506897307 : Int) * (11231962347844891890307102146560000 : Int) = (1755746359389591790568202502281783 : Int) * 5107705122938974405000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS003G023082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G023082F00LogValue.lo) - (1 : Rat))) = N3.frac (1755746359389591790568202502281783) (11231962347844891890307102146560000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1021541024587794881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8774970584253821789302423552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (336100114610000000 : Int) * (1600846524383 : Int) * (8774970584253821789302423552 : Int) = (4203474221235519215122109375 : Int) * 1021541024587794881 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS003G023082Y * q11EdgeS003G023082F00AtanValue.lo) = N3.frac (4203474221235519215122109375) (8774970584253821789302423552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (11231962347844891890307102146560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8774970584253821789302423552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (11231962347844891890307102146560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((1755746359389591790568202502281783 : Int) * 8774970584253821789302423552 + (4203474221235519215122109375 : Int) * 11231962347844891890307102146560000) * (11231962347844891890307102146560000 : Int) = (7136193362571056385924502502281783 : Int) * 11231962347844891890307102146560000 * 8774970584253821789302423552 := rfl
  have hBridge57 : ((q11EdgeS003G023082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G023082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS003G023082Y * q11EdgeS003G023082F00AtanValue.lo)) = N3.frac (7136193362571056385924502502281783) (11231962347844891890307102146560000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((2319530152861 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (120506897309 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G023082F00LogValue.hi) - (1 : Rat)) = N3.frac (120506897309) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5107705122938974405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (11231962347844891890307102146560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (14569675252004053246869 : Int) * (120506897309 : Int) * (11231962347844891890307102146560000 : Int) = (1755746359418731141072210608775521 : Int) * 5107705122938974405000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS003G023082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G023082F00LogValue.hi) - (1 : Rat))) = N3.frac (1755746359418731141072210608775521) (11231962347844891890307102146560000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1021541024587794881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8774970584253821789302423552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (336100114610000000 : Int) * (1600846524385 : Int) * (8774970584253821789302423552 : Int) = (4203474221240770779412890625 : Int) * 1021541024587794881 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS003G023082Y * q11EdgeS003G023082F00AtanValue.hi) = N3.frac (4203474221240770779412890625) (8774970584253821789302423552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (11231962347844891890307102146560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8774970584253821789302423552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (11231962347844891890307102146560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((1755746359418731141072210608775521 : Int) * 8774970584253821789302423552 + (4203474221240770779412890625 : Int) * 11231962347844891890307102146560000) * (11231962347844891890307102146560000 : Int) = (7136193362606917738720710608775521 : Int) * 11231962347844891890307102146560000 * 8774970584253821789302423552 := rfl
  have hBridge77 : ((q11EdgeS003G023082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G023082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS003G023082Y * q11EdgeS003G023082F00AtanValue.hi)) = N3.frac (7136193362606917738720710608775521) (11231962347844891890307102146560000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (11231962347844891890307102146560000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (698571392710 : Int) * 11231962347844891890307102146560000 ≤ (7136193362571056385924502502281783 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4501564480512504800178644984004608 rfl
  have hInt80 : (7136193362571056385924502502281783 : Int) * 1099511627776 < ((698571392710 : Int)+1) * 11231962347844891890307102146560000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6730397867332387090128457162555391 rfl
  have hBridge81 : (rdn ((q11EdgeS003G023082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G023082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS003G023082Y * q11EdgeS003G023082F00AtanValue.lo))) = N3.frac (698571392710) 1099511627776 := root129_rdn_cert (698571392710 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (11231962347844891890307102146560000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((698571392714 : Int)-1) * 11231962347844891890307102146560000 < (7136193362606917738720710608775521 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10235651824186013500633962875191295 rfl
  have hInt84 : (7136193362606917738720710608775521 : Int) * 1099511627776 ≤ (698571392714 : Int) * 11231962347844891890307102146560000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 996310523658878389673139271368704 rfl
  have hBridge85 : (rup ((q11EdgeS003G023082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G023082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS003G023082Y * q11EdgeS003G023082F00AtanValue.hi))) = N3.frac (698571392714) 1099511627776 := root129_rup_cert (698571392714 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G023082F00.g.lo = N3.frac (349285696355) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (698571392710 : Int) * 549755813888 = (349285696355 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G023082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G023082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS003G023082Y * q11EdgeS003G023082F00AtanValue.lo))) = q11EdgeS003G023082F00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G023082F00.g.hi = N3.frac (349285696357) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (698571392714 : Int) * 549755813888 = (349285696357 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G023082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G023082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS003G023082Y * q11EdgeS003G023082F00AtanValue.hi))) = q11EdgeS003G023082F00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G023082F00.l.lo = N3.frac (2319530152859) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (2319530152859 : Int) * 2199023255552 = (2319530152859 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G023082F00LogValue.lo) = q11EdgeS003G023082F00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G023082F00.l.hi = N3.frac (2319530152861) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (2319530152861 : Int) * 2199023255552 = (2319530152861 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G023082F00LogValue.hi) = q11EdgeS003G023082F00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G023082F00.a.lo = N3.frac (1600846524383) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1600846524383 : Int) * 1099511627776 = (1600846524383 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS003G023082F00AtanValue.lo = q11EdgeS003G023082F00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G023082F00.a.hi = N3.frac (1600846524385) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1600846524385 : Int) * 1099511627776 = (1600846524385 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS003G023082F00AtanValue.hi = q11EdgeS003G023082F00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G023082F00_exact : edge (q11EdgeS003G023082X + frequencyEdge 0) q11EdgeS003G023082Y = q11EdgeS003G023082F00 := by
  rw [q11EdgeS003G023082F00U_exact]
  exact q11EdgeS003G023082F00AtU_exact

end Li2Lean.P0.Q11Data
end
