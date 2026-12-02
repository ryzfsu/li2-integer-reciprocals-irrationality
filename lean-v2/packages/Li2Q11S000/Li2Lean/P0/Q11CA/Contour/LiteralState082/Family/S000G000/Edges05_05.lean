/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S000G000.Coordinates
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
def q11EdgeS000G000082P05U : Rat := ((153139984922546091637 : Rat) / 100000014706841502500)
def q11EdgeS000G000082P05LogArgument : Rat := ((23451862694492396602221718810704001339769 : Rat) / 10000002941368516791186979656457506250000)
def q11EdgeS000G000082P05AtanArgument : Rat := ((153139984922546091637 : Rat) / 87820355000000000)
theorem q11EdgeS000G000082P05U_exact : q11EdgeS000G000082X - pinnedEdge 5 = q11EdgeS000G000082P05U := by
  have hBridge1 : q11EdgeS000G000082X = N3.frac (481279995582064812649) (200000029413683005000) := rfl
  have hBridge2 : pinnedEdge 5 = N3.frac (28) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200000029413683005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (100000014706841502500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((481279995582064812649 : Int) * 32 - (28 : Int) * 200000029413683005000) * (100000014706841502500 : Int) = (153139984922546091637 : Int) * 200000029413683005000 * 32 := rfl
  have hBridge7 : (q11EdgeS000G000082X - pinnedEdge 5) = N3.frac (153139984922546091637) (100000014706841502500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G000082P05U = N3.frac (153139984922546091637) (100000014706841502500) := rfl
  have hInt9 : (100000014706841502500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (100000014706841502500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (153139984922546091637 : Int) * 100000014706841502500 = (153139984922546091637 : Int) * 100000014706841502500 := rfl
  have hBridge12 : (q11EdgeS000G000082X - pinnedEdge 5) = q11EdgeS000G000082P05U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G000082P05LogArgument_exact : q11EdgeS000G000082P05U ^ 2 + q11EdgeS000G000082Y ^ 2 = q11EdgeS000G000082P05LogArgument := by
  have hBridge1 : q11EdgeS000G000082P05U = N3.frac (153139984922546091637) (100000014706841502500) := rfl
  have hInt2 : (100000014706841502500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (100000014706841502500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (10000002941368516791186979656457506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (153139984922546091637 : Int) * (153139984922546091637 : Int) * (10000002941368516791186979656457506250000 : Int) = (23451854982077644276196718810704001339769 : Int) * 100000014706841502500 * 100000014706841502500 := rfl
  have hBridge6 : (q11EdgeS000G000082P05U * q11EdgeS000G000082P05U) = N3.frac (23451854982077644276196718810704001339769) (10000002941368516791186979656457506250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G000082P05U ^ 2) = (q11EdgeS000G000082P05U * q11EdgeS000G000082P05U) := pow_two q11EdgeS000G000082P05U
  have hBridge8 : (q11EdgeS000G000082P05U ^ 2) = N3.frac (23451854982077644276196718810704001339769) (10000002941368516791186979656457506250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G000082Y = N3.frac (35128142000000) (40000005882736601) := rfl
  have hInt10 : (40000005882736601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (40000005882736601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1600000470618962686589916745033201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (35128142000000 : Int) * (35128142000000 : Int) * (1600000470618962686589916745033201 : Int) = (1233986360372164000000000000 : Int) * 40000005882736601 * 40000005882736601 := rfl
  have hBridge14 : (q11EdgeS000G000082Y * q11EdgeS000G000082Y) = N3.frac (1233986360372164000000000000) (1600000470618962686589916745033201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS000G000082Y ^ 2) = (q11EdgeS000G000082Y * q11EdgeS000G000082Y) := pow_two q11EdgeS000G000082Y
  have hBridge16 : (q11EdgeS000G000082Y ^ 2) = N3.frac (1233986360372164000000000000) (1600000470618962686589916745033201) := hBridge15.trans hBridge14
  have hInt17 : (10000002941368516791186979656457506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1600000470618962686589916745033201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (10000002941368516791186979656457506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((23451854982077644276196718810704001339769 : Int) * 1600000470618962686589916745033201 + (1233986360372164000000000000 : Int) * 10000002941368516791186979656457506250000) * (10000002941368516791186979656457506250000 : Int) = (23451862694492396602221718810704001339769 : Int) * 10000002941368516791186979656457506250000 * 1600000470618962686589916745033201 := rfl
  have hBridge21 : ((q11EdgeS000G000082P05U ^ 2) + (q11EdgeS000G000082Y ^ 2)) = N3.frac (23451862694492396602221718810704001339769) (10000002941368516791186979656457506250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G000082P05LogArgument = N3.frac (23451862694492396602221718810704001339769) (10000002941368516791186979656457506250000) := rfl
  have hInt23 : (10000002941368516791186979656457506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (10000002941368516791186979656457506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (23451862694492396602221718810704001339769 : Int) * 10000002941368516791186979656457506250000 = (23451862694492396602221718810704001339769 : Int) * 10000002941368516791186979656457506250000 := rfl
  have hBridge26 : ((q11EdgeS000G000082P05U ^ 2) + (q11EdgeS000G000082Y ^ 2)) = q11EdgeS000G000082P05LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G000082P05AtanArgument_exact : q11EdgeS000G000082P05U / q11EdgeS000G000082Y = q11EdgeS000G000082P05AtanArgument := by
  have hBridge1 : q11EdgeS000G000082P05U = N3.frac (153139984922546091637) (100000014706841502500) := rfl
  have hBridge2 : q11EdgeS000G000082Y = N3.frac (35128142000000) (40000005882736601) := rfl
  have hInt3 : (100000014706841502500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (40000005882736601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (87820355000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (35128142000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (153139984922546091637 : Int) * 40000005882736601 * (87820355000000000 : Int) = (153139984922546091637 : Int) * 100000014706841502500 * (35128142000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G000082P05U / q11EdgeS000G000082Y) = N3.frac (153139984922546091637) (87820355000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G000082P05AtanArgument = N3.frac (153139984922546091637) (87820355000000000) := rfl
  have hInt10 : (87820355000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (87820355000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (153139984922546091637 : Int) * 87820355000000000 = (153139984922546091637 : Int) * 87820355000000000 := rfl
  have hBridge13 : (q11EdgeS000G000082P05U / q11EdgeS000G000082Y) = q11EdgeS000G000082P05AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G000082P05LogK : Int := 1
def q11EdgeS000G000082P05LogDown : Rat := ((1289279407055 : Rat) / 1099511627776)
def q11EdgeS000G000082P05LogUp : Rat := ((80579962941 : Rat) / 68719476736)
def q11EdgeS000G000082P05LogY : Rat := ((189767779279 : Rat) / 2388791034831)
theorem q11EdgeS000G000082P05LogK_exact : logRed q11EdgeS000G000082P05LogArgument = q11EdgeS000G000082P05LogK := by
  have hBridge1 : q11EdgeS000G000082P05LogArgument = N3.frac (23451862694492396602221718810704001339769) (10000002941368516791186979656457506250000) := rfl
  have hInt2 : (10000002941368516791186979656457506250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (1224987040232785766544433821707318564329 : Int) * 23451862694492396602221718810704001339769 + (-2872821942004391049186078329338727370658 : Int) * 10000002941368516791186979656457506250000 = 1 := rfl
  have hBridge4 : q11EdgeS000G000082P05LogArgument.num = (23451862694492396602221718810704001339769 : Int) ∧ q11EdgeS000G000082P05LogArgument.den = (10000002941368516791186979656457506250000 : Nat) := N3.canonical hInt2 (1224987040232785766544433821707318564329) (-2872821942004391049186078329338727370658) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 134 ≤ 23451862694492396602221718810704001339769 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (23451862694492396602221718810704001339769 : Nat) < 2 ^ (134 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 23451862694492396602221718810704001339769 = 134 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 132 ≤ 10000002941368516791186979656457506250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (10000002941368516791186979656457506250000 : Nat) < 2 ^ (132 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 10000002941368516791186979656457506250000 = 132 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (10000002941368516791186979656457506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (40000011765474067164747918625830025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (23451862694492396602221718810704001339769 : Int) * 1 * (40000011765474067164747918625830025000000 : Int) = (23451862694492396602221718810704001339769 : Int) * 10000002941368516791186979656457506250000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS000G000082P05LogArgument / pow2z (2 : Int)) = N3.frac (23451862694492396602221718810704001339769) (40000011765474067164747918625830025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (40000011765474067164747918625830025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40000011765474067164747918625830024999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (23451862694492396602221718810704001339769 : Int) * 3 ≤ (4 : Int) * 40000011765474067164747918625830025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 89644458978419078852326518071208095980693 rfl
  have hBridge42 : (q11EdgeS000G000082P05LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (40000011765474067164747918625830025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40000011765474067164747918625830024999999 rfl
  have hInt44 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt45 : (23451862694492396602221718810704001339769 : Int) * 3 < (2 : Int) * 40000011765474067164747918625830025000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9644435447470944522830680819548045980692 rfl
  have hBridge46 : (q11EdgeS000G000082P05LogArgument / pow2z (2 : Int)) < ((2 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge38] using N3.lt hInt43 hInt44 hInt45
  have hInt47 : (134 : Int) - 132 = 2 := rfl
  have he : (Nat.log2 q11EdgeS000G000082P05LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G000082P05LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 23451862694492396602221718810704001339769 : Int) - (Nat.log2 10000002941368516791186979656457506250000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_lower q11EdgeS000G000082P05LogArgument 2 he hBridge42 hBridge46
theorem q11EdgeS000G000082P05LogDown_exact : rdn (q11EdgeS000G000082P05LogArgument / pow2z q11EdgeS000G000082P05LogK) = q11EdgeS000G000082P05LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G000082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS000G000082P05LogK]
  have hBridge8 : pow2z q11EdgeS000G000082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G000082P05LogArgument = N3.frac (23451862694492396602221718810704001339769) (10000002941368516791186979656457506250000) := rfl
  have hInt10 : (10000002941368516791186979656457506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (20000005882737033582373959312915012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (23451862694492396602221718810704001339769 : Int) * 1 * (20000005882737033582373959312915012500000 : Int) = (23451862694492396602221718810704001339769 : Int) * 10000002941368516791186979656457506250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS000G000082P05LogArgument / pow2z q11EdgeS000G000082P05LogK) = N3.frac (23451862694492396602221718810704001339769) (20000005882737033582373959312915012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (20000005882737033582373959312915012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1289279407055 : Int) * 20000005882737033582373959312915012500000 ≤ (23451862694492396602221718810704001339769 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8869860591452865389952805997984846323744 rfl
  have hInt18 : (23451862694492396602221718810704001339769 : Int) * 1099511627776 < ((1289279407055 : Int)+1) * 20000005882737033582373959312915012500000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11130145291284168192421153314930166176255 rfl
  have hBridge19 : (rdn (q11EdgeS000G000082P05LogArgument / pow2z q11EdgeS000G000082P05LogK)) = N3.frac (1289279407055) 1099511627776 := root129_rdn_cert (1289279407055 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G000082P05LogDown = N3.frac (1289279407055) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1289279407055 : Int) * 1099511627776 = (1289279407055 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G000082P05LogArgument / pow2z q11EdgeS000G000082P05LogK)) = q11EdgeS000G000082P05LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G000082P05LogUp_exact : rup (q11EdgeS000G000082P05LogArgument / pow2z q11EdgeS000G000082P05LogK) = q11EdgeS000G000082P05LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G000082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS000G000082P05LogK]
  have hBridge8 : pow2z q11EdgeS000G000082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G000082P05LogArgument = N3.frac (23451862694492396602221718810704001339769) (10000002941368516791186979656457506250000) := rfl
  have hInt10 : (10000002941368516791186979656457506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (20000005882737033582373959312915012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (23451862694492396602221718810704001339769 : Int) * 1 * (20000005882737033582373959312915012500000 : Int) = (23451862694492396602221718810704001339769 : Int) * 10000002941368516791186979656457506250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS000G000082P05LogArgument / pow2z q11EdgeS000G000082P05LogK) = N3.frac (23451862694492396602221718810704001339769) (20000005882737033582373959312915012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (20000005882737033582373959312915012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1289279407056 : Int)-1) * 20000005882737033582373959312915012500000 < (23451862694492396602221718810704001339769 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8869860591452865389952805997984846323743 rfl
  have hInt18 : (23451862694492396602221718810704001339769 : Int) * 1099511627776 ≤ (1289279407056 : Int) * 20000005882737033582373959312915012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11130145291284168192421153314930166176256 rfl
  have hBridge19 : (rup (q11EdgeS000G000082P05LogArgument / pow2z q11EdgeS000G000082P05LogK)) = N3.frac (1289279407056) 1099511627776 := root129_rup_cert (1289279407056 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G000082P05LogUp = N3.frac (80579962941) (68719476736) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1289279407056 : Int) * 68719476736 = (80579962941 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G000082P05LogArgument / pow2z q11EdgeS000G000082P05LogK)) = q11EdgeS000G000082P05LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G000082P05LogY_exact : logCoordinate q11EdgeS000G000082P05LogDown = q11EdgeS000G000082P05LogY := by
  have hBridge1 : q11EdgeS000G000082P05LogDown = N3.frac (1289279407055) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1289279407055 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (189767779279 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS000G000082P05LogDown - (1 : Rat)) = N3.frac (189767779279) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1289279407055 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2388791034831 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS000G000082P05LogDown + (1 : Rat)) = N3.frac (2388791034831) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2388791034831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2388791034831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (189767779279 : Int) * 1099511627776 * (2388791034831 : Int) = (189767779279 : Int) * 1099511627776 * (2388791034831 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G000082P05LogDown - (1 : Rat)) / (q11EdgeS000G000082P05LogDown + (1 : Rat))) = N3.frac (189767779279) (2388791034831) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G000082P05LogDown = ((q11EdgeS000G000082P05LogDown - (1 : Rat)) / (q11EdgeS000G000082P05LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G000082P05LogDown = N3.frac (189767779279) (2388791034831) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G000082P05LogY = N3.frac (189767779279) (2388791034831) := rfl
  have hInt23 : (2388791034831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2388791034831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (189767779279 : Int) * 2388791034831 = (189767779279 : Int) * 2388791034831 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G000082P05LogDown = q11EdgeS000G000082P05LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G000082P05LogH0 : Rat := ((778103158707138491454922917130754294098789463295031291347558311196756146195108400334658243368279859004026607678558933973939844 : Rat) / 776463561259414226108680014899268108543682189685207857868995044681905813812867481791607997276299094829866783607987685542062795)
def q11EdgeS000G000082P05LogH1 : Rat := ((45529437296673840354686461783978530353983511921751890559684858473569576271312170161066112738321363289 : Rat) / 136070743732354606553553841298248913524311689301909154957400771914830113343100994875751263410916679595)
def q11EdgeS000G000082P05LogH2 : Rat := ((4790726124870477312967478440270936259275718451946714884855216172679280709664 : Rat) / 23845610050064190926721397164225080663820766510081383674371142523729955168395)
def q11EdgeS000G000082P05LogH3 : Rat := ((119983498891910741099490902840697755920093467521917 : Rat) / 835761021161404515866299477085992206808136236081839)
def q11EdgeS000G000082P05LogH4 : Rat := ((2336802036275959546778620 : Rat) / 20923182896326186135728057)
def q11EdgeS000G000082P05LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G000082P05LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G000082P05LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G000082P05LogP1 : Rat := ((36011810052483261759841 : Rat) / 5706322608088959855198561)
def q11EdgeS000G000082P05LogP2 : Rat := ((1296850463256134504105812209371988620360345281 : Rat) / 32562117707587188929855823782571124940576736470721)
def q11EdgeS000G000082P05LogP3 : Rat := ((46701932549254839422745499060679685054300065626591730716066459660321 : Rat) / 185809948442058630597829068812143485692109868909725067592502409275817832481)
def q11EdgeS000G000082P05LogP4 : Rat := ((1681821124047650669545400813623763094630563146200894442060107802048264545735253161538968961 : Rat) / 1060291509602763167949770191934407118371259916638253155512213807128546337738449310720139714890259841)
def q11EdgeS000G000082P05LogP5 : Rat := ((60565422861457885144664631718131322697923074136346150243749043755403562863184022322265767093574777167993535295201 : Rat) / 6050365412411019943704000116098193053587133945599022269109052296222642705035331026947594783971161777895065846296007939288801)
def q11EdgeS000G000082P05LogP6 : Rat := ((2181070503835148624464837730181796278184976211180954884742115415824569408427821513133186518171978167276160461552670141126121982701823041 : Rat) / 34525336940040486524083489263773504313922706318557634853491826947963378801485330753581932323186295961850661134210748280793743910377370172516978615361)
theorem q11EdgeS000G000082P05LogH6_exact : hsum (q11EdgeS000G000082P05LogY ^ 2) 6 0 = q11EdgeS000G000082P05LogH6 := by
  have hBridge1 : q11EdgeS000G000082P05LogY = N3.frac (189767779279) (2388791034831) := rfl
  have hInt2 : (2388791034831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2388791034831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5706322608088959855198561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (189767779279 : Int) * (189767779279 : Int) * (5706322608088959855198561 : Int) = (36011810052483261759841 : Int) * 2388791034831 * 2388791034831 := rfl
  have hBridge6 : (q11EdgeS000G000082P05LogY * q11EdgeS000G000082P05LogY) = N3.frac (36011810052483261759841) (5706322608088959855198561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G000082P05LogY ^ 2) = (q11EdgeS000G000082P05LogY * q11EdgeS000G000082P05LogY) := pow_two q11EdgeS000G000082P05LogY
  have hBridge8 : (q11EdgeS000G000082P05LogY ^ 2) = N3.frac (36011810052483261759841) (5706322608088959855198561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G000082P05LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G000082P05LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G000082P05LogH5_exact : hsum (q11EdgeS000G000082P05LogY ^ 2) 5 1 = q11EdgeS000G000082P05LogH5 := by
  have hBridge1 : q11EdgeS000G000082P05LogY = N3.frac (189767779279) (2388791034831) := rfl
  have hInt2 : (2388791034831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2388791034831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5706322608088959855198561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (189767779279 : Int) * (189767779279 : Int) * (5706322608088959855198561 : Int) = (36011810052483261759841 : Int) * 2388791034831 * 2388791034831 := rfl
  have hBridge6 : (q11EdgeS000G000082P05LogY * q11EdgeS000G000082P05LogY) = N3.frac (36011810052483261759841) (5706322608088959855198561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G000082P05LogY ^ 2) = (q11EdgeS000G000082P05LogY * q11EdgeS000G000082P05LogY) := pow_two q11EdgeS000G000082P05LogY
  have hBridge8 : (q11EdgeS000G000082P05LogY ^ 2) = N3.frac (36011810052483261759841) (5706322608088959855198561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G000082P05LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G000082P05LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5706322608088959855198561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (36011810052483261759841 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5706322608088959855198561 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G000082P05LogY ^ 2) * q11EdgeS000G000082P05LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G000082P05LogY ^ 2) * q11EdgeS000G000082P05LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G000082P05LogY ^ 2) * q11EdgeS000G000082P05LogH6)) = q11EdgeS000G000082P05LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G000082P05LogY ^ 2) 5 0 q11EdgeS000G000082P05LogH6 q11EdgeS000G000082P05LogH5 q11EdgeS000G000082P05LogH6_exact hBridge32
theorem q11EdgeS000G000082P05LogH4_exact : hsum (q11EdgeS000G000082P05LogY ^ 2) 4 2 = q11EdgeS000G000082P05LogH4 := by
  have hBridge1 : q11EdgeS000G000082P05LogY = N3.frac (189767779279) (2388791034831) := rfl
  have hInt2 : (2388791034831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2388791034831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5706322608088959855198561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (189767779279 : Int) * (189767779279 : Int) * (5706322608088959855198561 : Int) = (36011810052483261759841 : Int) * 2388791034831 * 2388791034831 := rfl
  have hBridge6 : (q11EdgeS000G000082P05LogY * q11EdgeS000G000082P05LogY) = N3.frac (36011810052483261759841) (5706322608088959855198561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G000082P05LogY ^ 2) = (q11EdgeS000G000082P05LogY * q11EdgeS000G000082P05LogY) := pow_two q11EdgeS000G000082P05LogY
  have hBridge8 : (q11EdgeS000G000082P05LogY ^ 2) = N3.frac (36011810052483261759841) (5706322608088959855198561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G000082P05LogH4 = N3.frac (2336802036275959546778620) (20923182896326186135728057) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G000082P05LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5706322608088959855198561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (62769548688978558407184171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (36011810052483261759841 : Int) * (1 : Int) * (62769548688978558407184171 : Int) = (36011810052483261759841 : Int) * 5706322608088959855198561 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G000082P05LogY ^ 2) * q11EdgeS000G000082P05LogH5) = N3.frac (36011810052483261759841) (62769548688978558407184171) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (62769548688978558407184171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (20923182896326186135728057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 62769548688978558407184171 + (36011810052483261759841 : Int) * 9) * (20923182896326186135728057 : Int) = (2336802036275959546778620 : Int) * 9 * 62769548688978558407184171 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G000082P05LogY ^ 2) * q11EdgeS000G000082P05LogH5)) = N3.frac (2336802036275959546778620) (20923182896326186135728057) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (20923182896326186135728057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (20923182896326186135728057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2336802036275959546778620 : Int) * 20923182896326186135728057 = (2336802036275959546778620 : Int) * 20923182896326186135728057 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G000082P05LogY ^ 2) * q11EdgeS000G000082P05LogH5)) = q11EdgeS000G000082P05LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G000082P05LogY ^ 2) 4 1 q11EdgeS000G000082P05LogH5 q11EdgeS000G000082P05LogH4 q11EdgeS000G000082P05LogH5_exact hBridge32
theorem q11EdgeS000G000082P05LogH3_exact : hsum (q11EdgeS000G000082P05LogY ^ 2) 3 3 = q11EdgeS000G000082P05LogH3 := by
  have hBridge1 : q11EdgeS000G000082P05LogY = N3.frac (189767779279) (2388791034831) := rfl
  have hInt2 : (2388791034831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2388791034831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5706322608088959855198561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (189767779279 : Int) * (189767779279 : Int) * (5706322608088959855198561 : Int) = (36011810052483261759841 : Int) * 2388791034831 * 2388791034831 := rfl
  have hBridge6 : (q11EdgeS000G000082P05LogY * q11EdgeS000G000082P05LogY) = N3.frac (36011810052483261759841) (5706322608088959855198561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G000082P05LogY ^ 2) = (q11EdgeS000G000082P05LogY * q11EdgeS000G000082P05LogY) := pow_two q11EdgeS000G000082P05LogY
  have hBridge8 : (q11EdgeS000G000082P05LogY ^ 2) = N3.frac (36011810052483261759841) (5706322608088959855198561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G000082P05LogH3 = N3.frac (119983498891910741099490902840697755920093467521917) (835761021161404515866299477085992206808136236081839) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G000082P05LogH4 = N3.frac (2336802036275959546778620) (20923182896326186135728057) := rfl
  have hInt19 : (5706322608088959855198561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (20923182896326186135728057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (119394431594486359409471353869427458115448033725977 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (36011810052483261759841 : Int) * (2336802036275959546778620 : Int) * (119394431594486359409471353869427458115448033725977 : Int) = (84152471060625955717078424467185400663633399420 : Int) * 5706322608088959855198561 * 20923182896326186135728057 := rfl
  have hBridge23 : ((q11EdgeS000G000082P05LogY ^ 2) * q11EdgeS000G000082P05LogH4) = N3.frac (84152471060625955717078424467185400663633399420) (119394431594486359409471353869427458115448033725977) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (119394431594486359409471353869427458115448033725977 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (835761021161404515866299477085992206808136236081839 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 119394431594486359409471353869427458115448033725977 + (84152471060625955717078424467185400663633399420 : Int) * 7) * (835761021161404515866299477085992206808136236081839 : Int) = (119983498891910741099490902840697755920093467521917 : Int) * 7 * 119394431594486359409471353869427458115448033725977 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G000082P05LogY ^ 2) * q11EdgeS000G000082P05LogH4)) = N3.frac (119983498891910741099490902840697755920093467521917) (835761021161404515866299477085992206808136236081839) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (835761021161404515866299477085992206808136236081839 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (835761021161404515866299477085992206808136236081839 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (119983498891910741099490902840697755920093467521917 : Int) * 835761021161404515866299477085992206808136236081839 = (119983498891910741099490902840697755920093467521917 : Int) * 835761021161404515866299477085992206808136236081839 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G000082P05LogY ^ 2) * q11EdgeS000G000082P05LogH4)) = q11EdgeS000G000082P05LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G000082P05LogY ^ 2) 3 2 q11EdgeS000G000082P05LogH4 q11EdgeS000G000082P05LogH3 q11EdgeS000G000082P05LogH4_exact hBridge32
theorem q11EdgeS000G000082P05LogH2_exact : hsum (q11EdgeS000G000082P05LogY ^ 2) 2 4 = q11EdgeS000G000082P05LogH2 := by
  have hBridge1 : q11EdgeS000G000082P05LogY = N3.frac (189767779279) (2388791034831) := rfl
  have hInt2 : (2388791034831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2388791034831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5706322608088959855198561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (189767779279 : Int) * (189767779279 : Int) * (5706322608088959855198561 : Int) = (36011810052483261759841 : Int) * 2388791034831 * 2388791034831 := rfl
  have hBridge6 : (q11EdgeS000G000082P05LogY * q11EdgeS000G000082P05LogY) = N3.frac (36011810052483261759841) (5706322608088959855198561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G000082P05LogY ^ 2) = (q11EdgeS000G000082P05LogY * q11EdgeS000G000082P05LogY) := pow_two q11EdgeS000G000082P05LogY
  have hBridge8 : (q11EdgeS000G000082P05LogY ^ 2) = N3.frac (36011810052483261759841) (5706322608088959855198561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G000082P05LogH2 = N3.frac (4790726124870477312967478440270936259275718451946714884855216172679280709664) (23845610050064190926721397164225080663820766510081383674371142523729955168395) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G000082P05LogH3 = N3.frac (119983498891910741099490902840697755920093467521917) (835761021161404515866299477085992206808136236081839) := rfl
  have hInt19 : (5706322608088959855198561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (835761021161404515866299477085992206808136236081839 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4769122010012838185344279432845016132764153302016276734874228504745991033679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (36011810052483261759841 : Int) * (119983498891910741099490902840697755920093467521917 : Int) * (4769122010012838185344279432845016132764153302016276734874228504745991033679 : Int) = (4320822971527825524639801485184025302313029986087629996197533586657935197 : Int) * 5706322608088959855198561 * 835761021161404515866299477085992206808136236081839 := rfl
  have hBridge23 : ((q11EdgeS000G000082P05LogY ^ 2) * q11EdgeS000G000082P05LogH3) = N3.frac (4320822971527825524639801485184025302313029986087629996197533586657935197) (4769122010012838185344279432845016132764153302016276734874228504745991033679) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4769122010012838185344279432845016132764153302016276734874228504745991033679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (23845610050064190926721397164225080663820766510081383674371142523729955168395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4769122010012838185344279432845016132764153302016276734874228504745991033679 + (4320822971527825524639801485184025302313029986087629996197533586657935197 : Int) * 5) * (23845610050064190926721397164225080663820766510081383674371142523729955168395 : Int) = (4790726124870477312967478440270936259275718451946714884855216172679280709664 : Int) * 5 * 4769122010012838185344279432845016132764153302016276734874228504745991033679 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G000082P05LogY ^ 2) * q11EdgeS000G000082P05LogH3)) = N3.frac (4790726124870477312967478440270936259275718451946714884855216172679280709664) (23845610050064190926721397164225080663820766510081383674371142523729955168395) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (23845610050064190926721397164225080663820766510081383674371142523729955168395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (23845610050064190926721397164225080663820766510081383674371142523729955168395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4790726124870477312967478440270936259275718451946714884855216172679280709664 : Int) * 23845610050064190926721397164225080663820766510081383674371142523729955168395 = (4790726124870477312967478440270936259275718451946714884855216172679280709664 : Int) * 23845610050064190926721397164225080663820766510081383674371142523729955168395 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G000082P05LogY ^ 2) * q11EdgeS000G000082P05LogH3)) = q11EdgeS000G000082P05LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G000082P05LogY ^ 2) 2 3 q11EdgeS000G000082P05LogH3 q11EdgeS000G000082P05LogH2 q11EdgeS000G000082P05LogH3_exact hBridge32
theorem q11EdgeS000G000082P05LogH1_exact : hsum (q11EdgeS000G000082P05LogY ^ 2) 1 5 = q11EdgeS000G000082P05LogH1 := by
  have hBridge1 : q11EdgeS000G000082P05LogY = N3.frac (189767779279) (2388791034831) := rfl
  have hInt2 : (2388791034831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2388791034831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5706322608088959855198561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (189767779279 : Int) * (189767779279 : Int) * (5706322608088959855198561 : Int) = (36011810052483261759841 : Int) * 2388791034831 * 2388791034831 := rfl
  have hBridge6 : (q11EdgeS000G000082P05LogY * q11EdgeS000G000082P05LogY) = N3.frac (36011810052483261759841) (5706322608088959855198561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G000082P05LogY ^ 2) = (q11EdgeS000G000082P05LogY * q11EdgeS000G000082P05LogY) := pow_two q11EdgeS000G000082P05LogY
  have hBridge8 : (q11EdgeS000G000082P05LogY ^ 2) = N3.frac (36011810052483261759841) (5706322608088959855198561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G000082P05LogH1 = N3.frac (45529437296673840354686461783978530353983511921751890559684858473569576271312170161066112738321363289) (136070743732354606553553841298248913524311689301909154957400771914830113343100994875751263410916679595) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G000082P05LogH2 = N3.frac (4790726124870477312967478440270936259275718451946714884855216172679280709664) (23845610050064190926721397164225080663820766510081383674371142523729955168395) := rfl
  have hInt19 : (5706322608088959855198561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (23845610050064190926721397164225080663820766510081383674371142523729955168395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (136070743732354606553553841298248913524311689301909154957400771914830113343100994875751263410916679595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (36011810052483261759841 : Int) * (4790726124870477312967478440270936259275718451946714884855216172679280709664 : Int) * (136070743732354606553553841298248913524311689301909154957400771914830113343100994875751263410916679595 : Int) = (172522719222304836835181351228892512546282154448838907217934501959538490278505202482358268015803424 : Int) * 5706322608088959855198561 * 23845610050064190926721397164225080663820766510081383674371142523729955168395 := rfl
  have hBridge23 : ((q11EdgeS000G000082P05LogY ^ 2) * q11EdgeS000G000082P05LogH2) = N3.frac (172522719222304836835181351228892512546282154448838907217934501959538490278505202482358268015803424) (136070743732354606553553841298248913524311689301909154957400771914830113343100994875751263410916679595) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (136070743732354606553553841298248913524311689301909154957400771914830113343100994875751263410916679595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (136070743732354606553553841298248913524311689301909154957400771914830113343100994875751263410916679595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 136070743732354606553553841298248913524311689301909154957400771914830113343100994875751263410916679595 + (172522719222304836835181351228892512546282154448838907217934501959538490278505202482358268015803424 : Int) * 3) * (136070743732354606553553841298248913524311689301909154957400771914830113343100994875751263410916679595 : Int) = (45529437296673840354686461783978530353983511921751890559684858473569576271312170161066112738321363289 : Int) * 3 * 136070743732354606553553841298248913524311689301909154957400771914830113343100994875751263410916679595 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G000082P05LogY ^ 2) * q11EdgeS000G000082P05LogH2)) = N3.frac (45529437296673840354686461783978530353983511921751890559684858473569576271312170161066112738321363289) (136070743732354606553553841298248913524311689301909154957400771914830113343100994875751263410916679595) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (136070743732354606553553841298248913524311689301909154957400771914830113343100994875751263410916679595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (136070743732354606553553841298248913524311689301909154957400771914830113343100994875751263410916679595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (45529437296673840354686461783978530353983511921751890559684858473569576271312170161066112738321363289 : Int) * 136070743732354606553553841298248913524311689301909154957400771914830113343100994875751263410916679595 = (45529437296673840354686461783978530353983511921751890559684858473569576271312170161066112738321363289 : Int) * 136070743732354606553553841298248913524311689301909154957400771914830113343100994875751263410916679595 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G000082P05LogY ^ 2) * q11EdgeS000G000082P05LogH2)) = q11EdgeS000G000082P05LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G000082P05LogY ^ 2) 1 4 q11EdgeS000G000082P05LogH2 q11EdgeS000G000082P05LogH1 q11EdgeS000G000082P05LogH2_exact hBridge32
theorem q11EdgeS000G000082P05LogH0_exact : hsum (q11EdgeS000G000082P05LogY ^ 2) 0 6 = q11EdgeS000G000082P05LogH0 := by
  have hBridge1 : q11EdgeS000G000082P05LogY = N3.frac (189767779279) (2388791034831) := rfl
  have hInt2 : (2388791034831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2388791034831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5706322608088959855198561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (189767779279 : Int) * (189767779279 : Int) * (5706322608088959855198561 : Int) = (36011810052483261759841 : Int) * 2388791034831 * 2388791034831 := rfl
  have hBridge6 : (q11EdgeS000G000082P05LogY * q11EdgeS000G000082P05LogY) = N3.frac (36011810052483261759841) (5706322608088959855198561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G000082P05LogY ^ 2) = (q11EdgeS000G000082P05LogY * q11EdgeS000G000082P05LogY) := pow_two q11EdgeS000G000082P05LogY
  have hBridge8 : (q11EdgeS000G000082P05LogY ^ 2) = N3.frac (36011810052483261759841) (5706322608088959855198561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G000082P05LogH0 = N3.frac (778103158707138491454922917130754294098789463295031291347558311196756146195108400334658243368279859004026607678558933973939844) (776463561259414226108680014899268108543682189685207857868995044681905813812867481791607997276299094829866783607987685542062795) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G000082P05LogH1 = N3.frac (45529437296673840354686461783978530353983511921751890559684858473569576271312170161066112738321363289) (136070743732354606553553841298248913524311689301909154957400771914830113343100994875751263410916679595) := rfl
  have hInt19 : (5706322608088959855198561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (136070743732354606553553841298248913524311689301909154957400771914830113343100994875751263410916679595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (776463561259414226108680014899268108543682189685207857868995044681905813812867481791607997276299094829866783607987685542062795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (36011810052483261759841 : Int) * (45529437296673840354686461783978530353983511921751890559684858473569576271312170161066112738321363289 : Int) * (776463561259414226108680014899268108543682189685207857868995044681905813812867481791607997276299094829866783607987685542062795 : Int) = (1639597447724265346242902231486185555107273609823433478563266514850332382240918543050246091980764174159824070571248431877049 : Int) * 5706322608088959855198561 * 136070743732354606553553841298248913524311689301909154957400771914830113343100994875751263410916679595 := rfl
  have hBridge23 : ((q11EdgeS000G000082P05LogY ^ 2) * q11EdgeS000G000082P05LogH1) = N3.frac (1639597447724265346242902231486185555107273609823433478563266514850332382240918543050246091980764174159824070571248431877049) (776463561259414226108680014899268108543682189685207857868995044681905813812867481791607997276299094829866783607987685542062795) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (776463561259414226108680014899268108543682189685207857868995044681905813812867481791607997276299094829866783607987685542062795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (776463561259414226108680014899268108543682189685207857868995044681905813812867481791607997276299094829866783607987685542062795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 776463561259414226108680014899268108543682189685207857868995044681905813812867481791607997276299094829866783607987685542062795 + (1639597447724265346242902231486185555107273609823433478563266514850332382240918543050246091980764174159824070571248431877049 : Int) * 1) * (776463561259414226108680014899268108543682189685207857868995044681905813812867481791607997276299094829866783607987685542062795 : Int) = (778103158707138491454922917130754294098789463295031291347558311196756146195108400334658243368279859004026607678558933973939844 : Int) * 1 * 776463561259414226108680014899268108543682189685207857868995044681905813812867481791607997276299094829866783607987685542062795 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G000082P05LogY ^ 2) * q11EdgeS000G000082P05LogH1)) = N3.frac (778103158707138491454922917130754294098789463295031291347558311196756146195108400334658243368279859004026607678558933973939844) (776463561259414226108680014899268108543682189685207857868995044681905813812867481791607997276299094829866783607987685542062795) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (776463561259414226108680014899268108543682189685207857868995044681905813812867481791607997276299094829866783607987685542062795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (776463561259414226108680014899268108543682189685207857868995044681905813812867481791607997276299094829866783607987685542062795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (778103158707138491454922917130754294098789463295031291347558311196756146195108400334658243368279859004026607678558933973939844 : Int) * 776463561259414226108680014899268108543682189685207857868995044681905813812867481791607997276299094829866783607987685542062795 = (778103158707138491454922917130754294098789463295031291347558311196756146195108400334658243368279859004026607678558933973939844 : Int) * 776463561259414226108680014899268108543682189685207857868995044681905813812867481791607997276299094829866783607987685542062795 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G000082P05LogY ^ 2) * q11EdgeS000G000082P05LogH1)) = q11EdgeS000G000082P05LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G000082P05LogY ^ 2) 0 5 q11EdgeS000G000082P05LogH1 q11EdgeS000G000082P05LogH0 q11EdgeS000G000082P05LogH1_exact hBridge32
theorem q11EdgeS000G000082P05LogP0_exact : (q11EdgeS000G000082P05LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G000082P05LogP0 := by
  have hBridge1 : q11EdgeS000G000082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G000082P05LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G000082P05LogP1_exact : (q11EdgeS000G000082P05LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G000082P05LogP1 := by
  have hBridge1 : q11EdgeS000G000082P05LogP1 = N3.frac (36011810052483261759841) (5706322608088959855198561) := rfl
  have hBridge2 : q11EdgeS000G000082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G000082P05LogY = N3.frac (189767779279) (2388791034831) := rfl
  have hInt4 : (2388791034831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2388791034831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5706322608088959855198561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (189767779279 : Int) * (189767779279 : Int) * (5706322608088959855198561 : Int) = (36011810052483261759841 : Int) * 2388791034831 * 2388791034831 := rfl
  have hBridge8 : (q11EdgeS000G000082P05LogY * q11EdgeS000G000082P05LogY) = N3.frac (36011810052483261759841) (5706322608088959855198561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G000082P05LogY ^ 2) = (q11EdgeS000G000082P05LogY * q11EdgeS000G000082P05LogY) := pow_two q11EdgeS000G000082P05LogY
  have hBridge10 : (q11EdgeS000G000082P05LogY ^ 2) = N3.frac (36011810052483261759841) (5706322608088959855198561) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5706322608088959855198561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5706322608088959855198561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (36011810052483261759841 : Int) * (5706322608088959855198561 : Int) = (36011810052483261759841 : Int) * 1 * 5706322608088959855198561 := rfl
  have hBridge15 : (q11EdgeS000G000082P05LogP0 * (q11EdgeS000G000082P05LogY ^ 2)) = N3.frac (36011810052483261759841) (5706322608088959855198561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5706322608088959855198561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5706322608088959855198561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (36011810052483261759841 : Int) * 5706322608088959855198561 = (36011810052483261759841 : Int) * 5706322608088959855198561 := rfl
  have hBridge19 : (q11EdgeS000G000082P05LogP0 * (q11EdgeS000G000082P05LogY ^ 2)) = q11EdgeS000G000082P05LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G000082P05LogY ^ 2) 0 q11EdgeS000G000082P05LogP0 q11EdgeS000G000082P05LogP1 q11EdgeS000G000082P05LogP0_exact hBridge19
theorem q11EdgeS000G000082P05LogP2_exact : (q11EdgeS000G000082P05LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G000082P05LogP2 := by
  have hBridge1 : q11EdgeS000G000082P05LogP2 = N3.frac (1296850463256134504105812209371988620360345281) (32562117707587188929855823782571124940576736470721) := rfl
  have hBridge2 : q11EdgeS000G000082P05LogP1 = N3.frac (36011810052483261759841) (5706322608088959855198561) := rfl
  have hBridge3 : q11EdgeS000G000082P05LogY = N3.frac (189767779279) (2388791034831) := rfl
  have hInt4 : (2388791034831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2388791034831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5706322608088959855198561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (189767779279 : Int) * (189767779279 : Int) * (5706322608088959855198561 : Int) = (36011810052483261759841 : Int) * 2388791034831 * 2388791034831 := rfl
  have hBridge8 : (q11EdgeS000G000082P05LogY * q11EdgeS000G000082P05LogY) = N3.frac (36011810052483261759841) (5706322608088959855198561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G000082P05LogY ^ 2) = (q11EdgeS000G000082P05LogY * q11EdgeS000G000082P05LogY) := pow_two q11EdgeS000G000082P05LogY
  have hBridge10 : (q11EdgeS000G000082P05LogY ^ 2) = N3.frac (36011810052483261759841) (5706322608088959855198561) := hBridge9.trans hBridge8
  have hInt11 : (5706322608088959855198561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5706322608088959855198561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32562117707587188929855823782571124940576736470721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (36011810052483261759841 : Int) * (36011810052483261759841 : Int) * (32562117707587188929855823782571124940576736470721 : Int) = (1296850463256134504105812209371988620360345281 : Int) * 5706322608088959855198561 * 5706322608088959855198561 := rfl
  have hBridge15 : (q11EdgeS000G000082P05LogP1 * (q11EdgeS000G000082P05LogY ^ 2)) = N3.frac (1296850463256134504105812209371988620360345281) (32562117707587188929855823782571124940576736470721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (32562117707587188929855823782571124940576736470721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (32562117707587188929855823782571124940576736470721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1296850463256134504105812209371988620360345281 : Int) * 32562117707587188929855823782571124940576736470721 = (1296850463256134504105812209371988620360345281 : Int) * 32562117707587188929855823782571124940576736470721 := rfl
  have hBridge19 : (q11EdgeS000G000082P05LogP1 * (q11EdgeS000G000082P05LogY ^ 2)) = q11EdgeS000G000082P05LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G000082P05LogY ^ 2) 1 q11EdgeS000G000082P05LogP1 q11EdgeS000G000082P05LogP2 q11EdgeS000G000082P05LogP1_exact hBridge19
theorem q11EdgeS000G000082P05LogP3_exact : (q11EdgeS000G000082P05LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G000082P05LogP3 := by
  have hBridge1 : q11EdgeS000G000082P05LogP3 = N3.frac (46701932549254839422745499060679685054300065626591730716066459660321) (185809948442058630597829068812143485692109868909725067592502409275817832481) := rfl
  have hBridge2 : q11EdgeS000G000082P05LogP2 = N3.frac (1296850463256134504105812209371988620360345281) (32562117707587188929855823782571124940576736470721) := rfl
  have hBridge3 : q11EdgeS000G000082P05LogY = N3.frac (189767779279) (2388791034831) := rfl
  have hInt4 : (2388791034831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2388791034831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5706322608088959855198561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (189767779279 : Int) * (189767779279 : Int) * (5706322608088959855198561 : Int) = (36011810052483261759841 : Int) * 2388791034831 * 2388791034831 := rfl
  have hBridge8 : (q11EdgeS000G000082P05LogY * q11EdgeS000G000082P05LogY) = N3.frac (36011810052483261759841) (5706322608088959855198561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G000082P05LogY ^ 2) = (q11EdgeS000G000082P05LogY * q11EdgeS000G000082P05LogY) := pow_two q11EdgeS000G000082P05LogY
  have hBridge10 : (q11EdgeS000G000082P05LogY ^ 2) = N3.frac (36011810052483261759841) (5706322608088959855198561) := hBridge9.trans hBridge8
  have hInt11 : (32562117707587188929855823782571124940576736470721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5706322608088959855198561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (185809948442058630597829068812143485692109868909725067592502409275817832481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1296850463256134504105812209371988620360345281 : Int) * (36011810052483261759841 : Int) * (185809948442058630597829068812143485692109868909725067592502409275817832481 : Int) = (46701932549254839422745499060679685054300065626591730716066459660321 : Int) * 32562117707587188929855823782571124940576736470721 * 5706322608088959855198561 := rfl
  have hBridge15 : (q11EdgeS000G000082P05LogP2 * (q11EdgeS000G000082P05LogY ^ 2)) = N3.frac (46701932549254839422745499060679685054300065626591730716066459660321) (185809948442058630597829068812143485692109868909725067592502409275817832481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (185809948442058630597829068812143485692109868909725067592502409275817832481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (185809948442058630597829068812143485692109868909725067592502409275817832481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (46701932549254839422745499060679685054300065626591730716066459660321 : Int) * 185809948442058630597829068812143485692109868909725067592502409275817832481 = (46701932549254839422745499060679685054300065626591730716066459660321 : Int) * 185809948442058630597829068812143485692109868909725067592502409275817832481 := rfl
  have hBridge19 : (q11EdgeS000G000082P05LogP2 * (q11EdgeS000G000082P05LogY ^ 2)) = q11EdgeS000G000082P05LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G000082P05LogY ^ 2) 2 q11EdgeS000G000082P05LogP2 q11EdgeS000G000082P05LogP3 q11EdgeS000G000082P05LogP2_exact hBridge19
theorem q11EdgeS000G000082P05LogP4_exact : (q11EdgeS000G000082P05LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G000082P05LogP4 := by
  have hBridge1 : q11EdgeS000G000082P05LogP4 = N3.frac (1681821124047650669545400813623763094630563146200894442060107802048264545735253161538968961) (1060291509602763167949770191934407118371259916638253155512213807128546337738449310720139714890259841) := rfl
  have hBridge2 : q11EdgeS000G000082P05LogP3 = N3.frac (46701932549254839422745499060679685054300065626591730716066459660321) (185809948442058630597829068812143485692109868909725067592502409275817832481) := rfl
  have hBridge3 : q11EdgeS000G000082P05LogY = N3.frac (189767779279) (2388791034831) := rfl
  have hInt4 : (2388791034831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2388791034831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5706322608088959855198561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (189767779279 : Int) * (189767779279 : Int) * (5706322608088959855198561 : Int) = (36011810052483261759841 : Int) * 2388791034831 * 2388791034831 := rfl
  have hBridge8 : (q11EdgeS000G000082P05LogY * q11EdgeS000G000082P05LogY) = N3.frac (36011810052483261759841) (5706322608088959855198561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G000082P05LogY ^ 2) = (q11EdgeS000G000082P05LogY * q11EdgeS000G000082P05LogY) := pow_two q11EdgeS000G000082P05LogY
  have hBridge10 : (q11EdgeS000G000082P05LogY ^ 2) = N3.frac (36011810052483261759841) (5706322608088959855198561) := hBridge9.trans hBridge8
  have hInt11 : (185809948442058630597829068812143485692109868909725067592502409275817832481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5706322608088959855198561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1060291509602763167949770191934407118371259916638253155512213807128546337738449310720139714890259841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (46701932549254839422745499060679685054300065626591730716066459660321 : Int) * (36011810052483261759841 : Int) * (1060291509602763167949770191934407118371259916638253155512213807128546337738449310720139714890259841 : Int) = (1681821124047650669545400813623763094630563146200894442060107802048264545735253161538968961 : Int) * 185809948442058630597829068812143485692109868909725067592502409275817832481 * 5706322608088959855198561 := rfl
  have hBridge15 : (q11EdgeS000G000082P05LogP3 * (q11EdgeS000G000082P05LogY ^ 2)) = N3.frac (1681821124047650669545400813623763094630563146200894442060107802048264545735253161538968961) (1060291509602763167949770191934407118371259916638253155512213807128546337738449310720139714890259841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1060291509602763167949770191934407118371259916638253155512213807128546337738449310720139714890259841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1060291509602763167949770191934407118371259916638253155512213807128546337738449310720139714890259841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1681821124047650669545400813623763094630563146200894442060107802048264545735253161538968961 : Int) * 1060291509602763167949770191934407118371259916638253155512213807128546337738449310720139714890259841 = (1681821124047650669545400813623763094630563146200894442060107802048264545735253161538968961 : Int) * 1060291509602763167949770191934407118371259916638253155512213807128546337738449310720139714890259841 := rfl
  have hBridge19 : (q11EdgeS000G000082P05LogP3 * (q11EdgeS000G000082P05LogY ^ 2)) = q11EdgeS000G000082P05LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G000082P05LogY ^ 2) 3 q11EdgeS000G000082P05LogP3 q11EdgeS000G000082P05LogP4 q11EdgeS000G000082P05LogP3_exact hBridge19
theorem q11EdgeS000G000082P05LogP5_exact : (q11EdgeS000G000082P05LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G000082P05LogP5 := by
  have hBridge1 : q11EdgeS000G000082P05LogP5 = N3.frac (60565422861457885144664631718131322697923074136346150243749043755403562863184022322265767093574777167993535295201) (6050365412411019943704000116098193053587133945599022269109052296222642705035331026947594783971161777895065846296007939288801) := rfl
  have hBridge2 : q11EdgeS000G000082P05LogP4 = N3.frac (1681821124047650669545400813623763094630563146200894442060107802048264545735253161538968961) (1060291509602763167949770191934407118371259916638253155512213807128546337738449310720139714890259841) := rfl
  have hBridge3 : q11EdgeS000G000082P05LogY = N3.frac (189767779279) (2388791034831) := rfl
  have hInt4 : (2388791034831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2388791034831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5706322608088959855198561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (189767779279 : Int) * (189767779279 : Int) * (5706322608088959855198561 : Int) = (36011810052483261759841 : Int) * 2388791034831 * 2388791034831 := rfl
  have hBridge8 : (q11EdgeS000G000082P05LogY * q11EdgeS000G000082P05LogY) = N3.frac (36011810052483261759841) (5706322608088959855198561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G000082P05LogY ^ 2) = (q11EdgeS000G000082P05LogY * q11EdgeS000G000082P05LogY) := pow_two q11EdgeS000G000082P05LogY
  have hBridge10 : (q11EdgeS000G000082P05LogY ^ 2) = N3.frac (36011810052483261759841) (5706322608088959855198561) := hBridge9.trans hBridge8
  have hInt11 : (1060291509602763167949770191934407118371259916638253155512213807128546337738449310720139714890259841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5706322608088959855198561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6050365412411019943704000116098193053587133945599022269109052296222642705035331026947594783971161777895065846296007939288801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1681821124047650669545400813623763094630563146200894442060107802048264545735253161538968961 : Int) * (36011810052483261759841 : Int) * (6050365412411019943704000116098193053587133945599022269109052296222642705035331026947594783971161777895065846296007939288801 : Int) = (60565422861457885144664631718131322697923074136346150243749043755403562863184022322265767093574777167993535295201 : Int) * 1060291509602763167949770191934407118371259916638253155512213807128546337738449310720139714890259841 * 5706322608088959855198561 := rfl
  have hBridge15 : (q11EdgeS000G000082P05LogP4 * (q11EdgeS000G000082P05LogY ^ 2)) = N3.frac (60565422861457885144664631718131322697923074136346150243749043755403562863184022322265767093574777167993535295201) (6050365412411019943704000116098193053587133945599022269109052296222642705035331026947594783971161777895065846296007939288801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6050365412411019943704000116098193053587133945599022269109052296222642705035331026947594783971161777895065846296007939288801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (6050365412411019943704000116098193053587133945599022269109052296222642705035331026947594783971161777895065846296007939288801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (60565422861457885144664631718131322697923074136346150243749043755403562863184022322265767093574777167993535295201 : Int) * 6050365412411019943704000116098193053587133945599022269109052296222642705035331026947594783971161777895065846296007939288801 = (60565422861457885144664631718131322697923074136346150243749043755403562863184022322265767093574777167993535295201 : Int) * 6050365412411019943704000116098193053587133945599022269109052296222642705035331026947594783971161777895065846296007939288801 := rfl
  have hBridge19 : (q11EdgeS000G000082P05LogP4 * (q11EdgeS000G000082P05LogY ^ 2)) = q11EdgeS000G000082P05LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G000082P05LogY ^ 2) 4 q11EdgeS000G000082P05LogP4 q11EdgeS000G000082P05LogP5 q11EdgeS000G000082P05LogP4_exact hBridge19
theorem q11EdgeS000G000082P05LogP6_exact : (q11EdgeS000G000082P05LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G000082P05LogP6 := by
  have hBridge1 : q11EdgeS000G000082P05LogP6 = N3.frac (2181070503835148624464837730181796278184976211180954884742115415824569408427821513133186518171978167276160461552670141126121982701823041) (34525336940040486524083489263773504313922706318557634853491826947963378801485330753581932323186295961850661134210748280793743910377370172516978615361) := rfl
  have hBridge2 : q11EdgeS000G000082P05LogP5 = N3.frac (60565422861457885144664631718131322697923074136346150243749043755403562863184022322265767093574777167993535295201) (6050365412411019943704000116098193053587133945599022269109052296222642705035331026947594783971161777895065846296007939288801) := rfl
  have hBridge3 : q11EdgeS000G000082P05LogY = N3.frac (189767779279) (2388791034831) := rfl
  have hInt4 : (2388791034831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2388791034831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5706322608088959855198561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (189767779279 : Int) * (189767779279 : Int) * (5706322608088959855198561 : Int) = (36011810052483261759841 : Int) * 2388791034831 * 2388791034831 := rfl
  have hBridge8 : (q11EdgeS000G000082P05LogY * q11EdgeS000G000082P05LogY) = N3.frac (36011810052483261759841) (5706322608088959855198561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G000082P05LogY ^ 2) = (q11EdgeS000G000082P05LogY * q11EdgeS000G000082P05LogY) := pow_two q11EdgeS000G000082P05LogY
  have hBridge10 : (q11EdgeS000G000082P05LogY ^ 2) = N3.frac (36011810052483261759841) (5706322608088959855198561) := hBridge9.trans hBridge8
  have hInt11 : (6050365412411019943704000116098193053587133945599022269109052296222642705035331026947594783971161777895065846296007939288801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5706322608088959855198561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (34525336940040486524083489263773504313922706318557634853491826947963378801485330753581932323186295961850661134210748280793743910377370172516978615361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (60565422861457885144664631718131322697923074136346150243749043755403562863184022322265767093574777167993535295201 : Int) * (36011810052483261759841 : Int) * (34525336940040486524083489263773504313922706318557634853491826947963378801485330753581932323186295961850661134210748280793743910377370172516978615361 : Int) = (2181070503835148624464837730181796278184976211180954884742115415824569408427821513133186518171978167276160461552670141126121982701823041 : Int) * 6050365412411019943704000116098193053587133945599022269109052296222642705035331026947594783971161777895065846296007939288801 * 5706322608088959855198561 := rfl
  have hBridge15 : (q11EdgeS000G000082P05LogP5 * (q11EdgeS000G000082P05LogY ^ 2)) = N3.frac (2181070503835148624464837730181796278184976211180954884742115415824569408427821513133186518171978167276160461552670141126121982701823041) (34525336940040486524083489263773504313922706318557634853491826947963378801485330753581932323186295961850661134210748280793743910377370172516978615361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (34525336940040486524083489263773504313922706318557634853491826947963378801485330753581932323186295961850661134210748280793743910377370172516978615361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (34525336940040486524083489263773504313922706318557634853491826947963378801485330753581932323186295961850661134210748280793743910377370172516978615361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2181070503835148624464837730181796278184976211180954884742115415824569408427821513133186518171978167276160461552670141126121982701823041 : Int) * 34525336940040486524083489263773504313922706318557634853491826947963378801485330753581932323186295961850661134210748280793743910377370172516978615361 = (2181070503835148624464837730181796278184976211180954884742115415824569408427821513133186518171978167276160461552670141126121982701823041 : Int) * 34525336940040486524083489263773504313922706318557634853491826947963378801485330753581932323186295961850661134210748280793743910377370172516978615361 := rfl
  have hBridge19 : (q11EdgeS000G000082P05LogP5 * (q11EdgeS000G000082P05LogY ^ 2)) = q11EdgeS000G000082P05LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G000082P05LogY ^ 2) 5 q11EdgeS000G000082P05LogP5 q11EdgeS000G000082P05LogP6 q11EdgeS000G000082P05LogP5_exact hBridge19
def q11EdgeS000G000082P05LogPositive : QI := ⟨((937184719763 : Rat) / 1099511627776), ((937184719765 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G000082P05LogPositive_exact : logPos q11EdgeS000G000082P05LogArgument q11EdgeS000G000082P05LogK = q11EdgeS000G000082P05LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G000082P05LogArgument q11EdgeS000G000082P05LogK q11EdgeS000G000082P05LogDown q11EdgeS000G000082P05LogUp q11EdgeS000G000082P05LogY q11EdgeS000G000082P05LogH0 q11EdgeS000G000082P05LogP6 q11EdgeS000G000082P05LogPositive
    q11EdgeS000G000082P05LogDown_exact q11EdgeS000G000082P05LogUp_exact q11EdgeS000G000082P05LogY_exact q11EdgeS000G000082P05LogH0_exact q11EdgeS000G000082P05LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G000082P05LogDown = N3.frac (1289279407055) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G000082P05LogUp = N3.frac (80579962941) (68719476736) := rfl
  have hBridge6 : q11EdgeS000G000082P05LogY = N3.frac (189767779279) (2388791034831) := rfl
  have hBridge7 : q11EdgeS000G000082P05LogH0 = N3.frac (778103158707138491454922917130754294098789463295031291347558311196756146195108400334658243368279859004026607678558933973939844) (776463561259414226108680014899268108543682189685207857868995044681905813812867481791607997276299094829866783607987685542062795) := rfl
  have hBridge8 : q11EdgeS000G000082P05LogP6 = N3.frac (2181070503835148624464837730181796278184976211180954884742115415824569408427821513133186518171978167276160461552670141126121982701823041) (34525336940040486524083489263773504313922706318557634853491826947963378801485330753581932323186295961850661134210748280793743910377370172516978615361) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1289279407055 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1289279407054 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G000082P05LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2388791034831 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2388791034830 rfl
  have hInt15 : (0 : Int) * 2388791034831 ≤ (189767779279 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 189767779279 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS000G000082P05LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2388791034831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (776463561259414226108680014899268108543682189685207857868995044681905813812867481791607997276299094829866783607987685542062795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1854809194009439670827036751062671163232578610265311712932209439215700872199314925612444317705145944168506075900798451183528801246434212645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (189767779279 : Int) * (778103158707138491454922917130754294098789463295031291347558311196756146195108400334658243368279859004026607678558933973939844 : Int) * (1854809194009439670827036751062671163232578610265311712932209439215700872199314925612444317705145944168506075900798451183528801246434212645 : Int) = (147658908477828964248102839716027788865320531091662370153841788074768014691939986584186195261409597793377362058187898363160150654215692476 : Int) * 2388791034831 * 776463561259414226108680014899268108543682189685207857868995044681905813812867481791607997276299094829866783607987685542062795 := rfl
  have hBridge21 : (q11EdgeS000G000082P05LogY * q11EdgeS000G000082P05LogH0) = N3.frac (147658908477828964248102839716027788865320531091662370153841788074768014691939986584186195261409597793377362058187898363160150654215692476) (1854809194009439670827036751062671163232578610265311712932209439215700872199314925612444317705145944168506075900798451183528801246434212645) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1854809194009439670827036751062671163232578610265311712932209439215700872199314925612444317705145944168506075900798451183528801246434212645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1854809194009439670827036751062671163232578610265311712932209439215700872199314925612444317705145944168506075900798451183528801246434212645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (147658908477828964248102839716027788865320531091662370153841788074768014691939986584186195261409597793377362058187898363160150654215692476 : Int) * (1854809194009439670827036751062671163232578610265311712932209439215700872199314925612444317705145944168506075900798451183528801246434212645 : Int) = (295317816955657928496205679432055577730641062183324740307683576149536029383879973168372390522819195586754724116375796726320301308431384952 : Int) * 1 * 1854809194009439670827036751062671163232578610265311712932209439215700872199314925612444317705145944168506075900798451183528801246434212645 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS000G000082P05LogY * q11EdgeS000G000082P05LogH0)) = N3.frac (295317816955657928496205679432055577730641062183324740307683576149536029383879973168372390522819195586754724116375796726320301308431384952) (1854809194009439670827036751062671163232578610265311712932209439215700872199314925612444317705145944168506075900798451183528801246434212645) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2388791034831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (34525336940040486524083489263773504313922706318557634853491826947963378801485330753581932323186295961850661134210748280793743910377370172516978615361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (82473815356888264802902108522250787690054664307655394900988574368826212035091391770715293174248799865907077308672805562120141677741162614131186342505700702638991 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (189767779279 : Int) * (2181070503835148624464837730181796278184976211180954884742115415824569408427821513133186518171978167276160461552670141126121982701823041 : Int) * (82473815356888264802902108522250787690054664307655394900988574368826212035091391770715293174248799865907077308672805562120141677741162614131186342505700702638991 : Int) = (413896905963725807169603785877690472662350248377253138496198643065740191283746435307066338910398475410469359106513872974315696914589410915404567439 : Int) * 2388791034831 * 34525336940040486524083489263773504313922706318557634853491826947963378801485330753581932323186295961850661134210748280793743910377370172516978615361 := rfl
  have hBridge31 : (q11EdgeS000G000082P05LogY * q11EdgeS000G000082P05LogP6) = N3.frac (413896905963725807169603785877690472662350248377253138496198643065740191283746435307066338910398475410469359106513872974315696914589410915404567439) (82473815356888264802902108522250787690054664307655394900988574368826212035091391770715293174248799865907077308672805562120141677741162614131186342505700702638991) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2388791034831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2388791034831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5706322608088959855198561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (189767779279 : Int) * (189767779279 : Int) * (5706322608088959855198561 : Int) = (36011810052483261759841 : Int) * 2388791034831 * 2388791034831 := rfl
  have hBridge36 : (q11EdgeS000G000082P05LogY * q11EdgeS000G000082P05LogY) = N3.frac (36011810052483261759841) (5706322608088959855198561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS000G000082P05LogY ^ 2) = (q11EdgeS000G000082P05LogY * q11EdgeS000G000082P05LogY) := pow_two q11EdgeS000G000082P05LogY
  have hBridge38 : (q11EdgeS000G000082P05LogY ^ 2) = N3.frac (36011810052483261759841) (5706322608088959855198561) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5706322608088959855198561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5706322608088959855198561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5706322608088959855198561 - (36011810052483261759841 : Int) * 1) * (5706322608088959855198561 : Int) = (5670310798036476593438720 : Int) * 1 * 5706322608088959855198561 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS000G000082P05LogY ^ 2)) = N3.frac (5670310798036476593438720) (5706322608088959855198561) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (82473815356888264802902108522250787690054664307655394900988574368826212035091391770715293174248799865907077308672805562120141677741162614131186342505700702638991 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5706322608088959855198561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (81953334553940725716595280559897159248966524800868964241942340600898742091733312072731024596848614119439246810780846618768104627660015739072624440535813529272320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5670310798036476593438720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (413896905963725807169603785877690472662350248377253138496198643065740191283746435307066338910398475410469359106513872974315696914589410915404567439 : Int) * 5706322608088959855198561 * (81953334553940725716595280559897159248966524800868964241942340600898742091733312072731024596848614119439246810780846618768104627660015739072624440535813529272320 : Int) = (413896905963725807169603785877690472662350248377253138496198643065740191283746435307066338910398475410469359106513872974315696914589410915404567439 : Int) * 82473815356888264802902108522250787690054664307655394900988574368826212035091391770715293174248799865907077308672805562120141677741162614131186342505700702638991 * (5670310798036476593438720 : Int) := rfl
  have hBridge49 : ((q11EdgeS000G000082P05LogY * q11EdgeS000G000082P05LogP6) / ((1 : Rat) - (q11EdgeS000G000082P05LogY ^ 2))) = N3.frac (413896905963725807169603785877690472662350248377253138496198643065740191283746435307066338910398475410469359106513872974315696914589410915404567439) (81953334553940725716595280559897159248966524800868964241942340600898742091733312072731024596848614119439246810780846618768104627660015739072624440535813529272320) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (81953334553940725716595280559897159248966524800868964241942340600898742091733312072731024596848614119439246810780846618768104627660015739072624440535813529272320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (40976667276970362858297640279948579624483262400434482120971170300449371045866656036365512298424307059719623405390423309384052313830007869536312220267906764636160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (413896905963725807169603785877690472662350248377253138496198643065740191283746435307066338910398475410469359106513872974315696914589410915404567439 : Int) * (40976667276970362858297640279948579624483262400434482120971170300449371045866656036365512298424307059719623405390423309384052313830007869536312220267906764636160 : Int) = (413896905963725807169603785877690472662350248377253138496198643065740191283746435307066338910398475410469359106513872974315696914589410915404567439 : Int) * 1 * 81953334553940725716595280559897159248966524800868964241942340600898742091733312072731024596848614119439246810780846618768104627660015739072624440535813529272320 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS000G000082P05LogY * q11EdgeS000G000082P05LogP6) / ((1 : Rat) - (q11EdgeS000G000082P05LogY ^ 2)))) = N3.frac (413896905963725807169603785877690472662350248377253138496198643065740191283746435307066338910398475410469359106513872974315696914589410915404567439) (40976667276970362858297640279948579624483262400434482120971170300449371045866656036365512298424307059719623405390423309384052313830007869536312220267906764636160) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge60 : (q11EdgeS000G000082P05LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS000G000082P05LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge61 : (q11EdgeS000G000082P05LogK : Rat) = N3.frac (1) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS000G000082P05LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((80579962941 : Int) * 1099511627776 - (1289279407055 : Int) * 68719476736) * (1099511627776 : Int) = (1 : Int) * 68719476736 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS000G000082P05LogUp - q11EdgeS000G000082P05LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1289279407055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1289279407055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1289279407055 : Int) = (1 : Int) * 1099511627776 * (1289279407055 : Int) := rfl
  have hBridge76 : ((q11EdgeS000G000082P05LogUp - q11EdgeS000G000082P05LogDown) / q11EdgeS000G000082P05LogDown) = N3.frac (1) (1289279407055) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (1854809194009439670827036751062671163232578610265311712932209439215700872199314925612444317705145944168506075900798451183528801246434212645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (40976667276970362858297640279948579624483262400434482120971170300449371045866656036365512298424307059719623405390423309384052313830007869536312220267906764636160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (3155203380326717940088918301556040631085211204833455123314780113134601570531732514800144446978671643598411002215062594822572028164910605954296040960628820876984320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((295317816955657928496205679432055577730641062183324740307683576149536029383879973168372390522819195586754724116375796726320301308431384952 : Int) * 40976667276970362858297640279948579624483262400434482120971170300449371045866656036365512298424307059719623405390423309384052313830007869536312220267906764636160 - (413896905963725807169603785877690472662350248377253138496198643065740191283746435307066338910398475410469359106513872974315696914589410915404567439 : Int) * 1854809194009439670827036751062671163232578610265311712932209439215700872199314925612444317705145944168506075900798451183528801246434212645) * (3155203380326717940088918301556040631085211204833455123314780113134601570531732514800144446978671643598411002215062594822572028164910605954296040960628820876984320 : Int) = (502363141900836178065435442734530948331978198384501282397936861192757305330455329126341706150488559530068557151825406225353322167496513119434548630366147570949629 : Int) * 1854809194009439670827036751062671163232578610265311712932209439215700872199314925612444317705145944168506075900798451183528801246434212645 * 40976667276970362858297640279948579624483262400434482120971170300449371045866656036365512298424307059719623405390423309384052313830007869536312220267906764636160 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS000G000082P05LogY * q11EdgeS000G000082P05LogH0)) - ((2 : Rat) * ((q11EdgeS000G000082P05LogY * q11EdgeS000G000082P05LogP6) / ((1 : Rat) - (q11EdgeS000G000082P05LogY ^ 2))))) = N3.frac (502363141900836178065435442734530948331978198384501282397936861192757305330455329126341706150488559530068557151825406225353322167496513119434548630366147570949629) (3155203380326717940088918301556040631085211204833455123314780113134601570531732514800144446978671643598411002215062594822572028164910605954296040960628820876984320) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS000G000082P05LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (3155203380326717940088918301556040631085211204833455123314780113134601570531732514800144446978671643598411002215062594822572028164910605954296040960628820876984320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (300903642685577196129695730357746184452553863986344826060750972093067318967030765037550396631114162788239574643617877466447069946757374377660373779356844032000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((502363141900836178065435442734530948331978198384501282397936861192757305330455329126341706150488559530068557151825406225353322167496513119434548630366147570949629 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 3155203380326717940088918301556040631085211204833455123314780113134601570531732514800144446978671643598411002215062594822572028164910605954296040960628820876984320) * (300903642685577196129695730357746184452553863986344826060750972093067318967030765037550396631114162788239574643617877466447069946757374377660373779356844032000000000000000000000 : Int) = (256479594141722634312065746328703341540502926679386673675860723868347719717652279324986954248739313479999431618931388213629915320666586982280365587293030262439141114527554927469 : Int) * 3155203380326717940088918301556040631085211204833455123314780113134601570531732514800144446978671643598411002215062594822572028164910605954296040960628820876984320 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS000G000082P05LogY * q11EdgeS000G000082P05LogH0)) - ((2 : Rat) * ((q11EdgeS000G000082P05LogY * q11EdgeS000G000082P05LogP6) / ((1 : Rat) - (q11EdgeS000G000082P05LogY ^ 2))))) + ((q11EdgeS000G000082P05LogK : Rat) * L2.lo)) = N3.frac (256479594141722634312065746328703341540502926679386673675860723868347719717652279324986954248739313479999431618931388213629915320666586982280365587293030262439141114527554927469) (300903642685577196129695730357746184452553863986344826060750972093067318967030765037550396631114162788239574643617877466447069946757374377660373779356844032000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (1854809194009439670827036751062671163232578610265311712932209439215700872199314925612444317705145944168506075900798451183528801246434212645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (40976667276970362858297640279948579624483262400434482120971170300449371045866656036365512298424307059719623405390423309384052313830007869536312220267906764636160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (631040676065343588017783660311208126217042240966691024662956022626920314106346502960028889395734328719682200443012518964514405632982121190859208192125764175396864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((295317816955657928496205679432055577730641062183324740307683576149536029383879973168372390522819195586754724116375796726320301308431384952 : Int) * 40976667276970362858297640279948579624483262400434482120971170300449371045866656036365512298424307059719623405390423309384052313830007869536312220267906764636160 + (413896905963725807169603785877690472662350248377253138496198643065740191283746435307066338910398475410469359106513872974315696914589410915404567439 : Int) * 1854809194009439670827036751062671163232578610265311712932209439215700872199314925612444317705145944168506075900798451183528801246434212645) * (631040676065343588017783660311208126217042240966691024662956022626920314106346502960028889395734328719682200443012518964514405632982121190859208192125764175396864 : Int) = (100472628380179983637790771301767013463000672543458256867237391635217143984297490623159880620305169549252151703407723701331145060786911547351879079929423974867047 : Int) * 1854809194009439670827036751062671163232578610265311712932209439215700872199314925612444317705145944168506075900798451183528801246434212645 * 40976667276970362858297640279948579624483262400434482120971170300449371045866656036365512298424307059719623405390423309384052313830007869536312220267906764636160 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS000G000082P05LogY * q11EdgeS000G000082P05LogH0)) + ((2 : Rat) * ((q11EdgeS000G000082P05LogY * q11EdgeS000G000082P05LogP6) / ((1 : Rat) - (q11EdgeS000G000082P05LogY ^ 2))))) = N3.frac (100472628380179983637790771301767013463000672543458256867237391635217143984297490623159880620305169549252151703407723701331145060786911547351879079929423974867047) (631040676065343588017783660311208126217042240966691024662956022626920314106346502960028889395734328719682200443012518964514405632982121190859208192125764175396864) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (631040676065343588017783660311208126217042240966691024662956022626920314106346502960028889395734328719682200443012518964514405632982121190859208192125764175396864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1289279407055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (3155203380326717940088918301556040631085211204833455123314780113134601570531732514800144446978671643598411002215062594822572028164910605954296040960628820876984320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((100472628380179983637790771301767013463000672543458256867237391635217143984297490623159880620305169549252151703407723701331145060786911547351879079929423974867047 : Int) * 1289279407055 + (1 : Int) * 631040676065343588017783660311208126217042240966691024662956022626920314106346502960028889395734328719682200443012518964514405632982121190859208192125764175396864) * (3155203380326717940088918301556040631085211204833455123314780113134601570531732514800144446978671643598411002215062594822572028164910605954296040960628820876984320 : Int) = (502363141903347179320296908029291913072977153199463045828002989517742678838030101989521689140292476952839334573699848743073125036605239447933289230280320921248259 : Int) * 631040676065343588017783660311208126217042240966691024662956022626920314106346502960028889395734328719682200443012518964514405632982121190859208192125764175396864 * 1289279407055 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS000G000082P05LogY * q11EdgeS000G000082P05LogH0)) + ((2 : Rat) * ((q11EdgeS000G000082P05LogY * q11EdgeS000G000082P05LogP6) / ((1 : Rat) - (q11EdgeS000G000082P05LogY ^ 2))))) + ((q11EdgeS000G000082P05LogUp - q11EdgeS000G000082P05LogDown) / q11EdgeS000G000082P05LogDown)) = N3.frac (502363141903347179320296908029291913072977153199463045828002989517742678838030101989521689140292476952839334573699848743073125036605239447933289230280320921248259) (3155203380326717940088918301556040631085211204833455123314780113134601570531732514800144446978671643598411002215062594822572028164910605954296040960628820876984320) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS000G000082P05LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (3155203380326717940088918301556040631085211204833455123314780113134601570531732514800144446978671643598411002215062594822572028164910605954296040960628820876984320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (300903642685577196129695730357746184452553863986344826060750972093067318967030765037550396631114162788239574643617877466447069946757374377660373779356844032000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((502363141903347179320296908029291913072977153199463045828002989517742678838030101989521689140292476952839334573699848743073125036605239447933289230280320921248259 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 3155203380326717940088918301556040631085211204833455123314780113134601570531732514800144446978671643598411002215062594822572028164910605954296040960628820876984320) * (300903642685577196129695730357746184452553863986344826060750972093067318967030765037550396631114162788239574643617877466447069946757374377660373779356844032000000000000000000000 : Int) = (256479594141962102052889174356341555907519516141334859030203312248190366185899650328740099901542319646225906559122000449778579210677782062400577439183506866543462216761501615251 : Int) * 3155203380326717940088918301556040631085211204833455123314780113134601570531732514800144446978671643598411002215062594822572028164910605954296040960628820876984320 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS000G000082P05LogY * q11EdgeS000G000082P05LogH0)) + ((2 : Rat) * ((q11EdgeS000G000082P05LogY * q11EdgeS000G000082P05LogP6) / ((1 : Rat) - (q11EdgeS000G000082P05LogY ^ 2))))) + ((q11EdgeS000G000082P05LogUp - q11EdgeS000G000082P05LogDown) / q11EdgeS000G000082P05LogDown)) + ((q11EdgeS000G000082P05LogK : Rat) * L2.hi)) = N3.frac (256479594141962102052889174356341555907519516141334859030203312248190366185899650328740099901542319646225906559122000449778579210677782062400577439183506866543462216761501615251) (300903642685577196129695730357746184452553863986344826060750972093067318967030765037550396631114162788239574643617877466447069946757374377660373779356844032000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (300903642685577196129695730357746184452553863986344826060750972093067318967030765037550396631114162788239574643617877466447069946757374377660373779356844032000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (937184719763 : Int) * 300903642685577196129695730357746184452553863986344826060750972093067318967030765037550396631114162788239574643617877466447069946757374377660373779356844032000000000000000000000 ≤ (256479594141722634312065746328703341540502926679386673675860723868347719717652279324986954248739313479999431618931388213629915320666586982280365587293030262439141114527554927469 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 144738012450017445222937396159651757239026168237874903981527949123206593856869937275575821122245804400712502578539340550890829580062507292556856848069514553558759506689805778944 rfl
  have hInt114 : (256479594141722634312065746328703341540502926679386673675860723868347719717652279324986954248739313479999431618931388213629915320666586982280365587293030262439141114527554927469 : Int) * 1099511627776 < ((937184719763 : Int)+1) * 300903642685577196129695730357746184452553863986344826060750972093067318967030765037550396631114162788239574643617877466447069946757374377660373779356844032000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 156165630235559750906758334198094427213527695748469922079223022969860725110160827761974575508868358387527072065078536915556240366694867085103516931287329478441240493310194221055 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS000G000082P05LogY * q11EdgeS000G000082P05LogH0)) - ((2 : Rat) * ((q11EdgeS000G000082P05LogY * q11EdgeS000G000082P05LogP6) / ((1 : Rat) - (q11EdgeS000G000082P05LogY ^ 2))))) + ((q11EdgeS000G000082P05LogK : Rat) * L2.lo))) = N3.frac (937184719763) 1099511627776 := root129_rdn_cert (937184719763 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (300903642685577196129695730357746184452553863986344826060750972093067318967030765037550396631114162788239574643617877466447069946757374377660373779356844032000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((937184719765 : Int)-1) * 300903642685577196129695730357746184452553863986344826060750972093067318967030765037550396631114162788239574643617877466447069946757374377660373779356844032000000000000000000000 < (256479594141962102052889174356341555907519516141334859030203312248190366185899650328740099901542319646225906559122000449778579210677782062400577439183506866543462216761501615251 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 107131935277048886358115861302345336889049595374112777802707782076503665059043354231876871384968338567925231416762205918165089039362003944961836919899488154191992154680276811775 rfl
  have hInt118 : (256479594141962102052889174356341555907519516141334859030203312248190366185899650328740099901542319646225906559122000449778579210677782062400577439183506866543462216761501615251 : Int) * 1099511627776 ≤ (937184719765 : Int) * 300903642685577196129695730357746184452553863986344826060750972093067318967030765037550396631114162788239574643617877466447069946757374377660373779356844032000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 193771707408528309771579869055400847563504268612232048258043190016563653907987410805673525246145824220314343226855671548281980907395370432698536859457355877808007845319723188224 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS000G000082P05LogY * q11EdgeS000G000082P05LogH0)) + ((2 : Rat) * ((q11EdgeS000G000082P05LogY * q11EdgeS000G000082P05LogP6) / ((1 : Rat) - (q11EdgeS000G000082P05LogY ^ 2))))) + ((q11EdgeS000G000082P05LogUp - q11EdgeS000G000082P05LogDown) / q11EdgeS000G000082P05LogDown)) + ((q11EdgeS000G000082P05LogK : Rat) * L2.hi))) = N3.frac (937184719765) 1099511627776 := root129_rup_cert (937184719765 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS000G000082P05LogPositive.lo = N3.frac (937184719763) (1099511627776) := rfl
  have hBridge121 : q11EdgeS000G000082P05LogPositive.hi = N3.frac (937184719765) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (937184719763 : Int) * 1099511627776 = (937184719763 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS000G000082P05LogY * q11EdgeS000G000082P05LogH0)) - ((2 : Rat) * ((q11EdgeS000G000082P05LogY * q11EdgeS000G000082P05LogP6) / ((1 : Rat) - (q11EdgeS000G000082P05LogY ^ 2))))) + ((q11EdgeS000G000082P05LogK : Rat) * L2.lo))) = q11EdgeS000G000082P05LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (937184719765 : Int) * 1099511627776 = (937184719765 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS000G000082P05LogY * q11EdgeS000G000082P05LogH0)) + ((2 : Rat) * ((q11EdgeS000G000082P05LogY * q11EdgeS000G000082P05LogP6) / ((1 : Rat) - (q11EdgeS000G000082P05LogY ^ 2))))) + ((q11EdgeS000G000082P05LogUp - q11EdgeS000G000082P05LogDown) / q11EdgeS000G000082P05LogDown)) + ((q11EdgeS000G000082P05LogK : Rat) * L2.hi))) = q11EdgeS000G000082P05LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS000G000082P05LogValue : QI := ⟨((937184719763 : Rat) / 1099511627776), ((937184719765 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G000082P05LogValue_exact : logI q11EdgeS000G000082P05LogArgument = q11EdgeS000G000082P05LogValue := by
  refine q11LogI082_exact q11EdgeS000G000082P05LogArgument q11EdgeS000G000082P05LogK q11EdgeS000G000082P05LogPositive q11EdgeS000G000082P05LogValue q11EdgeS000G000082P05LogK_exact q11EdgeS000G000082P05LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G000082P05LogArgument = N3.frac (23451862694492396602221718810704001339769) (10000002941368516791186979656457506250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (10000002941368516791186979656457506250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10000002941368516791186979656457506249999 rfl
  have hInt7 : (0 : Int) * 10000002941368516791186979656457506250000 < (23451862694492396602221718810704001339769 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23451862694492396602221718810704001339768 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G000082P05LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G000082P05LogPositive.lo = N3.frac (937184719763) (1099511627776) := rfl
  have hBridge10 : q11EdgeS000G000082P05LogPositive.hi = N3.frac (937184719765) (1099511627776) := rfl
  have hBridge11 : q11EdgeS000G000082P05LogValue.lo = N3.frac (937184719763) (1099511627776) := rfl
  have hBridge12 : q11EdgeS000G000082P05LogValue.hi = N3.frac (937184719765) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (937184719763 : Int) * 1099511627776 = (937184719763 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS000G000082P05LogPositive.lo = q11EdgeS000G000082P05LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (937184719765 : Int) * 1099511627776 = (937184719765 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS000G000082P05LogPositive.hi = q11EdgeS000G000082P05LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G000082P05AtanMagnitude : Rat := ((153139984922546091637 : Rat) / 87820355000000000)
def q11EdgeS000G000082P05AtanReduced : Rat := ((87820355000000000 : Rat) / 153139984922546091637)
def q11EdgeS000G000082P05AtanRatio : Rat := ((87820355000000000 : Rat) / 153139984922546091637)
def q11EdgeS000G000082P05AtanDown : Rat := ((315265479 : Rat) / 549755813888)
def q11EdgeS000G000082P05AtanUp : Rat := ((630530959 : Rat) / 1099511627776)
def q11EdgeS000G000082P05AtanIndex : Nat := 0
theorem q11EdgeS000G000082P05AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G000082P05AtanArgument = q11EdgeS000G000082P05AtanMagnitude := by
  have hBridge1 : q11EdgeS000G000082P05AtanArgument = N3.frac (153139984922546091637) (87820355000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (87820355000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 87820354999999999 rfl
  have hInt5 : (0 : Int) * 87820355000000000 ≤ (153139984922546091637 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 153139984922546091637 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G000082P05AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G000082P05AtanMagnitude = N3.frac (153139984922546091637) (87820355000000000) := rfl
  have hInt8 : (87820355000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (87820355000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (153139984922546091637 : Int) * 87820355000000000 = (153139984922546091637 : Int) * 87820355000000000 := rfl
  have hBridge11 : q11EdgeS000G000082P05AtanArgument = q11EdgeS000G000082P05AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G000082P05AtanReduced_exact : q11AtanPArg082 q11EdgeS000G000082P05AtanMagnitude = q11EdgeS000G000082P05AtanReduced := by
  have hBridge1 : q11EdgeS000G000082P05AtanMagnitude = N3.frac (153139984922546091637) (87820355000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (87820355000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 87820354999999999 rfl
  have hInt5 : (1 : Int) * 87820355000000000 < (153139984922546091637 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 153052164567546091636 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G000082P05AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (87820355000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (153139984922546091637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (153139984922546091637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 87820355000000000 * (153139984922546091637 : Int) = (87820355000000000 : Int) * 1 * (153139984922546091637 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G000082P05AtanMagnitude) = N3.frac (87820355000000000) (153139984922546091637) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G000082P05AtanReduced = N3.frac (87820355000000000) (153139984922546091637) := rfl
  have hInt14 : (153139984922546091637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (153139984922546091637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (87820355000000000 : Int) * 153139984922546091637 = (87820355000000000 : Int) * 153139984922546091637 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G000082P05AtanMagnitude) = q11EdgeS000G000082P05AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G000082P05AtanIndex_exact : atIdx q11EdgeS000G000082P05AtanReduced = q11EdgeS000G000082P05AtanIndex := by
  have hBridge1 : q11EdgeS000G000082P05AtanReduced = N3.frac (87820355000000000) (153139984922546091637) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (153139984922546091637 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 153139984922546091636 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (87820355000000000 : Int) * 8 < (1 : Int) * 153139984922546091637 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 152437422082546091636 rfl
  have hBridge13 : q11EdgeS000G000082P05AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G000082P05AtanIndex]
theorem q11EdgeS000G000082P05AtanRatio_exact : (q11EdgeS000G000082P05AtanReduced - (q11EdgeS000G000082P05AtanIndex : Rat) / 4) / (1 + q11EdgeS000G000082P05AtanReduced * ((q11EdgeS000G000082P05AtanIndex : Rat) / 4)) = q11EdgeS000G000082P05AtanRatio := by
  have hBridge1 : q11EdgeS000G000082P05AtanReduced = N3.frac (87820355000000000) (153139984922546091637) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G000082P05AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G000082P05AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G000082P05AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G000082P05AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (153139984922546091637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (153139984922546091637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((87820355000000000 : Int) * 1 - (0 : Int) * 153139984922546091637) * (153139984922546091637 : Int) = (87820355000000000 : Int) * 153139984922546091637 * 1 := rfl
  have hBridge16 : (q11EdgeS000G000082P05AtanReduced - ((q11EdgeS000G000082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (87820355000000000) (153139984922546091637) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (153139984922546091637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (87820355000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 153139984922546091637 * 1 := rfl
  have hBridge22 : (q11EdgeS000G000082P05AtanReduced * ((q11EdgeS000G000082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G000082P05AtanReduced * ((q11EdgeS000G000082P05AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (153139984922546091637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (153139984922546091637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (87820355000000000 : Int) * 1 * (153139984922546091637 : Int) = (87820355000000000 : Int) * 153139984922546091637 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G000082P05AtanReduced - ((q11EdgeS000G000082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G000082P05AtanReduced * ((q11EdgeS000G000082P05AtanIndex : Rat) / (4 : Rat))))) = N3.frac (87820355000000000) (153139984922546091637) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G000082P05AtanRatio = N3.frac (87820355000000000) (153139984922546091637) := rfl
  have hInt35 : (153139984922546091637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (153139984922546091637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (87820355000000000 : Int) * 153139984922546091637 = (87820355000000000 : Int) * 153139984922546091637 := rfl
  have hBridge38 : ((q11EdgeS000G000082P05AtanReduced - ((q11EdgeS000G000082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G000082P05AtanReduced * ((q11EdgeS000G000082P05AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G000082P05AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G000082P05AtanDown_exact : rdn q11EdgeS000G000082P05AtanRatio = q11EdgeS000G000082P05AtanDown := by
  have hBridge1 : q11EdgeS000G000082P05AtanRatio = N3.frac (87820355000000000) (153139984922546091637) := rfl
  have hInt2 : 0 < (153139984922546091637 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (630530958 : Int) * 153139984922546091637 ≤ (87820355000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 76597637520966601754 rfl
  have hInt4 : (87820355000000000 : Int) * 1099511627776 < ((630530958 : Int)+1) * 153139984922546091637 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 76542347401579489882 rfl
  have hBridge5 : (rdn q11EdgeS000G000082P05AtanRatio) = N3.frac (630530958) 1099511627776 := root129_rdn_cert (630530958 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G000082P05AtanDown = N3.frac (315265479) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (630530958 : Int) * 549755813888 = (315265479 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G000082P05AtanRatio) = q11EdgeS000G000082P05AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G000082P05AtanUp_exact : rup q11EdgeS000G000082P05AtanRatio = q11EdgeS000G000082P05AtanUp := by
  have hBridge1 : q11EdgeS000G000082P05AtanRatio = N3.frac (87820355000000000) (153139984922546091637) := rfl
  have hInt2 : 0 < (153139984922546091637 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((630530959 : Int)-1) * 153139984922546091637 < (87820355000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 76597637520966601753 rfl
  have hInt4 : (87820355000000000 : Int) * 1099511627776 ≤ (630530959 : Int) * 153139984922546091637 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 76542347401579489883 rfl
  have hBridge5 : (rup q11EdgeS000G000082P05AtanRatio) = N3.frac (630530959) 1099511627776 := root129_rup_cert (630530959 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G000082P05AtanUp = N3.frac (630530959) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (630530959 : Int) * 1099511627776 = (630530959 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G000082P05AtanRatio) = q11EdgeS000G000082P05AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G000082P05AtanH0 : Rat := ((970865326252391852039739664521936132865281995170320077187031457553657516117699798138172879428164697415885152744308146573 : Rat) / (385 * 2 ^ 390))
def q11EdgeS000G000082P05AtanH1 : Rat := ((3212323619394508458594699015364229825024932859269502297865786659641707781733628833101209222629161 : Rat) / (1155 * 2 ^ 312))
def q11EdgeS000G000082P05AtanH2 : Rat := ((2125737375473353006307575717834512524369684315414141213157898314233495213 : Rat) / (385 * 2 ^ 234))
def q11EdgeS000G000082P05AtanH3 : Rat := ((1004782118660572209314167709883092192347356842151 : Rat) / (77 * 2 ^ 156))
def q11EdgeS000G000082P05AtanH4 : Rat := ((3324545109409329988547015 : Rat) / (99 * 2 ^ 78))
def q11EdgeS000G000082P05AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G000082P05AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G000082P05AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G000082P05AtanP1 : Rat := ((99392322249099441 : Rat) / (1 * 2 ^ 78))
def q11EdgeS000G000082P05AtanP2 : Rat := ((9878833722068827761834535506512481 : Rat) / (1 * 2 ^ 156))
def q11EdgeS000G000082P05AtanP3 : Rat := ((981880224749135392966091822781985537737792876623121 : Rat) / (1 * 2 ^ 234))
def q11EdgeS000G000082P05AtanP4 : Rat := ((97591355708284249313246325152682847375841523483200125217563408775361 : Rat) / (1 * 2 ^ 312))
def q11EdgeS000G000082P05AtanP5 : Rat := ((9699831475284278328636223187926446221094032654623228840317906463243354686238919673201 : Rat) / (1 * 2 ^ 390))
def q11EdgeS000G000082P05AtanP6 : Rat := ((964088775753412631464952363709949343586376988677912692278956311298833435619074372397773845760271780641 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS000G000082P05AtanH6_exact : hsum (-q11EdgeS000G000082P05AtanDown ^ 2) 6 0 = q11EdgeS000G000082P05AtanH6 := by
  have hBridge1 : q11EdgeS000G000082P05AtanDown = N3.frac (315265479) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (315265479 : Int) * (315265479 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (99392322249099441 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G000082P05AtanDown * q11EdgeS000G000082P05AtanDown) = N3.frac (99392322249099441) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G000082P05AtanDown ^ 2) = (q11EdgeS000G000082P05AtanDown * q11EdgeS000G000082P05AtanDown) := pow_two q11EdgeS000G000082P05AtanDown
  have hBridge8 : (q11EdgeS000G000082P05AtanDown ^ 2) = N3.frac (99392322249099441) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G000082P05AtanDown ^ 2)) = N3.frac (-99392322249099441) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (99392322249099441) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G000082P05AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G000082P05AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G000082P05AtanH5_exact : hsum (-q11EdgeS000G000082P05AtanDown ^ 2) 5 1 = q11EdgeS000G000082P05AtanH5 := by
  have hBridge1 : q11EdgeS000G000082P05AtanDown = N3.frac (315265479) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (315265479 : Int) * (315265479 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (99392322249099441 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G000082P05AtanDown * q11EdgeS000G000082P05AtanDown) = N3.frac (99392322249099441) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G000082P05AtanDown ^ 2) = (q11EdgeS000G000082P05AtanDown * q11EdgeS000G000082P05AtanDown) := pow_two q11EdgeS000G000082P05AtanDown
  have hBridge8 : (q11EdgeS000G000082P05AtanDown ^ 2) = N3.frac (99392322249099441) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G000082P05AtanDown ^ 2)) = N3.frac (-99392322249099441) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (99392322249099441) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G000082P05AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G000082P05AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-99392322249099441 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G000082P05AtanDown ^ 2)) * q11EdgeS000G000082P05AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G000082P05AtanDown ^ 2)) * q11EdgeS000G000082P05AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G000082P05AtanDown ^ 2)) * q11EdgeS000G000082P05AtanH6)) = q11EdgeS000G000082P05AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G000082P05AtanDown ^ 2) 5 0 q11EdgeS000G000082P05AtanH6 q11EdgeS000G000082P05AtanH5 q11EdgeS000G000082P05AtanH6_exact hBridge33
private theorem root158SharedFracBridge_0974919a049c1300 : q11EdgeS000G000082P05AtanH4 = N3.frac (3324545109409329988547015) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS000G000082P05AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G000082P05AtanH4_exact : hsum (-q11EdgeS000G000082P05AtanDown ^ 2) 4 2 = q11EdgeS000G000082P05AtanH4 := by
  have hBridge1 : q11EdgeS000G000082P05AtanDown = N3.frac (315265479) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (315265479 : Int) * (315265479 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (99392322249099441 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G000082P05AtanDown * q11EdgeS000G000082P05AtanDown) = N3.frac (99392322249099441) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G000082P05AtanDown ^ 2) = (q11EdgeS000G000082P05AtanDown * q11EdgeS000G000082P05AtanDown) := pow_two q11EdgeS000G000082P05AtanDown
  have hBridge8 : (q11EdgeS000G000082P05AtanDown ^ 2) = N3.frac (99392322249099441) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G000082P05AtanDown ^ 2)) = N3.frac (-99392322249099441) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (99392322249099441) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G000082P05AtanH4 = N3.frac (3324545109409329988547015) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_0974919a049c1300
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G000082P05AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-99392322249099441 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-99392322249099441 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G000082P05AtanDown ^ 2)) * q11EdgeS000G000082P05AtanH5) = N3.frac (-99392322249099441) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-99392322249099441 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3324545109409329988547015 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G000082P05AtanDown ^ 2)) * q11EdgeS000G000082P05AtanH5)) = N3.frac (3324545109409329988547015) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3324545109409329988547015 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3324545109409329988547015 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G000082P05AtanDown ^ 2)) * q11EdgeS000G000082P05AtanH5)) = q11EdgeS000G000082P05AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G000082P05AtanDown ^ 2) 4 1 q11EdgeS000G000082P05AtanH5 q11EdgeS000G000082P05AtanH4 q11EdgeS000G000082P05AtanH5_exact hBridge33
private theorem root158SharedFracBridge_e1372d3ca5e81e28 : q11EdgeS000G000082P05AtanH3 = N3.frac (1004782118660572209314167709883092192347356842151) (((77 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS000G000082P05AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G000082P05AtanH3_exact : hsum (-q11EdgeS000G000082P05AtanDown ^ 2) 3 3 = q11EdgeS000G000082P05AtanH3 := by
  have hBridge1 : q11EdgeS000G000082P05AtanDown = N3.frac (315265479) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (315265479 : Int) * (315265479 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (99392322249099441 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G000082P05AtanDown * q11EdgeS000G000082P05AtanDown) = N3.frac (99392322249099441) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G000082P05AtanDown ^ 2) = (q11EdgeS000G000082P05AtanDown * q11EdgeS000G000082P05AtanDown) := pow_two q11EdgeS000G000082P05AtanDown
  have hBridge8 : (q11EdgeS000G000082P05AtanDown ^ 2) = N3.frac (99392322249099441) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G000082P05AtanDown ^ 2)) = N3.frac (-99392322249099441) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (99392322249099441) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G000082P05AtanH3 = N3.frac (1004782118660572209314167709883092192347356842151) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_e1372d3ca5e81e28
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G000082P05AtanH4 = N3.frac (3324545109409329988547015) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_0974919a049c1300
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-99392322249099441 : Int) * (3324545109409329988547015 : Int) * (((11 * 2 ^ 156 : Nat) : Int) : Int) = (-36714917649564409373229907483380870968735 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G000082P05AtanDown ^ 2)) * q11EdgeS000G000082P05AtanH4) = N3.frac (-36714917649564409373229907483380870968735) (((11 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 156 : Nat) : Int) + (-36714917649564409373229907483380870968735 : Int) * 7) * (((77 * 2 ^ 156 : Nat) : Int) : Int) = (1004782118660572209314167709883092192347356842151 : Int) * 7 * ((11 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G000082P05AtanDown ^ 2)) * q11EdgeS000G000082P05AtanH4)) = N3.frac (1004782118660572209314167709883092192347356842151) (((77 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (1004782118660572209314167709883092192347356842151 : Int) * ((77 * 2 ^ 156 : Nat) : Int) = (1004782118660572209314167709883092192347356842151 : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G000082P05AtanDown ^ 2)) * q11EdgeS000G000082P05AtanH4)) = q11EdgeS000G000082P05AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G000082P05AtanDown ^ 2) 3 2 q11EdgeS000G000082P05AtanH4 q11EdgeS000G000082P05AtanH3 q11EdgeS000G000082P05AtanH4_exact hBridge33
private theorem root158SharedFracBridge_e06f337757907224 : q11EdgeS000G000082P05AtanH2 = N3.frac (2125737375473353006307575717834512524369684315414141213157898314233495213) (((385 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS000G000082P05AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G000082P05AtanH2_exact : hsum (-q11EdgeS000G000082P05AtanDown ^ 2) 2 4 = q11EdgeS000G000082P05AtanH2 := by
  have hBridge1 : q11EdgeS000G000082P05AtanDown = N3.frac (315265479) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (315265479 : Int) * (315265479 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (99392322249099441 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G000082P05AtanDown * q11EdgeS000G000082P05AtanDown) = N3.frac (99392322249099441) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G000082P05AtanDown ^ 2) = (q11EdgeS000G000082P05AtanDown * q11EdgeS000G000082P05AtanDown) := pow_two q11EdgeS000G000082P05AtanDown
  have hBridge8 : (q11EdgeS000G000082P05AtanDown ^ 2) = N3.frac (99392322249099441) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G000082P05AtanDown ^ 2)) = N3.frac (-99392322249099441) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (99392322249099441) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G000082P05AtanH2 = N3.frac (2125737375473353006307575717834512524369684315414141213157898314233495213) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_e06f337757907224
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G000082P05AtanH3 = N3.frac (1004782118660572209314167709883092192347356842151) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_e1372d3ca5e81e28
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-99392322249099441 : Int) * (1004782118660572209314167709883092192347356842151 : Int) * (((77 * 2 ^ 234 : Nat) : Int) : Int) = (-99867628128044465817549362262997051449602867569166431829339337591 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G000082P05AtanDown ^ 2)) * q11EdgeS000G000082P05AtanH3) = N3.frac (-99867628128044465817549362262997051449602867569166431829339337591) (((77 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 234 : Nat) : Int) + (-99867628128044465817549362262997051449602867569166431829339337591 : Int) * 5) * (((385 * 2 ^ 234 : Nat) : Int) : Int) = (2125737375473353006307575717834512524369684315414141213157898314233495213 : Int) * 5 * ((77 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G000082P05AtanDown ^ 2)) * q11EdgeS000G000082P05AtanH3)) = N3.frac (2125737375473353006307575717834512524369684315414141213157898314233495213) (((385 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (2125737375473353006307575717834512524369684315414141213157898314233495213 : Int) * ((385 * 2 ^ 234 : Nat) : Int) = (2125737375473353006307575717834512524369684315414141213157898314233495213 : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G000082P05AtanDown ^ 2)) * q11EdgeS000G000082P05AtanH3)) = q11EdgeS000G000082P05AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G000082P05AtanDown ^ 2) 2 3 q11EdgeS000G000082P05AtanH3 q11EdgeS000G000082P05AtanH2 q11EdgeS000G000082P05AtanH3_exact hBridge33
private theorem root158SharedFracBridge_de4895e808fa4c14 : q11EdgeS000G000082P05AtanH1 = N3.frac (3212323619394508458594699015364229825024932859269502297865786659641707781733628833101209222629161) (((1155 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS000G000082P05AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G000082P05AtanH1_exact : hsum (-q11EdgeS000G000082P05AtanDown ^ 2) 1 5 = q11EdgeS000G000082P05AtanH1 := by
  have hBridge1 : q11EdgeS000G000082P05AtanDown = N3.frac (315265479) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (315265479 : Int) * (315265479 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (99392322249099441 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G000082P05AtanDown * q11EdgeS000G000082P05AtanDown) = N3.frac (99392322249099441) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G000082P05AtanDown ^ 2) = (q11EdgeS000G000082P05AtanDown * q11EdgeS000G000082P05AtanDown) := pow_two q11EdgeS000G000082P05AtanDown
  have hBridge8 : (q11EdgeS000G000082P05AtanDown ^ 2) = N3.frac (99392322249099441) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G000082P05AtanDown ^ 2)) = N3.frac (-99392322249099441) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (99392322249099441) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G000082P05AtanH1 = N3.frac (3212323619394508458594699015364229825024932859269502297865786659641707781733628833101209222629161) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_de4895e808fa4c14
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G000082P05AtanH2 = N3.frac (2125737375473353006307575717834512524369684315414141213157898314233495213) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_e06f337757907224
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-99392322249099441 : Int) * (2125737375473353006307575717834512524369684315414141213157898314233495213 : Int) * (((385 * 2 ^ 312 : Nat) : Int) : Int) = (-211281974240002396365809941053275596912935310843979127127790725784247054206360587034475933 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G000082P05AtanDown ^ 2)) * q11EdgeS000G000082P05AtanH2) = N3.frac (-211281974240002396365809941053275596912935310843979127127790725784247054206360587034475933) (((385 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 312 : Nat) : Int) + (-211281974240002396365809941053275596912935310843979127127790725784247054206360587034475933 : Int) * 3) * (((1155 * 2 ^ 312 : Nat) : Int) : Int) = (3212323619394508458594699015364229825024932859269502297865786659641707781733628833101209222629161 : Int) * 3 * ((385 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G000082P05AtanDown ^ 2)) * q11EdgeS000G000082P05AtanH2)) = N3.frac (3212323619394508458594699015364229825024932859269502297865786659641707781733628833101209222629161) (((1155 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (3212323619394508458594699015364229825024932859269502297865786659641707781733628833101209222629161 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) = (3212323619394508458594699015364229825024932859269502297865786659641707781733628833101209222629161 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G000082P05AtanDown ^ 2)) * q11EdgeS000G000082P05AtanH2)) = q11EdgeS000G000082P05AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G000082P05AtanDown ^ 2) 1 4 q11EdgeS000G000082P05AtanH2 q11EdgeS000G000082P05AtanH1 q11EdgeS000G000082P05AtanH2_exact hBridge33
private theorem root158SharedFracBridge_80072318dd926fc4 : q11EdgeS000G000082P05AtanH0 = N3.frac (970865326252391852039739664521936132865281995170320077187031457553657516117699798138172879428164697415885152744308146573) (((385 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS000G000082P05AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G000082P05AtanH0_exact : hsum (-q11EdgeS000G000082P05AtanDown ^ 2) 0 6 = q11EdgeS000G000082P05AtanH0 := by
  have hBridge1 : q11EdgeS000G000082P05AtanDown = N3.frac (315265479) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (315265479 : Int) * (315265479 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (99392322249099441 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G000082P05AtanDown * q11EdgeS000G000082P05AtanDown) = N3.frac (99392322249099441) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G000082P05AtanDown ^ 2) = (q11EdgeS000G000082P05AtanDown * q11EdgeS000G000082P05AtanDown) := pow_two q11EdgeS000G000082P05AtanDown
  have hBridge8 : (q11EdgeS000G000082P05AtanDown ^ 2) = N3.frac (99392322249099441) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G000082P05AtanDown ^ 2)) = N3.frac (-99392322249099441) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (99392322249099441) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G000082P05AtanH0 = N3.frac (970865326252391852039739664521936132865281995170320077187031457553657516117699798138172879428164697415885152744308146573) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_80072318dd926fc4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G000082P05AtanH1 = N3.frac (3212323619394508458594699015364229825024932859269502297865786659641707781733628833101209222629161) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_de4895e808fa4c14
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-99392322249099441 : Int) * (3212323619394508458594699015364229825024932859269502297865786659641707781733628833101209222629161 : Int) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (-106426768115750815883545602511291882780453948528711214491926957068331991471327074641092199623973590160936851799667 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G000082P05AtanDown ^ 2)) * q11EdgeS000G000082P05AtanH1) = N3.frac (-106426768115750815883545602511291882780453948528711214491926957068331991471327074641092199623973590160936851799667) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 390 : Nat) : Int) + (-106426768115750815883545602511291882780453948528711214491926957068331991471327074641092199623973590160936851799667 : Int) * 1) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (970865326252391852039739664521936132865281995170320077187031457553657516117699798138172879428164697415885152744308146573 : Int) * 1 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G000082P05AtanDown ^ 2)) * q11EdgeS000G000082P05AtanH1)) = N3.frac (970865326252391852039739664521936132865281995170320077187031457553657516117699798138172879428164697415885152744308146573) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (970865326252391852039739664521936132865281995170320077187031457553657516117699798138172879428164697415885152744308146573 : Int) * ((385 * 2 ^ 390 : Nat) : Int) = (970865326252391852039739664521936132865281995170320077187031457553657516117699798138172879428164697415885152744308146573 : Int) * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G000082P05AtanDown ^ 2)) * q11EdgeS000G000082P05AtanH1)) = q11EdgeS000G000082P05AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G000082P05AtanDown ^ 2) 0 5 q11EdgeS000G000082P05AtanH1 q11EdgeS000G000082P05AtanH0 q11EdgeS000G000082P05AtanH1_exact hBridge33
theorem q11EdgeS000G000082P05AtanP0_exact : (q11EdgeS000G000082P05AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G000082P05AtanP0 := by
  have hBridge1 : q11EdgeS000G000082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G000082P05AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_3c010c56cbc73605 : q11EdgeS000G000082P05AtanP1 = N3.frac (99392322249099441) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS000G000082P05AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G000082P05AtanP1_exact : (q11EdgeS000G000082P05AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G000082P05AtanP1 := by
  have hBridge1 : q11EdgeS000G000082P05AtanP1 = N3.frac (99392322249099441) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_3c010c56cbc73605
  have hBridge2 : q11EdgeS000G000082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G000082P05AtanDown = N3.frac (315265479) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (315265479 : Int) * (315265479 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (99392322249099441 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G000082P05AtanDown * q11EdgeS000G000082P05AtanDown) = N3.frac (99392322249099441) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G000082P05AtanDown ^ 2) = (q11EdgeS000G000082P05AtanDown * q11EdgeS000G000082P05AtanDown) := pow_two q11EdgeS000G000082P05AtanDown
  have hBridge10 : (q11EdgeS000G000082P05AtanDown ^ 2) = N3.frac (99392322249099441) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (99392322249099441 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (99392322249099441 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G000082P05AtanP0 * (q11EdgeS000G000082P05AtanDown ^ 2)) = N3.frac (99392322249099441) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (99392322249099441 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (99392322249099441 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G000082P05AtanP0 * (q11EdgeS000G000082P05AtanDown ^ 2)) = q11EdgeS000G000082P05AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G000082P05AtanDown ^ 2) 0 q11EdgeS000G000082P05AtanP0 q11EdgeS000G000082P05AtanP1 q11EdgeS000G000082P05AtanP0_exact hBridge19
private theorem root158SharedFracBridge_afca7444f1d46c14 : q11EdgeS000G000082P05AtanP2 = N3.frac (9878833722068827761834535506512481) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS000G000082P05AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G000082P05AtanP2_exact : (q11EdgeS000G000082P05AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G000082P05AtanP2 := by
  have hBridge1 : q11EdgeS000G000082P05AtanP2 = N3.frac (9878833722068827761834535506512481) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_afca7444f1d46c14
  have hBridge2 : q11EdgeS000G000082P05AtanP1 = N3.frac (99392322249099441) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_3c010c56cbc73605
  have hBridge3 : q11EdgeS000G000082P05AtanDown = N3.frac (315265479) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (315265479 : Int) * (315265479 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (99392322249099441 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G000082P05AtanDown * q11EdgeS000G000082P05AtanDown) = N3.frac (99392322249099441) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G000082P05AtanDown ^ 2) = (q11EdgeS000G000082P05AtanDown * q11EdgeS000G000082P05AtanDown) := pow_two q11EdgeS000G000082P05AtanDown
  have hBridge10 : (q11EdgeS000G000082P05AtanDown ^ 2) = N3.frac (99392322249099441) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (99392322249099441 : Int) * (99392322249099441 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (9878833722068827761834535506512481 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G000082P05AtanP1 * (q11EdgeS000G000082P05AtanDown ^ 2)) = N3.frac (9878833722068827761834535506512481) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9878833722068827761834535506512481 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (9878833722068827761834535506512481 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G000082P05AtanP1 * (q11EdgeS000G000082P05AtanDown ^ 2)) = q11EdgeS000G000082P05AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G000082P05AtanDown ^ 2) 1 q11EdgeS000G000082P05AtanP1 q11EdgeS000G000082P05AtanP2 q11EdgeS000G000082P05AtanP1_exact hBridge19
private theorem root158SharedFracBridge_08ca42d1a4a88c00 : q11EdgeS000G000082P05AtanP3 = N3.frac (981880224749135392966091822781985537737792876623121) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS000G000082P05AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G000082P05AtanP3_exact : (q11EdgeS000G000082P05AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G000082P05AtanP3 := by
  have hBridge1 : q11EdgeS000G000082P05AtanP3 = N3.frac (981880224749135392966091822781985537737792876623121) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_08ca42d1a4a88c00
  have hBridge2 : q11EdgeS000G000082P05AtanP2 = N3.frac (9878833722068827761834535506512481) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_afca7444f1d46c14
  have hBridge3 : q11EdgeS000G000082P05AtanDown = N3.frac (315265479) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (315265479 : Int) * (315265479 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (99392322249099441 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G000082P05AtanDown * q11EdgeS000G000082P05AtanDown) = N3.frac (99392322249099441) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G000082P05AtanDown ^ 2) = (q11EdgeS000G000082P05AtanDown * q11EdgeS000G000082P05AtanDown) := pow_two q11EdgeS000G000082P05AtanDown
  have hBridge10 : (q11EdgeS000G000082P05AtanDown ^ 2) = N3.frac (99392322249099441) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (9878833722068827761834535506512481 : Int) * (99392322249099441 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (981880224749135392966091822781985537737792876623121 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G000082P05AtanP2 * (q11EdgeS000G000082P05AtanDown ^ 2)) = N3.frac (981880224749135392966091822781985537737792876623121) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (981880224749135392966091822781985537737792876623121 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (981880224749135392966091822781985537737792876623121 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G000082P05AtanP2 * (q11EdgeS000G000082P05AtanDown ^ 2)) = q11EdgeS000G000082P05AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G000082P05AtanDown ^ 2) 2 q11EdgeS000G000082P05AtanP2 q11EdgeS000G000082P05AtanP3 q11EdgeS000G000082P05AtanP2_exact hBridge19
private theorem root158SharedFracBridge_25fe2cea8c61aaa9 : q11EdgeS000G000082P05AtanP4 = N3.frac (97591355708284249313246325152682847375841523483200125217563408775361) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS000G000082P05AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G000082P05AtanP4_exact : (q11EdgeS000G000082P05AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G000082P05AtanP4 := by
  have hBridge1 : q11EdgeS000G000082P05AtanP4 = N3.frac (97591355708284249313246325152682847375841523483200125217563408775361) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_25fe2cea8c61aaa9
  have hBridge2 : q11EdgeS000G000082P05AtanP3 = N3.frac (981880224749135392966091822781985537737792876623121) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_08ca42d1a4a88c00
  have hBridge3 : q11EdgeS000G000082P05AtanDown = N3.frac (315265479) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (315265479 : Int) * (315265479 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (99392322249099441 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G000082P05AtanDown * q11EdgeS000G000082P05AtanDown) = N3.frac (99392322249099441) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G000082P05AtanDown ^ 2) = (q11EdgeS000G000082P05AtanDown * q11EdgeS000G000082P05AtanDown) := pow_two q11EdgeS000G000082P05AtanDown
  have hBridge10 : (q11EdgeS000G000082P05AtanDown ^ 2) = N3.frac (99392322249099441) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (981880224749135392966091822781985537737792876623121 : Int) * (99392322249099441 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (97591355708284249313246325152682847375841523483200125217563408775361 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G000082P05AtanP3 * (q11EdgeS000G000082P05AtanDown ^ 2)) = N3.frac (97591355708284249313246325152682847375841523483200125217563408775361) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (97591355708284249313246325152682847375841523483200125217563408775361 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (97591355708284249313246325152682847375841523483200125217563408775361 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G000082P05AtanP3 * (q11EdgeS000G000082P05AtanDown ^ 2)) = q11EdgeS000G000082P05AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G000082P05AtanDown ^ 2) 3 q11EdgeS000G000082P05AtanP3 q11EdgeS000G000082P05AtanP4 q11EdgeS000G000082P05AtanP3_exact hBridge19
private theorem root158SharedFracBridge_949de565acc1953c : q11EdgeS000G000082P05AtanP5 = N3.frac (9699831475284278328636223187926446221094032654623228840317906463243354686238919673201) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS000G000082P05AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G000082P05AtanP5_exact : (q11EdgeS000G000082P05AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G000082P05AtanP5 := by
  have hBridge1 : q11EdgeS000G000082P05AtanP5 = N3.frac (9699831475284278328636223187926446221094032654623228840317906463243354686238919673201) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_949de565acc1953c
  have hBridge2 : q11EdgeS000G000082P05AtanP4 = N3.frac (97591355708284249313246325152682847375841523483200125217563408775361) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_25fe2cea8c61aaa9
  have hBridge3 : q11EdgeS000G000082P05AtanDown = N3.frac (315265479) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (315265479 : Int) * (315265479 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (99392322249099441 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G000082P05AtanDown * q11EdgeS000G000082P05AtanDown) = N3.frac (99392322249099441) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G000082P05AtanDown ^ 2) = (q11EdgeS000G000082P05AtanDown * q11EdgeS000G000082P05AtanDown) := pow_two q11EdgeS000G000082P05AtanDown
  have hBridge10 : (q11EdgeS000G000082P05AtanDown ^ 2) = N3.frac (99392322249099441) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (97591355708284249313246325152682847375841523483200125217563408775361 : Int) * (99392322249099441 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (9699831475284278328636223187926446221094032654623228840317906463243354686238919673201 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G000082P05AtanP4 * (q11EdgeS000G000082P05AtanDown ^ 2)) = N3.frac (9699831475284278328636223187926446221094032654623228840317906463243354686238919673201) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9699831475284278328636223187926446221094032654623228840317906463243354686238919673201 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (9699831475284278328636223187926446221094032654623228840317906463243354686238919673201 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G000082P05AtanP4 * (q11EdgeS000G000082P05AtanDown ^ 2)) = q11EdgeS000G000082P05AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G000082P05AtanDown ^ 2) 4 q11EdgeS000G000082P05AtanP4 q11EdgeS000G000082P05AtanP5 q11EdgeS000G000082P05AtanP4_exact hBridge19
private theorem root158SharedFracBridge_d15cc1b03d57832c : q11EdgeS000G000082P05AtanP6 = N3.frac (964088775753412631464952363709949343586376988677912692278956311298833435619074372397773845760271780641) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS000G000082P05AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G000082P05AtanP6_exact : (q11EdgeS000G000082P05AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G000082P05AtanP6 := by
  have hBridge1 : q11EdgeS000G000082P05AtanP6 = N3.frac (964088775753412631464952363709949343586376988677912692278956311298833435619074372397773845760271780641) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_d15cc1b03d57832c
  have hBridge2 : q11EdgeS000G000082P05AtanP5 = N3.frac (9699831475284278328636223187926446221094032654623228840317906463243354686238919673201) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_949de565acc1953c
  have hBridge3 : q11EdgeS000G000082P05AtanDown = N3.frac (315265479) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (315265479 : Int) * (315265479 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (99392322249099441 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G000082P05AtanDown * q11EdgeS000G000082P05AtanDown) = N3.frac (99392322249099441) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G000082P05AtanDown ^ 2) = (q11EdgeS000G000082P05AtanDown * q11EdgeS000G000082P05AtanDown) := pow_two q11EdgeS000G000082P05AtanDown
  have hBridge10 : (q11EdgeS000G000082P05AtanDown ^ 2) = N3.frac (99392322249099441) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (9699831475284278328636223187926446221094032654623228840317906463243354686238919673201 : Int) * (99392322249099441 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (964088775753412631464952363709949343586376988677912692278956311298833435619074372397773845760271780641 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G000082P05AtanP5 * (q11EdgeS000G000082P05AtanDown ^ 2)) = N3.frac (964088775753412631464952363709949343586376988677912692278956311298833435619074372397773845760271780641) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (964088775753412631464952363709949343586376988677912692278956311298833435619074372397773845760271780641 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (964088775753412631464952363709949343586376988677912692278956311298833435619074372397773845760271780641 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G000082P05AtanP5 * (q11EdgeS000G000082P05AtanDown ^ 2)) = q11EdgeS000G000082P05AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G000082P05AtanDown ^ 2) 5 q11EdgeS000G000082P05AtanP5 q11EdgeS000G000082P05AtanP6 q11EdgeS000G000082P05AtanP5_exact hBridge19
def q11EdgeS000G000082P05AtanSeries : QI := ⟨((1202592313953619168258831509345645471232157756323247345628899961118426106518263606348323943647639605216335820539443759817098916939660649027931512057179609 : Rat) / (5005 * 2 ^ 507)), ((1202592315860888637781724712234426493585272330276251509676363635601246127461689807769533573809645742134995579077473350381802825414740988902952786685514279 : Rat) / (5005 * 2 ^ 507))⟩
def q11EdgeS000G000082P05AtanShifted : QI := ⟨((1202592313953619168258831509345645471232157756323247345628899961118426106518263606348323943647639605216335820539443759817098916939660649027931512057179609 : Rat) / (5005 * 2 ^ 507)), ((1202592315860888637781724712234426493585272330276251509676363635601246127461689807769533573809645742134995579077473350381802825414740988902952786685514279 : Rat) / (5005 * 2 ^ 507))⟩
def q11EdgeS000G000082P05AtanPositive : QI := ⟨((62806307647676866473357654828511556384674510003959612805068279065917415072566695546190664102536453667161160314486937418390183280011758620412543091355339686060292344108469 : Rat) / (95462799072265625 * 2 ^ 507)), ((62806307647713244751708641652510993767570539739731386520438987750387934427474996043469006261937497743529888008393270689164079004023608610481584267022074663039136451537483 : Rat) / (95462799072265625 * 2 ^ 507))⟩
def q11EdgeS000G000082P05AtanValue : QI := ⟨((215809786911 : Rat) / 137438953472), ((863239147645 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_38d60387d4a01638 : q11EdgeS000G000082P05AtanSeries.lo = N3.frac (1202592313953619168258831509345645471232157756323247345628899961118426106518263606348323943647639605216335820539443759817098916939660649027931512057179609) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G000082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c7c271afed08f80f : q11EdgeS000G000082P05AtanSeries.hi = N3.frac (1202592315860888637781724712234426493585272330276251509676363635601246127461689807769533573809645742134995579077473350381802825414740988902952786685514279) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G000082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G000082P05AtanSeries_exact : atser q11EdgeS000G000082P05AtanRatio = q11EdgeS000G000082P05AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G000082P05AtanRatio q11EdgeS000G000082P05AtanDown q11EdgeS000G000082P05AtanUp q11EdgeS000G000082P05AtanH0 q11EdgeS000G000082P05AtanP6 q11EdgeS000G000082P05AtanSeries
    q11EdgeS000G000082P05AtanDown_exact q11EdgeS000G000082P05AtanUp_exact q11EdgeS000G000082P05AtanH0_exact q11EdgeS000G000082P05AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G000082P05AtanDown = N3.frac (315265479) (549755813888) := rfl
  have hBridge5 : q11EdgeS000G000082P05AtanUp = N3.frac (630530959) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G000082P05AtanH0 = N3.frac (970865326252391852039739664521936132865281995170320077187031457553657516117699798138172879428164697415885152744308146573) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_80072318dd926fc4
  have hBridge7 : q11EdgeS000G000082P05AtanP6 = N3.frac (964088775753412631464952363709949343586376988677912692278956311298833435619074372397773845760271780641) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_d15cc1b03d57832c
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (315265479 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 315265479 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G000082P05AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (315265479 : Int) * (970865326252391852039739664521936132865281995170320077187031457553657516117699798138172879428164697415885152744308146573 : Int) * (((385 * 2 ^ 429 : Nat) : Int) : Int) = (306080322125451592129005652370807500935180770677446645717686445053722005020796847238234381017729589421709094888922472352939053467 : Int) * 549755813888 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G000082P05AtanDown * q11EdgeS000G000082P05AtanH0) = N3.frac (306080322125451592129005652370807500935180770677446645717686445053722005020796847238234381017729589421709094888922472352939053467) (((385 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (315265479 : Int) * (964088775753412631464952363709949343586376988677912692278956311298833435619074372397773845760271780641 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (303943909686423219143448678657199396871494719210119721651504763101699835221663143550608550017284202093967792039 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G000082P05AtanDown * q11EdgeS000G000082P05AtanP6) = N3.frac (303943909686423219143448678657199396871494719210119721651504763101699835221663143550608550017284202093967792039) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (303943909686423219143448678657199396871494719210119721651504763101699835221663143550608550017284202093967792039 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (303943909686423219143448678657199396871494719210119721651504763101699835221663143550608550017284202093967792039 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G000082P05AtanDown * q11EdgeS000G000082P05AtanP6) / (13 : Rat)) = N3.frac (303943909686423219143448678657199396871494719210119721651504763101699835221663143550608550017284202093967792039) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((306080322125451592129005652370807500935180770677446645717686445053722005020796847238234381017729589421709094888922472352939053467 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (303943909686423219143448678657199396871494719210119721651504763101699835221663143550608550017284202093967792039 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (1202592313953619168258831509345645471232157756323247345628899961118426106518263606348323943647639605216335820539443759817098916939660649027931512057179609 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G000082P05AtanDown * q11EdgeS000G000082P05AtanH0) - ((q11EdgeS000G000082P05AtanDown * q11EdgeS000G000082P05AtanP6) / (13 : Rat))) = N3.frac (1202592313953619168258831509345645471232157756323247345628899961118426106518263606348323943647639605216335820539443759817098916939660649027931512057179609) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((306080322125451592129005652370807500935180770677446645717686445053722005020796847238234381017729589421709094888922472352939053467 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (303943909686423219143448678657199396871494719210119721651504763101699835221663143550608550017284202093967792039 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (1202592313953619168258831509345645471232391793133705891507640416600992150053854657282115735833311263883924129412564440437632885523173957863543867257049639 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G000082P05AtanDown * q11EdgeS000G000082P05AtanH0) + ((q11EdgeS000G000082P05AtanDown * q11EdgeS000G000082P05AtanP6) / (13 : Rat))) = N3.frac (1202592313953619168258831509345645471232391793133705891507640416600992150053854657282115735833311263883924129412564440437632885523173957863543867257049639) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((630530959 : Int) * 549755813888 - (315265479 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS000G000082P05AtanUp - q11EdgeS000G000082P05AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((1202592313953619168258831509345645471232391793133705891507640416600992150053854657282115735833311263883924129412564440437632885523173957863543867257049639 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 507 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (1202592315860888637781724712234426493585272330276251509676363635601246127461689807769533573809645742134995579077473350381802825414740988902952786685514279 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G000082P05AtanDown * q11EdgeS000G000082P05AtanH0) + ((q11EdgeS000G000082P05AtanDown * q11EdgeS000G000082P05AtanP6) / (13 : Rat))) + (q11EdgeS000G000082P05AtanUp - q11EdgeS000G000082P05AtanDown)) = N3.frac (1202592315860888637781724712234426493585272330276251509676363635601246127461689807769533573809645742134995579077473350381802825414740988902952786685514279) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G000082P05AtanSeries.lo = N3.frac (1202592313953619168258831509345645471232157756323247345628899961118426106518263606348323943647639605216335820539443759817098916939660649027931512057179609) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_38d60387d4a01638
  have hBridge52 : q11EdgeS000G000082P05AtanSeries.hi = N3.frac (1202592315860888637781724712234426493585272330276251509676363635601246127461689807769533573809645742134995579077473350381802825414740988902952786685514279) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c7c271afed08f80f
  have hInt53 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (1202592313953619168258831509345645471232157756323247345628899961118426106518263606348323943647639605216335820539443759817098916939660649027931512057179609 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (1202592313953619168258831509345645471232157756323247345628899961118426106518263606348323943647639605216335820539443759817098916939660649027931512057179609 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G000082P05AtanDown * q11EdgeS000G000082P05AtanH0) - ((q11EdgeS000G000082P05AtanDown * q11EdgeS000G000082P05AtanP6) / (13 : Rat))) = q11EdgeS000G000082P05AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (1202592315860888637781724712234426493585272330276251509676363635601246127461689807769533573809645742134995579077473350381802825414740988902952786685514279 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (1202592315860888637781724712234426493585272330276251509676363635601246127461689807769533573809645742134995579077473350381802825414740988902952786685514279 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G000082P05AtanDown * q11EdgeS000G000082P05AtanH0) + ((q11EdgeS000G000082P05AtanDown * q11EdgeS000G000082P05AtanP6) / (13 : Rat))) + (q11EdgeS000G000082P05AtanUp - q11EdgeS000G000082P05AtanDown)) = q11EdgeS000G000082P05AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_0b3f58c4d0853d25 : q11EdgeS000G000082P05AtanShifted.lo = N3.frac (1202592313953619168258831509345645471232157756323247345628899961118426106518263606348323943647639605216335820539443759817098916939660649027931512057179609) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G000082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d523b3935fb13bd0 : q11EdgeS000G000082P05AtanShifted.hi = N3.frac (1202592315860888637781724712234426493585272330276251509676363635601246127461689807769533573809645742134995579077473350381802825414740988902952786685514279) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G000082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G000082P05AtanShifted_exact : atanS q11EdgeS000G000082P05AtanReduced = q11EdgeS000G000082P05AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G000082P05AtanReduced q11EdgeS000G000082P05AtanRatio q11EdgeS000G000082P05AtanIndex q11EdgeS000G000082P05AtanSeries q11EdgeS000G000082P05AtanShifted
    q11EdgeS000G000082P05AtanIndex_exact q11EdgeS000G000082P05AtanRatio_exact q11EdgeS000G000082P05AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G000082P05AtanSeries.lo = N3.frac (1202592313953619168258831509345645471232157756323247345628899961118426106518263606348323943647639605216335820539443759817098916939660649027931512057179609) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_38d60387d4a01638
  have hBridge5 : q11EdgeS000G000082P05AtanSeries.hi = N3.frac (1202592315860888637781724712234426493585272330276251509676363635601246127461689807769533573809645742134995579077473350381802825414740988902952786685514279) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c7c271afed08f80f
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) + (1202592313953619168258831509345645471232157756323247345628899961118426106518263606348323943647639605216335820539443759817098916939660649027931512057179609 : Int) * 1) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (1202592313953619168258831509345645471232157756323247345628899961118426106518263606348323943647639605216335820539443759817098916939660649027931512057179609 : Int) * 1 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G000082P05AtanSeries.lo) = N3.frac (1202592313953619168258831509345645471232157756323247345628899961118426106518263606348323943647639605216335820539443759817098916939660649027931512057179609) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) + (1202592315860888637781724712234426493585272330276251509676363635601246127461689807769533573809645742134995579077473350381802825414740988902952786685514279 : Int) * 1) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (1202592315860888637781724712234426493585272330276251509676363635601246127461689807769533573809645742134995579077473350381802825414740988902952786685514279 : Int) * 1 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G000082P05AtanSeries.hi) = N3.frac (1202592315860888637781724712234426493585272330276251509676363635601246127461689807769533573809645742134995579077473350381802825414740988902952786685514279) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G000082P05AtanShifted.lo = N3.frac (1202592313953619168258831509345645471232157756323247345628899961118426106518263606348323943647639605216335820539443759817098916939660649027931512057179609) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_0b3f58c4d0853d25
  have hBridge17 : q11EdgeS000G000082P05AtanShifted.hi = N3.frac (1202592315860888637781724712234426493585272330276251509676363635601246127461689807769533573809645742134995579077473350381802825414740988902952786685514279) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d523b3935fb13bd0
  have hInt18 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (1202592313953619168258831509345645471232157756323247345628899961118426106518263606348323943647639605216335820539443759817098916939660649027931512057179609 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (1202592313953619168258831509345645471232157756323247345628899961118426106518263606348323943647639605216335820539443759817098916939660649027931512057179609 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G000082P05AtanSeries.lo) = q11EdgeS000G000082P05AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (1202592315860888637781724712234426493585272330276251509676363635601246127461689807769533573809645742134995579077473350381802825414740988902952786685514279 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (1202592315860888637781724712234426493585272330276251509676363635601246127461689807769533573809645742134995579077473350381802825414740988902952786685514279 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G000082P05AtanSeries.hi) = q11EdgeS000G000082P05AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G000082P05AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_90d4e2f5959fdcf6 : q11EdgeS000G000082P05AtanPositive.lo = N3.frac (62806307647676866473357654828511556384674510003959612805068279065917415072566695546190664102536453667161160314486937418390183280011758620412543091355339686060292344108469) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G000082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_bfe07336cafab4a0 : q11EdgeS000G000082P05AtanPositive.hi = N3.frac (62806307647713244751708641652510993767570539739731386520438987750387934427474996043469006261937497743529888008393270689164079004023608610481584267022074663039136451537483) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G000082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G000082P05AtanPositive_exact : atanP q11EdgeS000G000082P05AtanMagnitude = q11EdgeS000G000082P05AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G000082P05AtanMagnitude q11EdgeS000G000082P05AtanReduced q11EdgeS000G000082P05AtanShifted q11EdgeS000G000082P05AtanPositive
    q11EdgeS000G000082P05AtanReduced_exact q11EdgeS000G000082P05AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G000082P05AtanMagnitude = N3.frac (153139984922546091637) (87820355000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (87820355000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 87820354999999999 rfl
  have hInt7 : (1 : Int) * 87820355000000000 < (153139984922546091637 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 153052164567546091636 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G000082P05AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G000082P05AtanShifted.lo = N3.frac (1202592313953619168258831509345645471232157756323247345628899961118426106518263606348323943647639605216335820539443759817098916939660649027931512057179609) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_0b3f58c4d0853d25
  have hBridge24 : q11EdgeS000G000082P05AtanShifted.hi = N3.frac (1202592315860888637781724712234426493585272330276251509676363635601246127461689807769533573809645742134995579077473350381802825414740988902952786685514279) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d523b3935fb13bd0
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) - (1202592315860888637781724712234426493585272330276251509676363635601246127461689807769533573809645742134995579077473350381802825414740988902952786685514279 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) = (62806307647676866473357654828511556384674510003959612805068279065917415072566695546190664102536453667161160314486937418390183280011758620412543091355339686060292344108469 : Int) * 100000000000000000000 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G000082P05AtanShifted.hi) = N3.frac (62806307647676866473357654828511556384674510003959612805068279065917415072566695546190664102536453667161160314486937418390183280011758620412543091355339686060292344108469) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) - (1202592313953619168258831509345645471232157756323247345628899961118426106518263606348323943647639605216335820539443759817098916939660649027931512057179609 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) = (62806307647713244751708641652510993767570539739731386520438987750387934427474996043469006261937497743529888008393270689164079004023608610481584267022074663039136451537483 : Int) * 200000000000000000000 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G000082P05AtanShifted.lo) = N3.frac (62806307647713244751708641652510993767570539739731386520438987750387934427474996043469006261937497743529888008393270689164079004023608610481584267022074663039136451537483) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G000082P05AtanPositive.lo = N3.frac (62806307647676866473357654828511556384674510003959612805068279065917415072566695546190664102536453667161160314486937418390183280011758620412543091355339686060292344108469) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_90d4e2f5959fdcf6
  have hBridge46 : q11EdgeS000G000082P05AtanPositive.hi = N3.frac (62806307647713244751708641652510993767570539739731386520438987750387934427474996043469006261937497743529888008393270689164079004023608610481584267022074663039136451537483) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_bfe07336cafab4a0
  have hInt47 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (62806307647676866473357654828511556384674510003959612805068279065917415072566695546190664102536453667161160314486937418390183280011758620412543091355339686060292344108469 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) = (62806307647676866473357654828511556384674510003959612805068279065917415072566695546190664102536453667161160314486937418390183280011758620412543091355339686060292344108469 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G000082P05AtanShifted.hi) = q11EdgeS000G000082P05AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (62806307647713244751708641652510993767570539739731386520438987750387934427474996043469006261937497743529888008393270689164079004023608610481584267022074663039136451537483 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) = (62806307647713244751708641652510993767570539739731386520438987750387934427474996043469006261937497743529888008393270689164079004023608610481584267022074663039136451537483 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G000082P05AtanShifted.lo) = q11EdgeS000G000082P05AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G000082P05AtanValue_exact : atanI q11EdgeS000G000082P05AtanArgument = q11EdgeS000G000082P05AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G000082P05AtanArgument q11EdgeS000G000082P05AtanMagnitude q11EdgeS000G000082P05AtanPositive q11EdgeS000G000082P05AtanValue
    q11EdgeS000G000082P05AtanMagnitude_exact q11EdgeS000G000082P05AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G000082P05AtanArgument = N3.frac (153139984922546091637) (87820355000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (87820355000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 87820354999999999 rfl
  have hInt7 : (0 : Int) * 87820355000000000 ≤ (153139984922546091637 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 153139984922546091637 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G000082P05AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G000082P05AtanPositive.lo = N3.frac (62806307647676866473357654828511556384674510003959612805068279065917415072566695546190664102536453667161160314486937418390183280011758620412543091355339686060292344108469) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_90d4e2f5959fdcf6
  have hBridge10 : q11EdgeS000G000082P05AtanPositive.hi = N3.frac (62806307647713244751708641652510993767570539739731386520438987750387934427474996043469006261937497743529888008393270689164079004023608610481584267022074663039136451537483) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_bfe07336cafab4a0
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1726478295288 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) ≤ (62806307647676866473357654828511556384674510003959612805068279065917415072566695546190664102536453667161160314486937418390183280011758620412543091355339686060292344108469 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 37500629187692319283655209672182848980492208524260245494564401626064905825713964213956225487868174730996805913892163895760443584279778115751080362358451749133473697234944 rfl
  have hInt13 : (62806307647676866473357654828511556384674510003959612805068279065917415072566695546190664102536453667161160314486937418390183280011758620412543091355339686060292344108469 : Int) * 1099511627776 < ((1726478295288 : Int)+1) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2497710637796425978590919313711032261803429758077496867163804666223057189435928723521232549463735197079824589180194882074352238503806826221354404694348250866526302765055 rfl
  have hBridge14 : (rdn q11EdgeS000G000082P05AtanPositive.lo) = N3.frac (1726478295288) 1099511627776 := root129_rdn_cert (1726478295288 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1726478295290 : Int)-1) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) < (62806307647713244751708641652510993767570539739731386520438987750387934427474996043469006261937497743529888008393270689164079004023608610481584267022074663039136451537483 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 37500629407585517932958900062488003484318663663901720065716503933115877786824316710207601052638506711963346034972059875080879455437090854679182228508423023354471207927807 rfl
  have hInt17 : (62806307647713244751708641652510993767570539739731386520438987750387934427474996043469006261937497743529888008393270689164079004023608610481584267022074663039136451537483 : Int) * 1099511627776 ≤ (1726478295290 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2497710417903227329287228923405877757976974618436022296011702359172085228325576227269856984693403216113284468100298902753916367346494087293252538544376976645528792072192 rfl
  have hBridge18 : (rup q11EdgeS000G000082P05AtanPositive.hi) = N3.frac (1726478295290) 1099511627776 := root129_rup_cert (1726478295290 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G000082P05AtanValue.lo = N3.frac (215809786911) (137438953472) := rfl
  have hBridge20 : q11EdgeS000G000082P05AtanValue.hi = N3.frac (863239147645) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1726478295288 : Int) * 137438953472 = (215809786911 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G000082P05AtanPositive.lo) = q11EdgeS000G000082P05AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1726478295290 : Int) * 549755813888 = (863239147645 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G000082P05AtanPositive.hi) = q11EdgeS000G000082P05AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G000082P05 : EV := ⟨⟨((-964673330487 : Rat) / 1099511627776), ((-241168332621 : Rat) / 274877906944)⟩, ⟨((937184719763 : Rat) / 2199023255552), ((937184719765 : Rat) / 2199023255552)⟩, ⟨((215809786911 : Rat) / 137438953472), ((863239147645 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS000G000082P05AtU_exact : edge q11EdgeS000G000082P05U q11EdgeS000G000082Y = q11EdgeS000G000082P05 := by
  refine q11Edge082_exact q11EdgeS000G000082P05U q11EdgeS000G000082Y q11EdgeS000G000082P05LogArgument q11EdgeS000G000082P05AtanArgument q11EdgeS000G000082P05LogValue q11EdgeS000G000082P05AtanValue q11EdgeS000G000082P05
    q11EdgeS000G000082P05LogArgument_exact q11EdgeS000G000082P05AtanArgument_exact q11EdgeS000G000082P05LogValue_exact q11EdgeS000G000082P05AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G000082P05U = N3.frac (153139984922546091637) (100000014706841502500) := rfl
  have hBridge5 : q11EdgeS000G000082Y = N3.frac (35128142000000) (40000005882736601) := rfl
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
  have hInt17 : 0 < (100000014706841502500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 100000014706841502499 rfl
  have hInt18 : (0 : Int) * 100000014706841502500 ≤ (153139984922546091637 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 153139984922546091637 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G000082P05U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (40000005882736601 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40000005882736600 rfl
  have hInt22 : (0 : Int) * 40000005882736601 ≤ (35128142000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 35128142000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G000082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G000082P05LogValue.lo = N3.frac (937184719763) (1099511627776) := rfl
  have hBridge25 : q11EdgeS000G000082P05LogValue.hi = N3.frac (937184719765) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (937184719763 : Int) * (2199023255552 : Int) = (937184719763 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G000082P05LogValue.lo) = N3.frac (937184719763) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (937184719765 : Int) * (2199023255552 : Int) = (937184719765 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G000082P05LogValue.hi) = N3.frac (937184719765) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G000082P05AtanValue.lo = N3.frac (215809786911) (137438953472) := rfl
  have hBridge37 : q11EdgeS000G000082P05AtanValue.hi = N3.frac (863239147645) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((937184719763 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1261838535789 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G000082P05LogValue.lo) - (1 : Rat)) = N3.frac (-1261838535789) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (100000014706841502500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (16915565991991267670370549760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (153139984922546091637 : Int) * (-1261838535789 : Int) * (16915565991991267670370549760000 : Int) = (-14864456488108853603468976776661 : Int) * 100000014706841502500 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS000G000082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G000082P05LogValue.lo) - (1 : Rat))) = N3.frac (-14864456488108853603468976776661) (16915565991991267670370549760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (40000005882736601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (42949679276540328069300224 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (35128142000000 : Int) * (215809786911 : Int) * (42949679276540328069300224 : Int) = (59226537809369916890625 : Int) * 40000005882736601 * 137438953472 := rfl
  have hBridge52 : (q11EdgeS000G000082Y * q11EdgeS000G000082P05AtanValue.lo) = N3.frac (59226537809369916890625) (42949679276540328069300224) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (16915565991991267670370549760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (42949679276540328069300224 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (219902357895886479714817146880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-14864456488108853603468976776661 : Int) * 42949679276540328069300224 + (59226537809369916890625 : Int) * 16915565991991267670370549760000) * (219902357895886479714817146880000 : Int) = (-192934694471831122870616698096593 : Int) * 16915565991991267670370549760000 * 42949679276540328069300224 := rfl
  have hBridge57 : ((q11EdgeS000G000082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G000082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS000G000082Y * q11EdgeS000G000082P05AtanValue.lo)) = N3.frac (-192934694471831122870616698096593) (219902357895886479714817146880000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((937184719765 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1261838535787 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G000082P05LogValue.hi) - (1 : Rat)) = N3.frac (-1261838535787) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (100000014706841502500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (219902357895886479714817146880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (153139984922546091637 : Int) * (-1261838535787 : Int) * (219902357895886479714817146880000 : Int) = (-193237934345108816875251605913319 : Int) * 100000014706841502500 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS000G000082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G000082P05LogValue.hi) - (1 : Rat))) = N3.frac (-193237934345108816875251605913319) (219902357895886479714817146880000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (40000005882736601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (171798717106161312277200896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (35128142000000 : Int) * (863239147645 : Int) * (171798717106161312277200896 : Int) = (236906151237754106171875 : Int) * 40000005882736601 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS000G000082Y * q11EdgeS000G000082P05AtanValue.hi) = N3.frac (236906151237754106171875) (171798717106161312277200896) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (219902357895886479714817146880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (171798717106161312277200896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (219902357895886479714817146880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-193237934345108816875251605913319 : Int) * 171798717106161312277200896 + (236906151237754106171875 : Int) * 219902357895886479714817146880000) * (219902357895886479714817146880000 : Int) = (-192934694471524491619351605913319 : Int) * 219902357895886479714817146880000 * 171798717106161312277200896 := rfl
  have hBridge77 : ((q11EdgeS000G000082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G000082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS000G000082Y * q11EdgeS000G000082P05AtanValue.hi)) = N3.frac (-192934694471524491619351605913319) (219902357895886479714817146880000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (219902357895886479714817146880000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-964673330487 : Int) * 219902357895886479714817146880000 ≤ (-192934694471831122870616698096593 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 180785496917195477793330620792832 rfl
  have hInt80 : (-192934694471831122870616698096593 : Int) * 1099511627776 < ((-964673330487 : Int)+1) * 219902357895886479714817146880000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 39116860978691001921486526087167 rfl
  have hBridge81 : (rdn ((q11EdgeS000G000082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G000082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS000G000082Y * q11EdgeS000G000082P05AtanValue.lo))) = N3.frac (-964673330487) 1099511627776 := root129_rdn_cert (-964673330487 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (219902357895886479714817146880000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-964673330484 : Int)-1) * 219902357895886479714817146880000 < (-192934694471524491619351605913319 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 78125407330895684081985788051455 rfl
  have hInt84 : (-192934694471524491619351605913319 : Int) * 1099511627776 ≤ (-964673330484 : Int) * 219902357895886479714817146880000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 141776950564990795632831358828544 rfl
  have hBridge85 : (rup ((q11EdgeS000G000082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G000082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS000G000082Y * q11EdgeS000G000082P05AtanValue.hi))) = N3.frac (-964673330484) 1099511627776 := root129_rup_cert (-964673330484 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G000082P05.g.lo = N3.frac (-964673330487) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-964673330487 : Int) * 1099511627776 = (-964673330487 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G000082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G000082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS000G000082Y * q11EdgeS000G000082P05AtanValue.lo))) = q11EdgeS000G000082P05.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G000082P05.g.hi = N3.frac (-241168332621) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-964673330484 : Int) * 274877906944 = (-241168332621 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G000082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G000082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS000G000082Y * q11EdgeS000G000082P05AtanValue.hi))) = q11EdgeS000G000082P05.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G000082P05.l.lo = N3.frac (937184719763) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (937184719763 : Int) * 2199023255552 = (937184719763 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G000082P05LogValue.lo) = q11EdgeS000G000082P05.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G000082P05.l.hi = N3.frac (937184719765) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (937184719765 : Int) * 2199023255552 = (937184719765 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G000082P05LogValue.hi) = q11EdgeS000G000082P05.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G000082P05.a.lo = N3.frac (215809786911) (137438953472) := rfl
  have hInt107 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (215809786911 : Int) * 137438953472 = (215809786911 : Int) * 137438953472 := rfl
  have hBridge110 : q11EdgeS000G000082P05AtanValue.lo = q11EdgeS000G000082P05.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G000082P05.a.hi = N3.frac (863239147645) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (863239147645 : Int) * 549755813888 = (863239147645 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS000G000082P05AtanValue.hi = q11EdgeS000G000082P05.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G000082P05_exact : edge (q11EdgeS000G000082X - pinnedEdge 5) q11EdgeS000G000082Y = q11EdgeS000G000082P05 := by
  rw [q11EdgeS000G000082P05U_exact]
  exact q11EdgeS000G000082P05AtU_exact

end Li2Lean.P0.Q11Data
end
