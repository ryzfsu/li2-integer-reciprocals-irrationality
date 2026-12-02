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
def q11EdgeS003G023082P01U : Rat := ((5050216634716225321247 : Rat) / 2553852561469487202500)
def q11EdgeS003G023082P01LogArgument : Rat := ((26210708601569820615195789755991368349635009 : Rat) / 6522162905724260910143119438311276006250000)
def q11EdgeS003G023082P01AtanArgument : Rat := ((5050216634716225321247 : Rat) / 840250286525000000000)
theorem q11EdgeS003G023082P01U_exact : q11EdgeS003G023082X - pinnedEdge 1 = q11EdgeS003G023082P01U := by
  have hBridge1 : q11EdgeS003G023082X = N3.frac (12015822690534566044369) (5107705122938974405000) := rfl
  have hBridge2 : pinnedEdge 1 = N3.frac (12) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5107705122938974405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2553852561469487202500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12015822690534566044369 : Int) * 32 - (12 : Int) * 5107705122938974405000) * (2553852561469487202500 : Int) = (5050216634716225321247 : Int) * 5107705122938974405000 * 32 := rfl
  have hBridge7 : (q11EdgeS003G023082X - pinnedEdge 1) = N3.frac (5050216634716225321247) (2553852561469487202500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G023082P01U = N3.frac (5050216634716225321247) (2553852561469487202500) := rfl
  have hInt9 : (2553852561469487202500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2553852561469487202500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (5050216634716225321247 : Int) * 2553852561469487202500 = (5050216634716225321247 : Int) * 2553852561469487202500 := rfl
  have hBridge12 : (q11EdgeS003G023082X - pinnedEdge 1) = q11EdgeS003G023082P01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G023082P01LogArgument_exact : q11EdgeS003G023082P01U ^ 2 + q11EdgeS003G023082Y ^ 2 = q11EdgeS003G023082P01LogArgument := by
  have hBridge1 : q11EdgeS003G023082P01U = N3.frac (5050216634716225321247) (2553852561469487202500) := rfl
  have hInt2 : (2553852561469487202500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2553852561469487202500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6522162905724260910143119438311276006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5050216634716225321247 : Int) * (5050216634716225321247 : Int) * (6522162905724260910143119438311276006250000 : Int) = (25504688057564476018620164755991368349635009 : Int) * 2553852561469487202500 * 2553852561469487202500 := rfl
  have hBridge6 : (q11EdgeS003G023082P01U * q11EdgeS003G023082P01U) = N3.frac (25504688057564476018620164755991368349635009) (6522162905724260910143119438311276006250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G023082P01U ^ 2) = (q11EdgeS003G023082P01U * q11EdgeS003G023082P01U) := pow_two q11EdgeS003G023082P01U
  have hBridge8 : (q11EdgeS003G023082P01U ^ 2) = N3.frac (25504688057564476018620164755991368349635009) (6522162905724260910143119438311276006250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G023082Y = N3.frac (336100114610000000) (1021541024587794881) := rfl
  have hInt10 : (1021541024587794881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1021541024587794881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1043546064915881745622899110129804161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (336100114610000000 : Int) * (336100114610000000 : Int) * (1043546064915881745622899110129804161 : Int) = (112963287040855135452100000000000000 : Int) * 1021541024587794881 * 1021541024587794881 := rfl
  have hBridge14 : (q11EdgeS003G023082Y * q11EdgeS003G023082Y) = N3.frac (112963287040855135452100000000000000) (1043546064915881745622899110129804161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS003G023082Y ^ 2) = (q11EdgeS003G023082Y * q11EdgeS003G023082Y) := pow_two q11EdgeS003G023082Y
  have hBridge16 : (q11EdgeS003G023082Y ^ 2) = N3.frac (112963287040855135452100000000000000) (1043546064915881745622899110129804161) := hBridge15.trans hBridge14
  have hInt17 : (6522162905724260910143119438311276006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1043546064915881745622899110129804161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6522162905724260910143119438311276006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((25504688057564476018620164755991368349635009 : Int) * 1043546064915881745622899110129804161 + (112963287040855135452100000000000000 : Int) * 6522162905724260910143119438311276006250000) * (6522162905724260910143119438311276006250000 : Int) = (26210708601569820615195789755991368349635009 : Int) * 6522162905724260910143119438311276006250000 * 1043546064915881745622899110129804161 := rfl
  have hBridge21 : ((q11EdgeS003G023082P01U ^ 2) + (q11EdgeS003G023082Y ^ 2)) = N3.frac (26210708601569820615195789755991368349635009) (6522162905724260910143119438311276006250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G023082P01LogArgument = N3.frac (26210708601569820615195789755991368349635009) (6522162905724260910143119438311276006250000) := rfl
  have hInt23 : (6522162905724260910143119438311276006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6522162905724260910143119438311276006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (26210708601569820615195789755991368349635009 : Int) * 6522162905724260910143119438311276006250000 = (26210708601569820615195789755991368349635009 : Int) * 6522162905724260910143119438311276006250000 := rfl
  have hBridge26 : ((q11EdgeS003G023082P01U ^ 2) + (q11EdgeS003G023082Y ^ 2)) = q11EdgeS003G023082P01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G023082P01AtanArgument_exact : q11EdgeS003G023082P01U / q11EdgeS003G023082Y = q11EdgeS003G023082P01AtanArgument := by
  have hBridge1 : q11EdgeS003G023082P01U = N3.frac (5050216634716225321247) (2553852561469487202500) := rfl
  have hBridge2 : q11EdgeS003G023082Y = N3.frac (336100114610000000) (1021541024587794881) := rfl
  have hInt3 : (2553852561469487202500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1021541024587794881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (840250286525000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (336100114610000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (5050216634716225321247 : Int) * 1021541024587794881 * (840250286525000000000 : Int) = (5050216634716225321247 : Int) * 2553852561469487202500 * (336100114610000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G023082P01U / q11EdgeS003G023082Y) = N3.frac (5050216634716225321247) (840250286525000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G023082P01AtanArgument = N3.frac (5050216634716225321247) (840250286525000000000) := rfl
  have hInt10 : (840250286525000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (840250286525000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5050216634716225321247 : Int) * 840250286525000000000 = (5050216634716225321247 : Int) * 840250286525000000000 := rfl
  have hBridge13 : (q11EdgeS003G023082P01U / q11EdgeS003G023082Y) = q11EdgeS003G023082P01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G023082P01LogK : Int := 2
def q11EdgeS003G023082P01LogDown : Rat := ((552327872215 : Rat) / 549755813888)
def q11EdgeS003G023082P01LogUp : Rat := ((1104655744431 : Rat) / 1099511627776)
def q11EdgeS003G023082P01LogY : Rat := ((2572058327 : Rat) / 1102083686103)
theorem q11EdgeS003G023082P01LogK_exact : logRed q11EdgeS003G023082P01LogArgument = q11EdgeS003G023082P01LogK := by
  have hBridge1 : q11EdgeS003G023082P01LogArgument = N3.frac (26210708601569820615195789755991368349635009) (6522162905724260910143119438311276006250000) := rfl
  have hInt2 : (6522162905724260910143119438311276006250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-2818479666189886166330262256691263246446111 : Int) * 26210708601569820615195789755991368349635009 + (11326664221330029155186008417965586981042438 : Int) * 6522162905724260910143119438311276006250000 = 1 := rfl
  have hBridge4 : q11EdgeS003G023082P01LogArgument.num = (26210708601569820615195789755991368349635009 : Int) ∧ q11EdgeS003G023082P01LogArgument.den = (6522162905724260910143119438311276006250000 : Nat) := N3.canonical hInt2 (-2818479666189886166330262256691263246446111) (11326664221330029155186008417965586981042438) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 144 ≤ 26210708601569820615195789755991368349635009 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (26210708601569820615195789755991368349635009 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 26210708601569820615195789755991368349635009 = 144 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 142 ≤ 6522162905724260910143119438311276006250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (6522162905724260910143119438311276006250000 : Nat) < 2 ^ (142 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 6522162905724260910143119438311276006250000 = 142 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (6522162905724260910143119438311276006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (26088651622897043640572477753245104025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (26210708601569820615195789755991368349635009 : Int) * 1 * (26088651622897043640572477753245104025000000 : Int) = (26210708601569820615195789755991368349635009 : Int) * 6522162905724260910143119438311276006250000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS003G023082P01LogArgument / pow2z (2 : Int)) = N3.frac (26210708601569820615195789755991368349635009) (26088651622897043640572477753245104025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (26088651622897043640572477753245104025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26088651622897043640572477753245104024999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (26210708601569820615195789755991368349635009 : Int) * 3 ≤ (4 : Int) * 26088651622897043640572477753245104025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 25722480686878712716702541745006311051094973 rfl
  have hBridge42 : (q11EdgeS003G023082P01LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (26088651622897043640572477753245104025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26088651622897043640572477753245104024999999 rfl
  have hInt45 : (2 : Int) * 26088651622897043640572477753245104025000000 ≤ (26210708601569820615195789755991368349635009 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 26454822558915374564442413761483896998905027 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G023082P01LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (144 : Int) - 142 = 2 := rfl
  have he : (Nat.log2 q11EdgeS003G023082P01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G023082P01LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 26210708601569820615195789755991368349635009 : Int) - (Nat.log2 6522162905724260910143119438311276006250000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G023082P01LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS003G023082P01LogDown_exact : rdn (q11EdgeS003G023082P01LogArgument / pow2z q11EdgeS003G023082P01LogK) = q11EdgeS003G023082P01LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G023082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G023082P01LogK]
  have hBridge8 : pow2z q11EdgeS003G023082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G023082P01LogArgument = N3.frac (26210708601569820615195789755991368349635009) (6522162905724260910143119438311276006250000) := rfl
  have hInt10 : (6522162905724260910143119438311276006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (26088651622897043640572477753245104025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (26210708601569820615195789755991368349635009 : Int) * 1 * (26088651622897043640572477753245104025000000 : Int) = (26210708601569820615195789755991368349635009 : Int) * 6522162905724260910143119438311276006250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G023082P01LogArgument / pow2z q11EdgeS003G023082P01LogK) = N3.frac (26210708601569820615195789755991368349635009) (26088651622897043640572477753245104025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (26088651622897043640572477753245104025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1104655744430 : Int) * 26088651622897043640572477753245104025000000 ≤ (26210708601569820615195789755991368349635009 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8176717507456751671351027723631110316409984 rfl
  have hInt18 : (26210708601569820615195789755991368349635009 : Int) * 1099511627776 < ((1104655744430 : Int)+1) * 26088651622897043640572477753245104025000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17911934115440291969221450029613993708590015 rfl
  have hBridge19 : (rdn (q11EdgeS003G023082P01LogArgument / pow2z q11EdgeS003G023082P01LogK)) = N3.frac (1104655744430) 1099511627776 := root129_rdn_cert (1104655744430 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G023082P01LogDown = N3.frac (552327872215) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1104655744430 : Int) * 549755813888 = (552327872215 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G023082P01LogArgument / pow2z q11EdgeS003G023082P01LogK)) = q11EdgeS003G023082P01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G023082P01LogUp_exact : rup (q11EdgeS003G023082P01LogArgument / pow2z q11EdgeS003G023082P01LogK) = q11EdgeS003G023082P01LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G023082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G023082P01LogK]
  have hBridge8 : pow2z q11EdgeS003G023082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G023082P01LogArgument = N3.frac (26210708601569820615195789755991368349635009) (6522162905724260910143119438311276006250000) := rfl
  have hInt10 : (6522162905724260910143119438311276006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (26088651622897043640572477753245104025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (26210708601569820615195789755991368349635009 : Int) * 1 * (26088651622897043640572477753245104025000000 : Int) = (26210708601569820615195789755991368349635009 : Int) * 6522162905724260910143119438311276006250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G023082P01LogArgument / pow2z q11EdgeS003G023082P01LogK) = N3.frac (26210708601569820615195789755991368349635009) (26088651622897043640572477753245104025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (26088651622897043640572477753245104025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1104655744431 : Int)-1) * 26088651622897043640572477753245104025000000 < (26210708601569820615195789755991368349635009 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8176717507456751671351027723631110316409983 rfl
  have hInt18 : (26210708601569820615195789755991368349635009 : Int) * 1099511627776 ≤ (1104655744431 : Int) * 26088651622897043640572477753245104025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 17911934115440291969221450029613993708590016 rfl
  have hBridge19 : (rup (q11EdgeS003G023082P01LogArgument / pow2z q11EdgeS003G023082P01LogK)) = N3.frac (1104655744431) 1099511627776 := root129_rup_cert (1104655744431 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G023082P01LogUp = N3.frac (1104655744431) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1104655744431 : Int) * 1099511627776 = (1104655744431 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G023082P01LogArgument / pow2z q11EdgeS003G023082P01LogK)) = q11EdgeS003G023082P01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G023082P01LogY_exact : logCoordinate q11EdgeS003G023082P01LogDown = q11EdgeS003G023082P01LogY := by
  have hBridge1 : q11EdgeS003G023082P01LogDown = N3.frac (552327872215) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((552327872215 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (2572058327 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS003G023082P01LogDown - (1 : Rat)) = N3.frac (2572058327) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((552327872215 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1102083686103 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS003G023082P01LogDown + (1 : Rat)) = N3.frac (1102083686103) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1102083686103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1102083686103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2572058327 : Int) * 549755813888 * (1102083686103 : Int) = (2572058327 : Int) * 549755813888 * (1102083686103 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G023082P01LogDown - (1 : Rat)) / (q11EdgeS003G023082P01LogDown + (1 : Rat))) = N3.frac (2572058327) (1102083686103) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G023082P01LogDown = ((q11EdgeS003G023082P01LogDown - (1 : Rat)) / (q11EdgeS003G023082P01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G023082P01LogDown = N3.frac (2572058327) (1102083686103) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G023082P01LogY = N3.frac (2572058327) (1102083686103) := rfl
  have hInt23 : (1102083686103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1102083686103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2572058327 : Int) * 1102083686103 = (2572058327 : Int) * 1102083686103 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G023082P01LogDown = q11EdgeS003G023082P01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G023082P01LogH0 : Rat := ((37691506012017882412029199318823793523366499080527547432768745281792074053321300008282535621040626908738941293265461589284 : Rat) / 37691437580630472605375918385346203827562204979270489640321649051173133821583050282819494855469955632469581913581563156995)
def q11EdgeS003G023082P01LogH1 : Rat := ((10344124031137410455106164791497353698229229896209634838757191354457209237059971889991546349117841 : Rat) / 31032270679164554713533302944702042351166262634432311113207804720891785133964620097773416350921555)
def q11EdgeS003G023082P01LogH2 : Rat := ((5109943434823304956567993052069225277879585609643151457480291289598744864 : Rat) / 25549617773131056037077368334486431080863150512682231944702172793897279395)
def q11EdgeS003G023082P01LogH3 : Rat := ((601020181776202692346098801835585570005922720693 : Rat) / 4207123449663519434829726216159264472800561659031)
def q11EdgeS003G023082P01LogH4 : Rat := ((164944845707092241962260 : Rat) / 1484496995879792687621411)
def q11EdgeS003G023082P01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G023082P01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G023082P01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G023082P01LogP1 : Rat := ((6615484037490038929 : Rat) / 1214588451174375835326609)
def q11EdgeS003G023082P01LogP2 : Rat := ((43764629050285506793856290897935467041 : Rat) / 1475225105726169152472761140731170659293703438881)
def q11EdgeS003G023082P01LogP3 : Rat := ((289524204888836612435095539000804039037411869096886439089 : Rat) / 1791791376297502631171659597483463997878714451538753928589503027104484529)
def q11EdgeS003G023082P01LogP4 : Rat := ((1915342755909094100348832294443412350361754807233553347459178750138797295681 : Rat) / 2176289112564786953936101764953130242809062574362785454692495396010592723680635695168525302532161)
def q11EdgeS003G023082P01LogP5 : Rat := ((12670919428038791956762177069775638507596502541838231389201443465926085869893999372320613565649 : Rat) / 2643295622537721455441947523128175333361505284260527844905674089303050943331798331522406132721269615783581069264161572049)
def q11EdgeS003G023082P01LogP6 : Rat := ((83824265216513042192685598791413723277468377967114492861322668027410432015471478842519927485535276761346507149921 : Rat) / 3210516336174098673829884700311064712816055750600995253840060713120652469292339099452383918196308989250538638264833989793310445251255582800351841)
theorem q11EdgeS003G023082P01LogH6_exact : hsum (q11EdgeS003G023082P01LogY ^ 2) 6 0 = q11EdgeS003G023082P01LogH6 := by
  have hBridge1 : q11EdgeS003G023082P01LogY = N3.frac (2572058327) (1102083686103) := rfl
  have hInt2 : (1102083686103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1102083686103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1214588451174375835326609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2572058327 : Int) * (2572058327 : Int) * (1214588451174375835326609 : Int) = (6615484037490038929 : Int) * 1102083686103 * 1102083686103 := rfl
  have hBridge6 : (q11EdgeS003G023082P01LogY * q11EdgeS003G023082P01LogY) = N3.frac (6615484037490038929) (1214588451174375835326609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G023082P01LogY ^ 2) = (q11EdgeS003G023082P01LogY * q11EdgeS003G023082P01LogY) := pow_two q11EdgeS003G023082P01LogY
  have hBridge8 : (q11EdgeS003G023082P01LogY ^ 2) = N3.frac (6615484037490038929) (1214588451174375835326609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G023082P01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G023082P01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G023082P01LogH5_exact : hsum (q11EdgeS003G023082P01LogY ^ 2) 5 1 = q11EdgeS003G023082P01LogH5 := by
  have hBridge1 : q11EdgeS003G023082P01LogY = N3.frac (2572058327) (1102083686103) := rfl
  have hInt2 : (1102083686103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1102083686103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1214588451174375835326609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2572058327 : Int) * (2572058327 : Int) * (1214588451174375835326609 : Int) = (6615484037490038929 : Int) * 1102083686103 * 1102083686103 := rfl
  have hBridge6 : (q11EdgeS003G023082P01LogY * q11EdgeS003G023082P01LogY) = N3.frac (6615484037490038929) (1214588451174375835326609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G023082P01LogY ^ 2) = (q11EdgeS003G023082P01LogY * q11EdgeS003G023082P01LogY) := pow_two q11EdgeS003G023082P01LogY
  have hBridge8 : (q11EdgeS003G023082P01LogY ^ 2) = N3.frac (6615484037490038929) (1214588451174375835326609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G023082P01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G023082P01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1214588451174375835326609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (6615484037490038929 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1214588451174375835326609 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G023082P01LogY ^ 2) * q11EdgeS003G023082P01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G023082P01LogY ^ 2) * q11EdgeS003G023082P01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G023082P01LogY ^ 2) * q11EdgeS003G023082P01LogH6)) = q11EdgeS003G023082P01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G023082P01LogY ^ 2) 5 0 q11EdgeS003G023082P01LogH6 q11EdgeS003G023082P01LogH5 q11EdgeS003G023082P01LogH6_exact hBridge32
theorem q11EdgeS003G023082P01LogH4_exact : hsum (q11EdgeS003G023082P01LogY ^ 2) 4 2 = q11EdgeS003G023082P01LogH4 := by
  have hBridge1 : q11EdgeS003G023082P01LogY = N3.frac (2572058327) (1102083686103) := rfl
  have hInt2 : (1102083686103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1102083686103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1214588451174375835326609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2572058327 : Int) * (2572058327 : Int) * (1214588451174375835326609 : Int) = (6615484037490038929 : Int) * 1102083686103 * 1102083686103 := rfl
  have hBridge6 : (q11EdgeS003G023082P01LogY * q11EdgeS003G023082P01LogY) = N3.frac (6615484037490038929) (1214588451174375835326609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G023082P01LogY ^ 2) = (q11EdgeS003G023082P01LogY * q11EdgeS003G023082P01LogY) := pow_two q11EdgeS003G023082P01LogY
  have hBridge8 : (q11EdgeS003G023082P01LogY ^ 2) = N3.frac (6615484037490038929) (1214588451174375835326609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G023082P01LogH4 = N3.frac (164944845707092241962260) (1484496995879792687621411) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G023082P01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1214588451174375835326609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (13360472962918134188592699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (6615484037490038929 : Int) * (1 : Int) * (13360472962918134188592699 : Int) = (6615484037490038929 : Int) * 1214588451174375835326609 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G023082P01LogY ^ 2) * q11EdgeS003G023082P01LogH5) = N3.frac (6615484037490038929) (13360472962918134188592699) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (13360472962918134188592699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1484496995879792687621411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 13360472962918134188592699 + (6615484037490038929 : Int) * 9) * (1484496995879792687621411 : Int) = (164944845707092241962260 : Int) * 9 * 13360472962918134188592699 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G023082P01LogY ^ 2) * q11EdgeS003G023082P01LogH5)) = N3.frac (164944845707092241962260) (1484496995879792687621411) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1484496995879792687621411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1484496995879792687621411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (164944845707092241962260 : Int) * 1484496995879792687621411 = (164944845707092241962260 : Int) * 1484496995879792687621411 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G023082P01LogY ^ 2) * q11EdgeS003G023082P01LogH5)) = q11EdgeS003G023082P01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G023082P01LogY ^ 2) 4 1 q11EdgeS003G023082P01LogH5 q11EdgeS003G023082P01LogH4 q11EdgeS003G023082P01LogH5_exact hBridge32
theorem q11EdgeS003G023082P01LogH3_exact : hsum (q11EdgeS003G023082P01LogY ^ 2) 3 3 = q11EdgeS003G023082P01LogH3 := by
  have hBridge1 : q11EdgeS003G023082P01LogY = N3.frac (2572058327) (1102083686103) := rfl
  have hInt2 : (1102083686103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1102083686103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1214588451174375835326609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2572058327 : Int) * (2572058327 : Int) * (1214588451174375835326609 : Int) = (6615484037490038929 : Int) * 1102083686103 * 1102083686103 := rfl
  have hBridge6 : (q11EdgeS003G023082P01LogY * q11EdgeS003G023082P01LogY) = N3.frac (6615484037490038929) (1214588451174375835326609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G023082P01LogY ^ 2) = (q11EdgeS003G023082P01LogY * q11EdgeS003G023082P01LogY) := pow_two q11EdgeS003G023082P01LogY
  have hBridge8 : (q11EdgeS003G023082P01LogY ^ 2) = N3.frac (6615484037490038929) (1214588451174375835326609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G023082P01LogH3 = N3.frac (601020181776202692346098801835585570005922720693) (4207123449663519434829726216159264472800561659031) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G023082P01LogH4 = N3.frac (164944845707092241962260) (1484496995879792687621411) := rfl
  have hInt19 : (1214588451174375835326609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1484496995879792687621411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (601017635666217062118532316594180638971508808433 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (6615484037490038929 : Int) * (164944845707092241962260 : Int) * (601017635666217062118532316594180638971508808433 : Int) = (363729997947175366640748772133004916273180 : Int) * 1214588451174375835326609 * 1484496995879792687621411 := rfl
  have hBridge23 : ((q11EdgeS003G023082P01LogY ^ 2) * q11EdgeS003G023082P01LogH4) = N3.frac (363729997947175366640748772133004916273180) (601017635666217062118532316594180638971508808433) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (601017635666217062118532316594180638971508808433 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4207123449663519434829726216159264472800561659031 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 601017635666217062118532316594180638971508808433 + (363729997947175366640748772133004916273180 : Int) * 7) * (4207123449663519434829726216159264472800561659031 : Int) = (601020181776202692346098801835585570005922720693 : Int) * 7 * 601017635666217062118532316594180638971508808433 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G023082P01LogY ^ 2) * q11EdgeS003G023082P01LogH4)) = N3.frac (601020181776202692346098801835585570005922720693) (4207123449663519434829726216159264472800561659031) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4207123449663519434829726216159264472800561659031 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4207123449663519434829726216159264472800561659031 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (601020181776202692346098801835585570005922720693 : Int) * 4207123449663519434829726216159264472800561659031 = (601020181776202692346098801835585570005922720693 : Int) * 4207123449663519434829726216159264472800561659031 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G023082P01LogY ^ 2) * q11EdgeS003G023082P01LogH4)) = q11EdgeS003G023082P01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G023082P01LogY ^ 2) 3 2 q11EdgeS003G023082P01LogH4 q11EdgeS003G023082P01LogH3 q11EdgeS003G023082P01LogH4_exact hBridge32
theorem q11EdgeS003G023082P01LogH2_exact : hsum (q11EdgeS003G023082P01LogY ^ 2) 2 4 = q11EdgeS003G023082P01LogH2 := by
  have hBridge1 : q11EdgeS003G023082P01LogY = N3.frac (2572058327) (1102083686103) := rfl
  have hInt2 : (1102083686103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1102083686103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1214588451174375835326609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2572058327 : Int) * (2572058327 : Int) * (1214588451174375835326609 : Int) = (6615484037490038929 : Int) * 1102083686103 * 1102083686103 := rfl
  have hBridge6 : (q11EdgeS003G023082P01LogY * q11EdgeS003G023082P01LogY) = N3.frac (6615484037490038929) (1214588451174375835326609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G023082P01LogY ^ 2) = (q11EdgeS003G023082P01LogY * q11EdgeS003G023082P01LogY) := pow_two q11EdgeS003G023082P01LogY
  have hBridge8 : (q11EdgeS003G023082P01LogY ^ 2) = N3.frac (6615484037490038929) (1214588451174375835326609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G023082P01LogH2 = N3.frac (5109943434823304956567993052069225277879585609643151457480291289598744864) (25549617773131056037077368334486431080863150512682231944702172793897279395) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G023082P01LogH3 = N3.frac (601020181776202692346098801835585570005922720693) (4207123449663519434829726216159264472800561659031) := rfl
  have hInt19 : (1214588451174375835326609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4207123449663519434829726216159264472800561659031 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5109923554626211207415473666897286216172630102536446388940434558779455879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (6615484037490038929 : Int) * (601020181776202692346098801835585570005922720693 : Int) * (5109923554626211207415473666897286216172630102536446388940434558779455879 : Int) = (3976039418749830503877034387812341391101421341013707971346163857797 : Int) * 1214588451174375835326609 * 4207123449663519434829726216159264472800561659031 := rfl
  have hBridge23 : ((q11EdgeS003G023082P01LogY ^ 2) * q11EdgeS003G023082P01LogH3) = N3.frac (3976039418749830503877034387812341391101421341013707971346163857797) (5109923554626211207415473666897286216172630102536446388940434558779455879) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5109923554626211207415473666897286216172630102536446388940434558779455879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (25549617773131056037077368334486431080863150512682231944702172793897279395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 5109923554626211207415473666897286216172630102536446388940434558779455879 + (3976039418749830503877034387812341391101421341013707971346163857797 : Int) * 5) * (25549617773131056037077368334486431080863150512682231944702172793897279395 : Int) = (5109943434823304956567993052069225277879585609643151457480291289598744864 : Int) * 5 * 5109923554626211207415473666897286216172630102536446388940434558779455879 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G023082P01LogY ^ 2) * q11EdgeS003G023082P01LogH3)) = N3.frac (5109943434823304956567993052069225277879585609643151457480291289598744864) (25549617773131056037077368334486431080863150512682231944702172793897279395) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (25549617773131056037077368334486431080863150512682231944702172793897279395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (25549617773131056037077368334486431080863150512682231944702172793897279395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5109943434823304956567993052069225277879585609643151457480291289598744864 : Int) * 25549617773131056037077368334486431080863150512682231944702172793897279395 = (5109943434823304956567993052069225277879585609643151457480291289598744864 : Int) * 25549617773131056037077368334486431080863150512682231944702172793897279395 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G023082P01LogY ^ 2) * q11EdgeS003G023082P01LogH3)) = q11EdgeS003G023082P01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G023082P01LogY ^ 2) 2 3 q11EdgeS003G023082P01LogH3 q11EdgeS003G023082P01LogH2 q11EdgeS003G023082P01LogH3_exact hBridge32
theorem q11EdgeS003G023082P01LogH1_exact : hsum (q11EdgeS003G023082P01LogY ^ 2) 1 5 = q11EdgeS003G023082P01LogH1 := by
  have hBridge1 : q11EdgeS003G023082P01LogY = N3.frac (2572058327) (1102083686103) := rfl
  have hInt2 : (1102083686103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1102083686103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1214588451174375835326609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2572058327 : Int) * (2572058327 : Int) * (1214588451174375835326609 : Int) = (6615484037490038929 : Int) * 1102083686103 * 1102083686103 := rfl
  have hBridge6 : (q11EdgeS003G023082P01LogY * q11EdgeS003G023082P01LogY) = N3.frac (6615484037490038929) (1214588451174375835326609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G023082P01LogY ^ 2) = (q11EdgeS003G023082P01LogY * q11EdgeS003G023082P01LogY) := pow_two q11EdgeS003G023082P01LogY
  have hBridge8 : (q11EdgeS003G023082P01LogY ^ 2) = N3.frac (6615484037490038929) (1214588451174375835326609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G023082P01LogH1 = N3.frac (10344124031137410455106164791497353698229229896209634838757191354457209237059971889991546349117841) (31032270679164554713533302944702042351166262634432311113207804720891785133964620097773416350921555) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G023082P01LogH2 = N3.frac (5109943434823304956567993052069225277879585609643151457480291289598744864) (25549617773131056037077368334486431080863150512682231944702172793897279395) := rfl
  have hInt19 : (1214588451174375835326609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (25549617773131056037077368334486431080863150512682231944702172793897279395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (31032270679164554713533302944702042351166262634432311113207804720891785133964620097773416350921555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (6615484037490038929 : Int) * (5109943434823304956567993052069225277879585609643151457480291289598744864 : Int) * (31032270679164554713533302944702042351166262634432311113207804720891785133964620097773416350921555 : Int) = (33804749225550595063809930006247840475684732197801021256447493280859071765190733740898810656 : Int) * 1214588451174375835326609 * 25549617773131056037077368334486431080863150512682231944702172793897279395 := rfl
  have hBridge23 : ((q11EdgeS003G023082P01LogY ^ 2) * q11EdgeS003G023082P01LogH2) = N3.frac (33804749225550595063809930006247840475684732197801021256447493280859071765190733740898810656) (31032270679164554713533302944702042351166262634432311113207804720891785133964620097773416350921555) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (31032270679164554713533302944702042351166262634432311113207804720891785133964620097773416350921555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (31032270679164554713533302944702042351166262634432311113207804720891785133964620097773416350921555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 31032270679164554713533302944702042351166262634432311113207804720891785133964620097773416350921555 + (33804749225550595063809930006247840475684732197801021256447493280859071765190733740898810656 : Int) * 3) * (31032270679164554713533302944702042351166262634432311113207804720891785133964620097773416350921555 : Int) = (10344124031137410455106164791497353698229229896209634838757191354457209237059971889991546349117841 : Int) * 3 * 31032270679164554713533302944702042351166262634432311113207804720891785133964620097773416350921555 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G023082P01LogY ^ 2) * q11EdgeS003G023082P01LogH2)) = N3.frac (10344124031137410455106164791497353698229229896209634838757191354457209237059971889991546349117841) (31032270679164554713533302944702042351166262634432311113207804720891785133964620097773416350921555) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (31032270679164554713533302944702042351166262634432311113207804720891785133964620097773416350921555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (31032270679164554713533302944702042351166262634432311113207804720891785133964620097773416350921555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (10344124031137410455106164791497353698229229896209634838757191354457209237059971889991546349117841 : Int) * 31032270679164554713533302944702042351166262634432311113207804720891785133964620097773416350921555 = (10344124031137410455106164791497353698229229896209634838757191354457209237059971889991546349117841 : Int) * 31032270679164554713533302944702042351166262634432311113207804720891785133964620097773416350921555 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G023082P01LogY ^ 2) * q11EdgeS003G023082P01LogH2)) = q11EdgeS003G023082P01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G023082P01LogY ^ 2) 1 4 q11EdgeS003G023082P01LogH2 q11EdgeS003G023082P01LogH1 q11EdgeS003G023082P01LogH2_exact hBridge32
theorem q11EdgeS003G023082P01LogH0_exact : hsum (q11EdgeS003G023082P01LogY ^ 2) 0 6 = q11EdgeS003G023082P01LogH0 := by
  have hBridge1 : q11EdgeS003G023082P01LogY = N3.frac (2572058327) (1102083686103) := rfl
  have hInt2 : (1102083686103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1102083686103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1214588451174375835326609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2572058327 : Int) * (2572058327 : Int) * (1214588451174375835326609 : Int) = (6615484037490038929 : Int) * 1102083686103 * 1102083686103 := rfl
  have hBridge6 : (q11EdgeS003G023082P01LogY * q11EdgeS003G023082P01LogY) = N3.frac (6615484037490038929) (1214588451174375835326609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G023082P01LogY ^ 2) = (q11EdgeS003G023082P01LogY * q11EdgeS003G023082P01LogY) := pow_two q11EdgeS003G023082P01LogY
  have hBridge8 : (q11EdgeS003G023082P01LogY ^ 2) = N3.frac (6615484037490038929) (1214588451174375835326609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G023082P01LogH0 = N3.frac (37691506012017882412029199318823793523366499080527547432768745281792074053321300008282535621040626908738941293265461589284) (37691437580630472605375918385346203827562204979270489640321649051173133821583050282819494855469955632469581913581563156995) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G023082P01LogH1 = N3.frac (10344124031137410455106164791497353698229229896209634838757191354457209237059971889991546349117841) (31032270679164554713533302944702042351166262634432311113207804720891785133964620097773416350921555) := rfl
  have hInt19 : (1214588451174375835326609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (31032270679164554713533302944702042351166262634432311113207804720891785133964620097773416350921555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (37691437580630472605375918385346203827562204979270489640321649051173133821583050282819494855469955632469581913581563156995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (6615484037490038929 : Int) * (10344124031137410455106164791497353698229229896209634838757191354457209237059971889991546349117841 : Int) * (37691437580630472605375918385346203827562204979270489640321649051173133821583050282819494855469955632469581913581563156995 : Int) = (68431387409806653280933477589695804294101257057792447096230618940231738249725463040765570671276269359379683898432289 : Int) * 1214588451174375835326609 * 31032270679164554713533302944702042351166262634432311113207804720891785133964620097773416350921555 := rfl
  have hBridge23 : ((q11EdgeS003G023082P01LogY ^ 2) * q11EdgeS003G023082P01LogH1) = N3.frac (68431387409806653280933477589695804294101257057792447096230618940231738249725463040765570671276269359379683898432289) (37691437580630472605375918385346203827562204979270489640321649051173133821583050282819494855469955632469581913581563156995) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (37691437580630472605375918385346203827562204979270489640321649051173133821583050282819494855469955632469581913581563156995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (37691437580630472605375918385346203827562204979270489640321649051173133821583050282819494855469955632469581913581563156995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 37691437580630472605375918385346203827562204979270489640321649051173133821583050282819494855469955632469581913581563156995 + (68431387409806653280933477589695804294101257057792447096230618940231738249725463040765570671276269359379683898432289 : Int) * 1) * (37691437580630472605375918385346203827562204979270489640321649051173133821583050282819494855469955632469581913581563156995 : Int) = (37691506012017882412029199318823793523366499080527547432768745281792074053321300008282535621040626908738941293265461589284 : Int) * 1 * 37691437580630472605375918385346203827562204979270489640321649051173133821583050282819494855469955632469581913581563156995 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G023082P01LogY ^ 2) * q11EdgeS003G023082P01LogH1)) = N3.frac (37691506012017882412029199318823793523366499080527547432768745281792074053321300008282535621040626908738941293265461589284) (37691437580630472605375918385346203827562204979270489640321649051173133821583050282819494855469955632469581913581563156995) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (37691437580630472605375918385346203827562204979270489640321649051173133821583050282819494855469955632469581913581563156995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (37691437580630472605375918385346203827562204979270489640321649051173133821583050282819494855469955632469581913581563156995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (37691506012017882412029199318823793523366499080527547432768745281792074053321300008282535621040626908738941293265461589284 : Int) * 37691437580630472605375918385346203827562204979270489640321649051173133821583050282819494855469955632469581913581563156995 = (37691506012017882412029199318823793523366499080527547432768745281792074053321300008282535621040626908738941293265461589284 : Int) * 37691437580630472605375918385346203827562204979270489640321649051173133821583050282819494855469955632469581913581563156995 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G023082P01LogY ^ 2) * q11EdgeS003G023082P01LogH1)) = q11EdgeS003G023082P01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G023082P01LogY ^ 2) 0 5 q11EdgeS003G023082P01LogH1 q11EdgeS003G023082P01LogH0 q11EdgeS003G023082P01LogH1_exact hBridge32
theorem q11EdgeS003G023082P01LogP0_exact : (q11EdgeS003G023082P01LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G023082P01LogP0 := by
  have hBridge1 : q11EdgeS003G023082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G023082P01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G023082P01LogP1_exact : (q11EdgeS003G023082P01LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G023082P01LogP1 := by
  have hBridge1 : q11EdgeS003G023082P01LogP1 = N3.frac (6615484037490038929) (1214588451174375835326609) := rfl
  have hBridge2 : q11EdgeS003G023082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G023082P01LogY = N3.frac (2572058327) (1102083686103) := rfl
  have hInt4 : (1102083686103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1102083686103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1214588451174375835326609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (2572058327 : Int) * (2572058327 : Int) * (1214588451174375835326609 : Int) = (6615484037490038929 : Int) * 1102083686103 * 1102083686103 := rfl
  have hBridge8 : (q11EdgeS003G023082P01LogY * q11EdgeS003G023082P01LogY) = N3.frac (6615484037490038929) (1214588451174375835326609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G023082P01LogY ^ 2) = (q11EdgeS003G023082P01LogY * q11EdgeS003G023082P01LogY) := pow_two q11EdgeS003G023082P01LogY
  have hBridge10 : (q11EdgeS003G023082P01LogY ^ 2) = N3.frac (6615484037490038929) (1214588451174375835326609) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1214588451174375835326609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1214588451174375835326609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (6615484037490038929 : Int) * (1214588451174375835326609 : Int) = (6615484037490038929 : Int) * 1 * 1214588451174375835326609 := rfl
  have hBridge15 : (q11EdgeS003G023082P01LogP0 * (q11EdgeS003G023082P01LogY ^ 2)) = N3.frac (6615484037490038929) (1214588451174375835326609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1214588451174375835326609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1214588451174375835326609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6615484037490038929 : Int) * 1214588451174375835326609 = (6615484037490038929 : Int) * 1214588451174375835326609 := rfl
  have hBridge19 : (q11EdgeS003G023082P01LogP0 * (q11EdgeS003G023082P01LogY ^ 2)) = q11EdgeS003G023082P01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G023082P01LogY ^ 2) 0 q11EdgeS003G023082P01LogP0 q11EdgeS003G023082P01LogP1 q11EdgeS003G023082P01LogP0_exact hBridge19
theorem q11EdgeS003G023082P01LogP2_exact : (q11EdgeS003G023082P01LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G023082P01LogP2 := by
  have hBridge1 : q11EdgeS003G023082P01LogP2 = N3.frac (43764629050285506793856290897935467041) (1475225105726169152472761140731170659293703438881) := rfl
  have hBridge2 : q11EdgeS003G023082P01LogP1 = N3.frac (6615484037490038929) (1214588451174375835326609) := rfl
  have hBridge3 : q11EdgeS003G023082P01LogY = N3.frac (2572058327) (1102083686103) := rfl
  have hInt4 : (1102083686103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1102083686103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1214588451174375835326609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (2572058327 : Int) * (2572058327 : Int) * (1214588451174375835326609 : Int) = (6615484037490038929 : Int) * 1102083686103 * 1102083686103 := rfl
  have hBridge8 : (q11EdgeS003G023082P01LogY * q11EdgeS003G023082P01LogY) = N3.frac (6615484037490038929) (1214588451174375835326609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G023082P01LogY ^ 2) = (q11EdgeS003G023082P01LogY * q11EdgeS003G023082P01LogY) := pow_two q11EdgeS003G023082P01LogY
  have hBridge10 : (q11EdgeS003G023082P01LogY ^ 2) = N3.frac (6615484037490038929) (1214588451174375835326609) := hBridge9.trans hBridge8
  have hInt11 : (1214588451174375835326609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1214588451174375835326609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1475225105726169152472761140731170659293703438881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6615484037490038929 : Int) * (6615484037490038929 : Int) * (1475225105726169152472761140731170659293703438881 : Int) = (43764629050285506793856290897935467041 : Int) * 1214588451174375835326609 * 1214588451174375835326609 := rfl
  have hBridge15 : (q11EdgeS003G023082P01LogP1 * (q11EdgeS003G023082P01LogY ^ 2)) = N3.frac (43764629050285506793856290897935467041) (1475225105726169152472761140731170659293703438881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1475225105726169152472761140731170659293703438881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1475225105726169152472761140731170659293703438881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (43764629050285506793856290897935467041 : Int) * 1475225105726169152472761140731170659293703438881 = (43764629050285506793856290897935467041 : Int) * 1475225105726169152472761140731170659293703438881 := rfl
  have hBridge19 : (q11EdgeS003G023082P01LogP1 * (q11EdgeS003G023082P01LogY ^ 2)) = q11EdgeS003G023082P01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G023082P01LogY ^ 2) 1 q11EdgeS003G023082P01LogP1 q11EdgeS003G023082P01LogP2 q11EdgeS003G023082P01LogP1_exact hBridge19
theorem q11EdgeS003G023082P01LogP3_exact : (q11EdgeS003G023082P01LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G023082P01LogP3 := by
  have hBridge1 : q11EdgeS003G023082P01LogP3 = N3.frac (289524204888836612435095539000804039037411869096886439089) (1791791376297502631171659597483463997878714451538753928589503027104484529) := rfl
  have hBridge2 : q11EdgeS003G023082P01LogP2 = N3.frac (43764629050285506793856290897935467041) (1475225105726169152472761140731170659293703438881) := rfl
  have hBridge3 : q11EdgeS003G023082P01LogY = N3.frac (2572058327) (1102083686103) := rfl
  have hInt4 : (1102083686103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1102083686103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1214588451174375835326609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (2572058327 : Int) * (2572058327 : Int) * (1214588451174375835326609 : Int) = (6615484037490038929 : Int) * 1102083686103 * 1102083686103 := rfl
  have hBridge8 : (q11EdgeS003G023082P01LogY * q11EdgeS003G023082P01LogY) = N3.frac (6615484037490038929) (1214588451174375835326609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G023082P01LogY ^ 2) = (q11EdgeS003G023082P01LogY * q11EdgeS003G023082P01LogY) := pow_two q11EdgeS003G023082P01LogY
  have hBridge10 : (q11EdgeS003G023082P01LogY ^ 2) = N3.frac (6615484037490038929) (1214588451174375835326609) := hBridge9.trans hBridge8
  have hInt11 : (1475225105726169152472761140731170659293703438881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1214588451174375835326609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1791791376297502631171659597483463997878714451538753928589503027104484529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (43764629050285506793856290897935467041 : Int) * (6615484037490038929 : Int) * (1791791376297502631171659597483463997878714451538753928589503027104484529 : Int) = (289524204888836612435095539000804039037411869096886439089 : Int) * 1475225105726169152472761140731170659293703438881 * 1214588451174375835326609 := rfl
  have hBridge15 : (q11EdgeS003G023082P01LogP2 * (q11EdgeS003G023082P01LogY ^ 2)) = N3.frac (289524204888836612435095539000804039037411869096886439089) (1791791376297502631171659597483463997878714451538753928589503027104484529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1791791376297502631171659597483463997878714451538753928589503027104484529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1791791376297502631171659597483463997878714451538753928589503027104484529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (289524204888836612435095539000804039037411869096886439089 : Int) * 1791791376297502631171659597483463997878714451538753928589503027104484529 = (289524204888836612435095539000804039037411869096886439089 : Int) * 1791791376297502631171659597483463997878714451538753928589503027104484529 := rfl
  have hBridge19 : (q11EdgeS003G023082P01LogP2 * (q11EdgeS003G023082P01LogY ^ 2)) = q11EdgeS003G023082P01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G023082P01LogY ^ 2) 2 q11EdgeS003G023082P01LogP2 q11EdgeS003G023082P01LogP3 q11EdgeS003G023082P01LogP2_exact hBridge19
theorem q11EdgeS003G023082P01LogP4_exact : (q11EdgeS003G023082P01LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G023082P01LogP4 := by
  have hBridge1 : q11EdgeS003G023082P01LogP4 = N3.frac (1915342755909094100348832294443412350361754807233553347459178750138797295681) (2176289112564786953936101764953130242809062574362785454692495396010592723680635695168525302532161) := rfl
  have hBridge2 : q11EdgeS003G023082P01LogP3 = N3.frac (289524204888836612435095539000804039037411869096886439089) (1791791376297502631171659597483463997878714451538753928589503027104484529) := rfl
  have hBridge3 : q11EdgeS003G023082P01LogY = N3.frac (2572058327) (1102083686103) := rfl
  have hInt4 : (1102083686103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1102083686103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1214588451174375835326609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (2572058327 : Int) * (2572058327 : Int) * (1214588451174375835326609 : Int) = (6615484037490038929 : Int) * 1102083686103 * 1102083686103 := rfl
  have hBridge8 : (q11EdgeS003G023082P01LogY * q11EdgeS003G023082P01LogY) = N3.frac (6615484037490038929) (1214588451174375835326609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G023082P01LogY ^ 2) = (q11EdgeS003G023082P01LogY * q11EdgeS003G023082P01LogY) := pow_two q11EdgeS003G023082P01LogY
  have hBridge10 : (q11EdgeS003G023082P01LogY ^ 2) = N3.frac (6615484037490038929) (1214588451174375835326609) := hBridge9.trans hBridge8
  have hInt11 : (1791791376297502631171659597483463997878714451538753928589503027104484529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1214588451174375835326609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2176289112564786953936101764953130242809062574362785454692495396010592723680635695168525302532161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (289524204888836612435095539000804039037411869096886439089 : Int) * (6615484037490038929 : Int) * (2176289112564786953936101764953130242809062574362785454692495396010592723680635695168525302532161 : Int) = (1915342755909094100348832294443412350361754807233553347459178750138797295681 : Int) * 1791791376297502631171659597483463997878714451538753928589503027104484529 * 1214588451174375835326609 := rfl
  have hBridge15 : (q11EdgeS003G023082P01LogP3 * (q11EdgeS003G023082P01LogY ^ 2)) = N3.frac (1915342755909094100348832294443412350361754807233553347459178750138797295681) (2176289112564786953936101764953130242809062574362785454692495396010592723680635695168525302532161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2176289112564786953936101764953130242809062574362785454692495396010592723680635695168525302532161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2176289112564786953936101764953130242809062574362785454692495396010592723680635695168525302532161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1915342755909094100348832294443412350361754807233553347459178750138797295681 : Int) * 2176289112564786953936101764953130242809062574362785454692495396010592723680635695168525302532161 = (1915342755909094100348832294443412350361754807233553347459178750138797295681 : Int) * 2176289112564786953936101764953130242809062574362785454692495396010592723680635695168525302532161 := rfl
  have hBridge19 : (q11EdgeS003G023082P01LogP3 * (q11EdgeS003G023082P01LogY ^ 2)) = q11EdgeS003G023082P01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G023082P01LogY ^ 2) 3 q11EdgeS003G023082P01LogP3 q11EdgeS003G023082P01LogP4 q11EdgeS003G023082P01LogP3_exact hBridge19
theorem q11EdgeS003G023082P01LogP5_exact : (q11EdgeS003G023082P01LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G023082P01LogP5 := by
  have hBridge1 : q11EdgeS003G023082P01LogP5 = N3.frac (12670919428038791956762177069775638507596502541838231389201443465926085869893999372320613565649) (2643295622537721455441947523128175333361505284260527844905674089303050943331798331522406132721269615783581069264161572049) := rfl
  have hBridge2 : q11EdgeS003G023082P01LogP4 = N3.frac (1915342755909094100348832294443412350361754807233553347459178750138797295681) (2176289112564786953936101764953130242809062574362785454692495396010592723680635695168525302532161) := rfl
  have hBridge3 : q11EdgeS003G023082P01LogY = N3.frac (2572058327) (1102083686103) := rfl
  have hInt4 : (1102083686103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1102083686103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1214588451174375835326609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (2572058327 : Int) * (2572058327 : Int) * (1214588451174375835326609 : Int) = (6615484037490038929 : Int) * 1102083686103 * 1102083686103 := rfl
  have hBridge8 : (q11EdgeS003G023082P01LogY * q11EdgeS003G023082P01LogY) = N3.frac (6615484037490038929) (1214588451174375835326609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G023082P01LogY ^ 2) = (q11EdgeS003G023082P01LogY * q11EdgeS003G023082P01LogY) := pow_two q11EdgeS003G023082P01LogY
  have hBridge10 : (q11EdgeS003G023082P01LogY ^ 2) = N3.frac (6615484037490038929) (1214588451174375835326609) := hBridge9.trans hBridge8
  have hInt11 : (2176289112564786953936101764953130242809062574362785454692495396010592723680635695168525302532161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1214588451174375835326609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2643295622537721455441947523128175333361505284260527844905674089303050943331798331522406132721269615783581069264161572049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1915342755909094100348832294443412350361754807233553347459178750138797295681 : Int) * (6615484037490038929 : Int) * (2643295622537721455441947523128175333361505284260527844905674089303050943331798331522406132721269615783581069264161572049 : Int) = (12670919428038791956762177069775638507596502541838231389201443465926085869893999372320613565649 : Int) * 2176289112564786953936101764953130242809062574362785454692495396010592723680635695168525302532161 * 1214588451174375835326609 := rfl
  have hBridge15 : (q11EdgeS003G023082P01LogP4 * (q11EdgeS003G023082P01LogY ^ 2)) = N3.frac (12670919428038791956762177069775638507596502541838231389201443465926085869893999372320613565649) (2643295622537721455441947523128175333361505284260527844905674089303050943331798331522406132721269615783581069264161572049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2643295622537721455441947523128175333361505284260527844905674089303050943331798331522406132721269615783581069264161572049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2643295622537721455441947523128175333361505284260527844905674089303050943331798331522406132721269615783581069264161572049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (12670919428038791956762177069775638507596502541838231389201443465926085869893999372320613565649 : Int) * 2643295622537721455441947523128175333361505284260527844905674089303050943331798331522406132721269615783581069264161572049 = (12670919428038791956762177069775638507596502541838231389201443465926085869893999372320613565649 : Int) * 2643295622537721455441947523128175333361505284260527844905674089303050943331798331522406132721269615783581069264161572049 := rfl
  have hBridge19 : (q11EdgeS003G023082P01LogP4 * (q11EdgeS003G023082P01LogY ^ 2)) = q11EdgeS003G023082P01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G023082P01LogY ^ 2) 4 q11EdgeS003G023082P01LogP4 q11EdgeS003G023082P01LogP5 q11EdgeS003G023082P01LogP4_exact hBridge19
theorem q11EdgeS003G023082P01LogP6_exact : (q11EdgeS003G023082P01LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G023082P01LogP6 := by
  have hBridge1 : q11EdgeS003G023082P01LogP6 = N3.frac (83824265216513042192685598791413723277468377967114492861322668027410432015471478842519927485535276761346507149921) (3210516336174098673829884700311064712816055750600995253840060713120652469292339099452383918196308989250538638264833989793310445251255582800351841) := rfl
  have hBridge2 : q11EdgeS003G023082P01LogP5 = N3.frac (12670919428038791956762177069775638507596502541838231389201443465926085869893999372320613565649) (2643295622537721455441947523128175333361505284260527844905674089303050943331798331522406132721269615783581069264161572049) := rfl
  have hBridge3 : q11EdgeS003G023082P01LogY = N3.frac (2572058327) (1102083686103) := rfl
  have hInt4 : (1102083686103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1102083686103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1214588451174375835326609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (2572058327 : Int) * (2572058327 : Int) * (1214588451174375835326609 : Int) = (6615484037490038929 : Int) * 1102083686103 * 1102083686103 := rfl
  have hBridge8 : (q11EdgeS003G023082P01LogY * q11EdgeS003G023082P01LogY) = N3.frac (6615484037490038929) (1214588451174375835326609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G023082P01LogY ^ 2) = (q11EdgeS003G023082P01LogY * q11EdgeS003G023082P01LogY) := pow_two q11EdgeS003G023082P01LogY
  have hBridge10 : (q11EdgeS003G023082P01LogY ^ 2) = N3.frac (6615484037490038929) (1214588451174375835326609) := hBridge9.trans hBridge8
  have hInt11 : (2643295622537721455441947523128175333361505284260527844905674089303050943331798331522406132721269615783581069264161572049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1214588451174375835326609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3210516336174098673829884700311064712816055750600995253840060713120652469292339099452383918196308989250538638264833989793310445251255582800351841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (12670919428038791956762177069775638507596502541838231389201443465926085869893999372320613565649 : Int) * (6615484037490038929 : Int) * (3210516336174098673829884700311064712816055750600995253840060713120652469292339099452383918196308989250538638264833989793310445251255582800351841 : Int) = (83824265216513042192685598791413723277468377967114492861322668027410432015471478842519927485535276761346507149921 : Int) * 2643295622537721455441947523128175333361505284260527844905674089303050943331798331522406132721269615783581069264161572049 * 1214588451174375835326609 := rfl
  have hBridge15 : (q11EdgeS003G023082P01LogP5 * (q11EdgeS003G023082P01LogY ^ 2)) = N3.frac (83824265216513042192685598791413723277468377967114492861322668027410432015471478842519927485535276761346507149921) (3210516336174098673829884700311064712816055750600995253840060713120652469292339099452383918196308989250538638264833989793310445251255582800351841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3210516336174098673829884700311064712816055750600995253840060713120652469292339099452383918196308989250538638264833989793310445251255582800351841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3210516336174098673829884700311064712816055750600995253840060713120652469292339099452383918196308989250538638264833989793310445251255582800351841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (83824265216513042192685598791413723277468377967114492861322668027410432015471478842519927485535276761346507149921 : Int) * 3210516336174098673829884700311064712816055750600995253840060713120652469292339099452383918196308989250538638264833989793310445251255582800351841 = (83824265216513042192685598791413723277468377967114492861322668027410432015471478842519927485535276761346507149921 : Int) * 3210516336174098673829884700311064712816055750600995253840060713120652469292339099452383918196308989250538638264833989793310445251255582800351841 := rfl
  have hBridge19 : (q11EdgeS003G023082P01LogP5 * (q11EdgeS003G023082P01LogY ^ 2)) = q11EdgeS003G023082P01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G023082P01LogY ^ 2) 5 q11EdgeS003G023082P01LogP5 q11EdgeS003G023082P01LogP6 q11EdgeS003G023082P01LogP5_exact hBridge19
def q11EdgeS003G023082P01LogPositive : QI := ⟨((1529378890131 : Rat) / 1099511627776), ((1529378890133 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G023082P01LogPositive_exact : logPos q11EdgeS003G023082P01LogArgument q11EdgeS003G023082P01LogK = q11EdgeS003G023082P01LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G023082P01LogArgument q11EdgeS003G023082P01LogK q11EdgeS003G023082P01LogDown q11EdgeS003G023082P01LogUp q11EdgeS003G023082P01LogY q11EdgeS003G023082P01LogH0 q11EdgeS003G023082P01LogP6 q11EdgeS003G023082P01LogPositive
    q11EdgeS003G023082P01LogDown_exact q11EdgeS003G023082P01LogUp_exact q11EdgeS003G023082P01LogY_exact q11EdgeS003G023082P01LogH0_exact q11EdgeS003G023082P01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G023082P01LogDown = N3.frac (552327872215) (549755813888) := rfl
  have hBridge5 : q11EdgeS003G023082P01LogUp = N3.frac (1104655744431) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G023082P01LogY = N3.frac (2572058327) (1102083686103) := rfl
  have hBridge7 : q11EdgeS003G023082P01LogH0 = N3.frac (37691506012017882412029199318823793523366499080527547432768745281792074053321300008282535621040626908738941293265461589284) (37691437580630472605375918385346203827562204979270489640321649051173133821583050282819494855469955632469581913581563156995) := rfl
  have hBridge8 : q11EdgeS003G023082P01LogP6 = N3.frac (83824265216513042192685598791413723277468377967114492861322668027410432015471478842519927485535276761346507149921) (3210516336174098673829884700311064712816055750600995253840060713120652469292339099452383918196308989250538638264833989793310445251255582800351841) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (552327872215 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 552327872214 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G023082P01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (1102083686103 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1102083686102 rfl
  have hInt15 : (0 : Int) * 1102083686103 ≤ (2572058327 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2572058327 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS003G023082P01LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (1102083686103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (37691437580630472605375918385346203827562204979270489640321649051173133821583050282819494855469955632469581913581563156995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (41539118463382371523659654228111232294077722252080881926695357644868419798532347194436105542104773935801943548343269522801747288740485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2572058327 : Int) * (37691506012017882412029199318823793523366499080527547432768745281792074053321300008282535621040626908738941293265461589284 : Int) * (41539118463382371523659654228111232294077722252080881926695357644868419798532347194436105542104773935801943548343269522801747288740485 : Int) = (96944751895381156530766547075123465977503473032908721927340323967375265551445691692768264712771660845922263022507579502216566167868 : Int) * 1102083686103 * 37691437580630472605375918385346203827562204979270489640321649051173133821583050282819494855469955632469581913581563156995 := rfl
  have hBridge21 : (q11EdgeS003G023082P01LogY * q11EdgeS003G023082P01LogH0) = N3.frac (96944751895381156530766547075123465977503473032908721927340323967375265551445691692768264712771660845922263022507579502216566167868) (41539118463382371523659654228111232294077722252080881926695357644868419798532347194436105542104773935801943548343269522801747288740485) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (41539118463382371523659654228111232294077722252080881926695357644868419798532347194436105542104773935801943548343269522801747288740485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (41539118463382371523659654228111232294077722252080881926695357644868419798532347194436105542104773935801943548343269522801747288740485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (96944751895381156530766547075123465977503473032908721927340323967375265551445691692768264712771660845922263022507579502216566167868 : Int) * (41539118463382371523659654228111232294077722252080881926695357644868419798532347194436105542104773935801943548343269522801747288740485 : Int) = (193889503790762313061533094150246931955006946065817443854680647934750531102891383385536529425543321691844526045015159004433132335736 : Int) * 1 * 41539118463382371523659654228111232294077722252080881926695357644868419798532347194436105542104773935801943548343269522801747288740485 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS003G023082P01LogY * q11EdgeS003G023082P01LogH0)) = N3.frac (193889503790762313061533094150246931955006946065817443854680647934750531102891383385536529425543321691844526045015159004433132335736) (41539118463382371523659654228111232294077722252080881926695357644868419798532347194436105542104773935801943548343269522801747288740485) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (1102083686103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (3210516336174098673829884700311064712816055750600995253840060713120652469292339099452383918196308989250538638264833989793310445251255582800351841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (3538257678064648986808083230878301669416889827023895306932462276325323489534130090623514777296506226042387825837134367390775854593515924681569284054602165623 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2572058327 : Int) * (83824265216513042192685598791413723277468377967114492861322668027410432015471478842519927485535276761346507149921 : Int) * (3538257678064648986808083230878301669416889827023895306932462276325323489534130090623514777296506226042387825837134367390775854593515924681569284054602165623 : Int) = (215600899354788828075799332864436803057886273029500163526347024533757665912060809987907701152607180646270875447319345442167 : Int) * 1102083686103 * 3210516336174098673829884700311064712816055750600995253840060713120652469292339099452383918196308989250538638264833989793310445251255582800351841 := rfl
  have hBridge31 : (q11EdgeS003G023082P01LogY * q11EdgeS003G023082P01LogP6) = N3.frac (215600899354788828075799332864436803057886273029500163526347024533757665912060809987907701152607180646270875447319345442167) (3538257678064648986808083230878301669416889827023895306932462276325323489534130090623514777296506226042387825837134367390775854593515924681569284054602165623) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (1102083686103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1102083686103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1214588451174375835326609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (2572058327 : Int) * (2572058327 : Int) * (1214588451174375835326609 : Int) = (6615484037490038929 : Int) * 1102083686103 * 1102083686103 := rfl
  have hBridge36 : (q11EdgeS003G023082P01LogY * q11EdgeS003G023082P01LogY) = N3.frac (6615484037490038929) (1214588451174375835326609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS003G023082P01LogY ^ 2) = (q11EdgeS003G023082P01LogY * q11EdgeS003G023082P01LogY) := pow_two q11EdgeS003G023082P01LogY
  have hBridge38 : (q11EdgeS003G023082P01LogY ^ 2) = N3.frac (6615484037490038929) (1214588451174375835326609) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1214588451174375835326609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1214588451174375835326609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 1214588451174375835326609 - (6615484037490038929 : Int) * 1) * (1214588451174375835326609 : Int) = (1214581835690338345287680 : Int) * 1 * 1214588451174375835326609 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS003G023082P01LogY ^ 2)) = N3.frac (1214581835690338345287680) (1214588451174375835326609) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (3538257678064648986808083230878301669416889827023895306932462276325323489534130090623514777296506226042387825837134367390775854593515924681569284054602165623 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1214588451174375835326609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3538238406279899896747070074791282187651685804301034579757758897594404830086638587877786784874628890996527151717600863381722815974346850821628521180257320960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1214581835690338345287680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (215600899354788828075799332864436803057886273029500163526347024533757665912060809987907701152607180646270875447319345442167 : Int) * 1214588451174375835326609 * (3538238406279899896747070074791282187651685804301034579757758897594404830086638587877786784874628890996527151717600863381722815974346850821628521180257320960 : Int) = (215600899354788828075799332864436803057886273029500163526347024533757665912060809987907701152607180646270875447319345442167 : Int) * 3538257678064648986808083230878301669416889827023895306932462276325323489534130090623514777296506226042387825837134367390775854593515924681569284054602165623 * (1214581835690338345287680 : Int) := rfl
  have hBridge49 : ((q11EdgeS003G023082P01LogY * q11EdgeS003G023082P01LogP6) / ((1 : Rat) - (q11EdgeS003G023082P01LogY ^ 2))) = N3.frac (215600899354788828075799332864436803057886273029500163526347024533757665912060809987907701152607180646270875447319345442167) (3538238406279899896747070074791282187651685804301034579757758897594404830086638587877786784874628890996527151717600863381722815974346850821628521180257320960) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (3538238406279899896747070074791282187651685804301034579757758897594404830086638587877786784874628890996527151717600863381722815974346850821628521180257320960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (1769119203139949948373535037395641093825842902150517289878879448797202415043319293938893392437314445498263575858800431690861407987173425410814260590128660480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (215600899354788828075799332864436803057886273029500163526347024533757665912060809987907701152607180646270875447319345442167 : Int) * (1769119203139949948373535037395641093825842902150517289878879448797202415043319293938893392437314445498263575858800431690861407987173425410814260590128660480 : Int) = (215600899354788828075799332864436803057886273029500163526347024533757665912060809987907701152607180646270875447319345442167 : Int) * 1 * 3538238406279899896747070074791282187651685804301034579757758897594404830086638587877786784874628890996527151717600863381722815974346850821628521180257320960 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS003G023082P01LogY * q11EdgeS003G023082P01LogP6) / ((1 : Rat) - (q11EdgeS003G023082P01LogY ^ 2)))) = N3.frac (215600899354788828075799332864436803057886273029500163526347024533757665912060809987907701152607180646270875447319345442167) (1769119203139949948373535037395641093825842902150517289878879448797202415043319293938893392437314445498263575858800431690861407987173425410814260590128660480) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS003G023082P01LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS003G023082P01LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS003G023082P01LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS003G023082P01LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1104655744431 : Int) * 549755813888 - (552327872215 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge70 : (q11EdgeS003G023082P01LogUp - q11EdgeS003G023082P01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1104655744430 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (552327872215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 549755813888 * (1104655744430 : Int) = (1 : Int) * 1099511627776 * (552327872215 : Int) := rfl
  have hBridge76 : ((q11EdgeS003G023082P01LogUp - q11EdgeS003G023082P01LogDown) / q11EdgeS003G023082P01LogDown) = N3.frac (1) (1104655744430) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (41539118463382371523659654228111232294077722252080881926695357644868419798532347194436105542104773935801943548343269522801747288740485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (1769119203139949948373535037395641093825842902150517289878879448797202415043319293938893392437314445498263575858800431690861407987173425410814260590128660480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (19460311234539449432108885411352052032084271923655690188667673936769226565476512233327827316810458900480899334446804748599475487858907679518956866491415265280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((193889503790762313061533094150246931955006946065817443854680647934750531102891383385536529425543321691844526045015159004433132335736 : Int) * 1769119203139949948373535037395641093825842902150517289878879448797202415043319293938893392437314445498263575858800431690861407987173425410814260590128660480 - (215600899354788828075799332864436803057886273029500163526347024533757665912060809987907701152607180646270875447319345442167 : Int) * 41539118463382371523659654228111232294077722252080881926695357644868419798532347194436105542104773935801943548343269522801747288740485) * (19460311234539449432108885411352052032084271923655690188667673936769226565476512233327827316810458900480899334446804748599475487858907679518956866491415265280 : Int) = (90833658210748120678464425404124189815229868712773047287916538935069343289417979126285442581394785763796532902891100837927554705635070902082637328573598691 : Int) * 41539118463382371523659654228111232294077722252080881926695357644868419798532347194436105542104773935801943548343269522801747288740485 * 1769119203139949948373535037395641093825842902150517289878879448797202415043319293938893392437314445498263575858800431690861407987173425410814260590128660480 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS003G023082P01LogY * q11EdgeS003G023082P01LogH0)) - ((2 : Rat) * ((q11EdgeS003G023082P01LogY * q11EdgeS003G023082P01LogP6) / ((1 : Rat) - (q11EdgeS003G023082P01LogY ^ 2))))) = N3.frac (90833658210748120678464425404124189815229868712773047287916538935069343289417979126285442581394785763796532902891100837927554705635070902082637328573598691) (19460311234539449432108885411352052032084271923655690188667673936769226565476512233327827316810458900480899334446804748599475487858907679518956866491415265280) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS003G023082P01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (19460311234539449432108885411352052032084271923655690188667673936769226565476512233327827316810458900480899334446804748599475487858907679518956866491415265280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1855879901365227645121468106398778155525614921918458002917067903210566193149234031040938121491475954101648267216377711162517117296114700271506964348928000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((90833658210748120678464425404124189815229868712773047287916538935069343289417979126285442581394785763796532902891100837927554705635070902082637328573598691 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 19460311234539449432108885411352052032084271923655690188667673936769226565476512233327827316810458900480899334446804748599475487858907679518956866491415265280) * (1855879901365227645121468106398778155525614921918458002917067903210566193149234031040938121491475954101648267216377711162517117296114700271506964348928000000000000000000000 : Int) = (2581458414868435292917904063850195259982036521914446777836451656411139329108381245204801577377618702080519023620350629777249262375423780602076170856919777108744848306931827 : Int) * 19460311234539449432108885411352052032084271923655690188667673936769226565476512233327827316810458900480899334446804748599475487858907679518956866491415265280 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS003G023082P01LogY * q11EdgeS003G023082P01LogH0)) - ((2 : Rat) * ((q11EdgeS003G023082P01LogY * q11EdgeS003G023082P01LogP6) / ((1 : Rat) - (q11EdgeS003G023082P01LogY ^ 2))))) + ((q11EdgeS003G023082P01LogK : Rat) * L2.lo)) = N3.frac (2581458414868435292917904063850195259982036521914446777836451656411139329108381245204801577377618702080519023620350629777249262375423780602076170856919777108744848306931827) (1855879901365227645121468106398778155525614921918458002917067903210566193149234031040938121491475954101648267216377711162517117296114700271506964348928000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (41539118463382371523659654228111232294077722252080881926695357644868419798532347194436105542104773935801943548343269522801747288740485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1769119203139949948373535037395641093825842902150517289878879448797202415043319293938893392437314445498263575858800431690861407987173425410814260590128660480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3892062246907889886421777082270410406416854384731138037733534787353845313095302446665565463362091780096179866889360949719895097571781535903791373298283053056 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((193889503790762313061533094150246931955006946065817443854680647934750531102891383385536529425543321691844526045015159004433132335736 : Int) * 1769119203139949948373535037395641093825842902150517289878879448797202415043319293938893392437314445498263575858800431690861407987173425410814260590128660480 + (215600899354788828075799332864436803057886273029500163526347024533757665912060809987907701152607180646270875447319345442167 : Int) * 41539118463382371523659654228111232294077722252080881926695357644868419798532347194436105542104773935801943548343269522801747288740485) * (3892062246907889886421777082270410406416854384731138037733534787353845313095302446665565463362091780096179866889360949719895097571781535903791373298283053056 : Int) = (18166731642149624135692885080825786607003134813398142974647911308947323357484925625976604443186905686489319648142166961470582412721857772268495670834665273 : Int) * 41539118463382371523659654228111232294077722252080881926695357644868419798532347194436105542104773935801943548343269522801747288740485 * 1769119203139949948373535037395641093825842902150517289878879448797202415043319293938893392437314445498263575858800431690861407987173425410814260590128660480 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS003G023082P01LogY * q11EdgeS003G023082P01LogH0)) + ((2 : Rat) * ((q11EdgeS003G023082P01LogY * q11EdgeS003G023082P01LogP6) / ((1 : Rat) - (q11EdgeS003G023082P01LogY ^ 2))))) = N3.frac (18166731642149624135692885080825786607003134813398142974647911308947323357484925625976604443186905686489319648142166961470582412721857772268495670834665273) (3892062246907889886421777082270410406416854384731138037733534787353845313095302446665565463362091780096179866889360949719895097571781535903791373298283053056) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (3892062246907889886421777082270410406416854384731138037733534787353845313095302446665565463362091780096179866889360949719895097571781535903791373298283053056 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1104655744430 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (19460311234539449432108885411352052032084271923655690188667673936769226565476512233327827316810458900480899334446804748599475487858907679518956866491415265280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((18166731642149624135692885080825786607003134813398142974647911308947323357484925625976604443186905686489319648142166961470582412721857772268495670834665273 : Int) * 1104655744430 + (1 : Int) * 3892062246907889886421777082270410406416854384731138037733534787353845313095302446665565463362091780096179866889360949719895097571781535903791373298283053056) * (19460311234539449432108885411352052032084271923655690188667673936769226565476512233327827316810458900480899334446804748599475487858907679518956866491415265280 : Int) = (90833658228364750413713689310506359097274721918655967561627905279616941621702307753062630645473093971385103700324270707626497488863578540751924413571986461 : Int) * 3892062246907889886421777082270410406416854384731138037733534787353845313095302446665565463362091780096179866889360949719895097571781535903791373298283053056 * 1104655744430 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS003G023082P01LogY * q11EdgeS003G023082P01LogH0)) + ((2 : Rat) * ((q11EdgeS003G023082P01LogY * q11EdgeS003G023082P01LogP6) / ((1 : Rat) - (q11EdgeS003G023082P01LogY ^ 2))))) + ((q11EdgeS003G023082P01LogUp - q11EdgeS003G023082P01LogDown) / q11EdgeS003G023082P01LogDown)) = N3.frac (90833658228364750413713689310506359097274721918655967561627905279616941621702307753062630645473093971385103700324270707626497488863578540751924413571986461) (19460311234539449432108885411352052032084271923655690188667673936769226565476512233327827316810458900480899334446804748599475487858907679518956866491415265280) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS003G023082P01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (19460311234539449432108885411352052032084271923655690188667673936769226565476512233327827316810458900480899334446804748599475487858907679518956866491415265280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1855879901365227645121468106398778155525614921918458002917067903210566193149234031040938121491475954101648267216377711162517117296114700271506964348928000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((90833658228364750413713689310506359097274721918655967561627905279616941621702307753062630645473093971385103700324270707626497488863578540751924413571986461 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 19460311234539449432108885411352052032084271923655690188667673936769226565476512233327827316810458900480899334446804748599475487858907679518956866491415265280) * (1855879901365227645121468106398778155525614921918458002917067903210566193149234031040938121491475954101648267216377711162517117296114700271506964348928000000000000000000000 : Int) = (2581458414870115345653630409520462466950941267400571486425803301899101954488861026975537856025521317882735002760732832657217976274284913904370733965432293428881673270785933 : Int) * 19460311234539449432108885411352052032084271923655690188667673936769226565476512233327827316810458900480899334446804748599475487858907679518956866491415265280 * 250000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS003G023082P01LogY * q11EdgeS003G023082P01LogH0)) + ((2 : Rat) * ((q11EdgeS003G023082P01LogY * q11EdgeS003G023082P01LogP6) / ((1 : Rat) - (q11EdgeS003G023082P01LogY ^ 2))))) + ((q11EdgeS003G023082P01LogUp - q11EdgeS003G023082P01LogDown) / q11EdgeS003G023082P01LogDown)) + ((q11EdgeS003G023082P01LogK : Rat) * L2.hi)) = N3.frac (2581458414870115345653630409520462466950941267400571486425803301899101954488861026975537856025521317882735002760732832657217976274284913904370733965432293428881673270785933) (1855879901365227645121468106398778155525614921918458002917067903210566193149234031040938121491475954101648267216377711162517117296114700271506964348928000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (1855879901365227645121468106398778155525614921918458002917067903210566193149234031040938121491475954101648267216377711162517117296114700271506964348928000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1529378890131 : Int) * 1855879901365227645121468106398778155525614921918458002917067903210566193149234031040938121491475954101648267216377711162517117296114700271506964348928000000000000000000000 ≤ (2581458414868435292917904063850195259982036521914446777836451656411139329108381245204801577377618702080519023620350629777249262375423780602076170856919777108744848306931827 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1664402226262432732656073326036234504691346725235129999604213976003523593356029961876423494158745406622856862433554147476069447897618445232467262653583126208810769031626752 rfl
  have hInt114 : (2581458414868435292917904063850195259982036521914446777836451656411139329108381245204801577377618702080519023620350629777249262375423780602076170856919777108744848306931827 : Int) * 1099511627776 < ((1529378890131 : Int)+1) * 1855879901365227645121468106398778155525614921918458002917067903210566193149234031040938121491475954101648267216377711162517117296114700271506964348928000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 191477675102794912465394780362543650834268196683328003312853927207042599793204069164514627332730547478791404782823563686447669398496255039039701695344873791189230968373247 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS003G023082P01LogY * q11EdgeS003G023082P01LogH0)) - ((2 : Rat) * ((q11EdgeS003G023082P01LogY * q11EdgeS003G023082P01LogP6) / ((1 : Rat) - (q11EdgeS003G023082P01LogY ^ 2))))) + ((q11EdgeS003G023082P01LogK : Rat) * L2.lo))) = N3.frac (1529378890131) 1099511627776 := root129_rdn_cert (1529378890131 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (1855879901365227645121468106398778155525614921918458002917067903210566193149234031040938121491475954101648267216377711162517117296114700271506964348928000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1529378890133 : Int)-1) * 1855879901365227645121468106398778155525614921918458002917067903210566193149234031040938121491475954101648267216377711162517117296114700271506964348928000000000000000000000 < (2581458414870115345653630409520462466950941267400571486425803301899101954488861026975537856025521317882735002760732832657217976274284913904370733965432293428881673270785933 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1655759843105201365138151718891004074505698566528348467621018118734773590806293309007602841690100745080505698552252199203592440387521104236315639528061069256431219672875007 rfl
  have hInt118 : (2581458414870115345653630409520462466950941267400571486425803301899101954488861026975537856025521317882735002760732832657217976274284913904370733965432293428881673270785933 : Int) * 1099511627776 ≤ (1529378890133 : Int) * 1855879901365227645121468106398778155525614921918458002917067903210566193149234031040938121491475954101648267216377711162517117296114700271506964348928000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 200120058260026279983316387507774081019916355390109535296049784475792602342940722033335279801375209021142568664125511958924676908593596035191324820866930743568780327124992 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS003G023082P01LogY * q11EdgeS003G023082P01LogH0)) + ((2 : Rat) * ((q11EdgeS003G023082P01LogY * q11EdgeS003G023082P01LogP6) / ((1 : Rat) - (q11EdgeS003G023082P01LogY ^ 2))))) + ((q11EdgeS003G023082P01LogUp - q11EdgeS003G023082P01LogDown) / q11EdgeS003G023082P01LogDown)) + ((q11EdgeS003G023082P01LogK : Rat) * L2.hi))) = N3.frac (1529378890133) 1099511627776 := root129_rup_cert (1529378890133 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS003G023082P01LogPositive.lo = N3.frac (1529378890131) (1099511627776) := rfl
  have hBridge121 : q11EdgeS003G023082P01LogPositive.hi = N3.frac (1529378890133) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1529378890131 : Int) * 1099511627776 = (1529378890131 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS003G023082P01LogY * q11EdgeS003G023082P01LogH0)) - ((2 : Rat) * ((q11EdgeS003G023082P01LogY * q11EdgeS003G023082P01LogP6) / ((1 : Rat) - (q11EdgeS003G023082P01LogY ^ 2))))) + ((q11EdgeS003G023082P01LogK : Rat) * L2.lo))) = q11EdgeS003G023082P01LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1529378890133 : Int) * 1099511627776 = (1529378890133 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS003G023082P01LogY * q11EdgeS003G023082P01LogH0)) + ((2 : Rat) * ((q11EdgeS003G023082P01LogY * q11EdgeS003G023082P01LogP6) / ((1 : Rat) - (q11EdgeS003G023082P01LogY ^ 2))))) + ((q11EdgeS003G023082P01LogUp - q11EdgeS003G023082P01LogDown) / q11EdgeS003G023082P01LogDown)) + ((q11EdgeS003G023082P01LogK : Rat) * L2.hi))) = q11EdgeS003G023082P01LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS003G023082P01LogValue : QI := ⟨((1529378890131 : Rat) / 1099511627776), ((1529378890133 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G023082P01LogValue_exact : logI q11EdgeS003G023082P01LogArgument = q11EdgeS003G023082P01LogValue := by
  refine q11LogI082_exact q11EdgeS003G023082P01LogArgument q11EdgeS003G023082P01LogK q11EdgeS003G023082P01LogPositive q11EdgeS003G023082P01LogValue q11EdgeS003G023082P01LogK_exact q11EdgeS003G023082P01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G023082P01LogArgument = N3.frac (26210708601569820615195789755991368349635009) (6522162905724260910143119438311276006250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6522162905724260910143119438311276006250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6522162905724260910143119438311276006249999 rfl
  have hInt7 : (0 : Int) * 6522162905724260910143119438311276006250000 < (26210708601569820615195789755991368349635009 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26210708601569820615195789755991368349635008 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G023082P01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G023082P01LogPositive.lo = N3.frac (1529378890131) (1099511627776) := rfl
  have hBridge10 : q11EdgeS003G023082P01LogPositive.hi = N3.frac (1529378890133) (1099511627776) := rfl
  have hBridge11 : q11EdgeS003G023082P01LogValue.lo = N3.frac (1529378890131) (1099511627776) := rfl
  have hBridge12 : q11EdgeS003G023082P01LogValue.hi = N3.frac (1529378890133) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1529378890131 : Int) * 1099511627776 = (1529378890131 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS003G023082P01LogPositive.lo = q11EdgeS003G023082P01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1529378890133 : Int) * 1099511627776 = (1529378890133 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS003G023082P01LogPositive.hi = q11EdgeS003G023082P01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G023082P01AtanMagnitude : Rat := ((5050216634716225321247 : Rat) / 840250286525000000000)
def q11EdgeS003G023082P01AtanReduced : Rat := ((840250286525000000000 : Rat) / 5050216634716225321247)
def q11EdgeS003G023082P01AtanRatio : Rat := ((-1689215488616225321247 : Rat) / 21041116825389901284988)
def q11EdgeS003G023082P01AtanDown : Rat := ((-22067650769 : Rat) / 274877906944)
def q11EdgeS003G023082P01AtanUp : Rat := ((-88270603075 : Rat) / 1099511627776)
def q11EdgeS003G023082P01AtanIndex : Nat := 1
theorem q11EdgeS003G023082P01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G023082P01AtanArgument = q11EdgeS003G023082P01AtanMagnitude := by
  have hBridge1 : q11EdgeS003G023082P01AtanArgument = N3.frac (5050216634716225321247) (840250286525000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (840250286525000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 840250286524999999999 rfl
  have hInt5 : (0 : Int) * 840250286525000000000 ≤ (5050216634716225321247 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5050216634716225321247 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G023082P01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G023082P01AtanMagnitude = N3.frac (5050216634716225321247) (840250286525000000000) := rfl
  have hInt8 : (840250286525000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (840250286525000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5050216634716225321247 : Int) * 840250286525000000000 = (5050216634716225321247 : Int) * 840250286525000000000 := rfl
  have hBridge11 : q11EdgeS003G023082P01AtanArgument = q11EdgeS003G023082P01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G023082P01AtanReduced_exact : q11AtanPArg082 q11EdgeS003G023082P01AtanMagnitude = q11EdgeS003G023082P01AtanReduced := by
  have hBridge1 : q11EdgeS003G023082P01AtanMagnitude = N3.frac (5050216634716225321247) (840250286525000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (840250286525000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 840250286524999999999 rfl
  have hInt5 : (1 : Int) * 840250286525000000000 < (5050216634716225321247 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4209966348191225321246 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G023082P01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (840250286525000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (5050216634716225321247 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5050216634716225321247 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 840250286525000000000 * (5050216634716225321247 : Int) = (840250286525000000000 : Int) * 1 * (5050216634716225321247 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G023082P01AtanMagnitude) = N3.frac (840250286525000000000) (5050216634716225321247) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G023082P01AtanReduced = N3.frac (840250286525000000000) (5050216634716225321247) := rfl
  have hInt14 : (5050216634716225321247 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5050216634716225321247 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (840250286525000000000 : Int) * 5050216634716225321247 = (840250286525000000000 : Int) * 5050216634716225321247 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G023082P01AtanMagnitude) = q11EdgeS003G023082P01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G023082P01AtanIndex_exact : atIdx q11EdgeS003G023082P01AtanReduced = q11EdgeS003G023082P01AtanIndex := by
  have hBridge1 : q11EdgeS003G023082P01AtanReduced = N3.frac (840250286525000000000) (5050216634716225321247) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (5050216634716225321247 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5050216634716225321246 rfl
  have hInt12 : (1 : Int) * 5050216634716225321247 ≤ (840250286525000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1671785657483774678753 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G023082P01AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (5050216634716225321247 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5050216634716225321246 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (840250286525000000000 : Int) * 8 < (3 : Int) * 5050216634716225321247 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8428647611948675963740 rfl
  have hBridge25 : q11EdgeS003G023082P01AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS003G023082P01AtanIndex]
theorem q11EdgeS003G023082P01AtanRatio_exact : (q11EdgeS003G023082P01AtanReduced - (q11EdgeS003G023082P01AtanIndex : Rat) / 4) / (1 + q11EdgeS003G023082P01AtanReduced * ((q11EdgeS003G023082P01AtanIndex : Rat) / 4)) = q11EdgeS003G023082P01AtanRatio := by
  have hBridge1 : q11EdgeS003G023082P01AtanReduced = N3.frac (840250286525000000000) (5050216634716225321247) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS003G023082P01AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS003G023082P01AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS003G023082P01AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G023082P01AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (5050216634716225321247 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (20200866538864901284988 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((840250286525000000000 : Int) * 4 - (1 : Int) * 5050216634716225321247) * (20200866538864901284988 : Int) = (-1689215488616225321247 : Int) * 5050216634716225321247 * 4 := rfl
  have hBridge16 : (q11EdgeS003G023082P01AtanReduced - ((q11EdgeS003G023082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (-1689215488616225321247) (20200866538864901284988) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (5050216634716225321247 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5050216634716225321247 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (840250286525000000000 : Int) * (1 : Int) * (5050216634716225321247 : Int) = (210062571631250000000 : Int) * 5050216634716225321247 * 4 := rfl
  have hBridge22 : (q11EdgeS003G023082P01AtanReduced * ((q11EdgeS003G023082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (210062571631250000000) (5050216634716225321247) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (5050216634716225321247 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5050216634716225321247 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 5050216634716225321247 + (210062571631250000000 : Int) * 1) * (5050216634716225321247 : Int) = (5260279206347475321247 : Int) * 1 * 5050216634716225321247 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G023082P01AtanReduced * ((q11EdgeS003G023082P01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (5260279206347475321247) (5050216634716225321247) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (20200866538864901284988 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (5050216634716225321247 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (21041116825389901284988 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5260279206347475321247 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-1689215488616225321247 : Int) * 5050216634716225321247 * (21041116825389901284988 : Int) = (-1689215488616225321247 : Int) * 20200866538864901284988 * (5260279206347475321247 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G023082P01AtanReduced - ((q11EdgeS003G023082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G023082P01AtanReduced * ((q11EdgeS003G023082P01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-1689215488616225321247) (21041116825389901284988) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G023082P01AtanRatio = N3.frac (-1689215488616225321247) (21041116825389901284988) := rfl
  have hInt35 : (21041116825389901284988 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (21041116825389901284988 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-1689215488616225321247 : Int) * 21041116825389901284988 = (-1689215488616225321247 : Int) * 21041116825389901284988 := rfl
  have hBridge38 : ((q11EdgeS003G023082P01AtanReduced - ((q11EdgeS003G023082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G023082P01AtanReduced * ((q11EdgeS003G023082P01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G023082P01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G023082P01AtanDown_exact : rdn q11EdgeS003G023082P01AtanRatio = q11EdgeS003G023082P01AtanDown := by
  have hBridge1 : q11EdgeS003G023082P01AtanRatio = N3.frac (-1689215488616225321247) (21041116825389901284988) := rfl
  have hInt2 : 0 < (21041116825389901284988 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-88270603076 : Int) * 21041116825389901284988 ≤ (-1689215488616225321247 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16880074536920617266416 rfl
  have hInt4 : (-1689215488616225321247 : Int) * 1099511627776 < ((-88270603076 : Int)+1) * 21041116825389901284988 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4161042288469284018571 rfl
  have hBridge5 : (rdn q11EdgeS003G023082P01AtanRatio) = N3.frac (-88270603076) 1099511627776 := root129_rdn_cert (-88270603076 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G023082P01AtanDown = N3.frac (-22067650769) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-88270603076 : Int) * 274877906944 = (-22067650769 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G023082P01AtanRatio) = q11EdgeS003G023082P01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G023082P01AtanUp_exact : rup q11EdgeS003G023082P01AtanRatio = q11EdgeS003G023082P01AtanUp := by
  have hBridge1 : q11EdgeS003G023082P01AtanRatio = N3.frac (-1689215488616225321247) (21041116825389901284988) := rfl
  have hInt2 : 0 < (21041116825389901284988 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-88270603075 : Int)-1) * 21041116825389901284988 < (-1689215488616225321247 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16880074536920617266415 rfl
  have hInt4 : (-1689215488616225321247 : Int) * 1099511627776 ≤ (-88270603075 : Int) * 21041116825389901284988 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4161042288469284018572 rfl
  have hBridge5 : (rup q11EdgeS003G023082P01AtanRatio) = N3.frac (-88270603075) 1099511627776 := root129_rup_cert (-88270603075 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G023082P01AtanUp = N3.frac (-88270603075) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-88270603075 : Int) * 1099511627776 = (-88270603075 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G023082P01AtanRatio) = q11EdgeS003G023082P01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G023082P01AtanH0 : Rat := ((8514735406500298560592935424789157934664987652341086097638738896254480758129149618418166081513130088157188301516900453 : Rat) / (3465 * 2 ^ 380))
def q11EdgeS003G023082P01AtanH1 : Rat := ((37499517464001498303072621703740589985952140247634890941334946262060479497130392785694776366267 : Rat) / (3465 * 2 ^ 304))
def q11EdgeS003G023082P01AtanH2 : Rat := ((297562566165885763313869915285436313961530167773724093569181128578679333 : Rat) / (3465 * 2 ^ 228))
def q11EdgeS003G023082P01AtanH3 : Rat := ((562371791790453597215536965895382061678697223935 : Rat) / (693 * 2 ^ 152))
def q11EdgeS003G023082P01AtanH4 : Rat := ((826753670090894640988247 : Rat) / (99 * 2 ^ 76))
def q11EdgeS003G023082P01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G023082P01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G023082P01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G023082P01AtanP1 : Rat := ((486981210462546291361 : Rat) / (1 * 2 ^ 76))
def q11EdgeS003G023082P01AtanP2 : Rat := ((237150699343566805509933725271815103232321 : Rat) / (1 * 2 ^ 152))
def q11EdgeS003G023082P01AtanP3 : Rat := ((115487934628369545138096555615041922937727709349427442138278881 : Rat) / (1 * 2 ^ 228))
def q11EdgeS003G023082P01AtanP4 : Rat := ((56240454199142817277793818632070460227407116390896398687727426196647322142099047041 : Rat) / (1 * 2 ^ 304))
def q11EdgeS003G023082P01AtanP5 : Rat := ((27388044462861963635020629404991022035074046257677175593300318554808199012524242216772872066746830912801 : Rat) / (1 * 2 ^ 380))
def q11EdgeS003G023082P01AtanP6 : Rat := ((13337463044726557507885317058052946661783602831984133721320595568264195258866288296975846162714733885727493360025852930612161 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS003G023082P01AtanH6_exact : hsum (-q11EdgeS003G023082P01AtanDown ^ 2) 6 0 = q11EdgeS003G023082P01AtanH6 := by
  have hBridge1 : q11EdgeS003G023082P01AtanDown = N3.frac (-22067650769) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-22067650769 : Int) * (-22067650769 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (486981210462546291361 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G023082P01AtanDown * q11EdgeS003G023082P01AtanDown) = N3.frac (486981210462546291361) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G023082P01AtanDown ^ 2) = (q11EdgeS003G023082P01AtanDown * q11EdgeS003G023082P01AtanDown) := pow_two q11EdgeS003G023082P01AtanDown
  have hBridge8 : (q11EdgeS003G023082P01AtanDown ^ 2) = N3.frac (486981210462546291361) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G023082P01AtanDown ^ 2)) = N3.frac (-486981210462546291361) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (486981210462546291361) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G023082P01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G023082P01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G023082P01AtanH5_exact : hsum (-q11EdgeS003G023082P01AtanDown ^ 2) 5 1 = q11EdgeS003G023082P01AtanH5 := by
  have hBridge1 : q11EdgeS003G023082P01AtanDown = N3.frac (-22067650769) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-22067650769 : Int) * (-22067650769 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (486981210462546291361 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G023082P01AtanDown * q11EdgeS003G023082P01AtanDown) = N3.frac (486981210462546291361) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G023082P01AtanDown ^ 2) = (q11EdgeS003G023082P01AtanDown * q11EdgeS003G023082P01AtanDown) := pow_two q11EdgeS003G023082P01AtanDown
  have hBridge8 : (q11EdgeS003G023082P01AtanDown ^ 2) = N3.frac (486981210462546291361) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G023082P01AtanDown ^ 2)) = N3.frac (-486981210462546291361) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (486981210462546291361) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G023082P01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G023082P01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-486981210462546291361 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G023082P01AtanDown ^ 2)) * q11EdgeS003G023082P01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G023082P01AtanDown ^ 2)) * q11EdgeS003G023082P01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G023082P01AtanDown ^ 2)) * q11EdgeS003G023082P01AtanH6)) = q11EdgeS003G023082P01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G023082P01AtanDown ^ 2) 5 0 q11EdgeS003G023082P01AtanH6 q11EdgeS003G023082P01AtanH5 q11EdgeS003G023082P01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_1dfc40ee2dea3562 : q11EdgeS003G023082P01AtanH4 = N3.frac (826753670090894640988247) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS003G023082P01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G023082P01AtanH4_exact : hsum (-q11EdgeS003G023082P01AtanDown ^ 2) 4 2 = q11EdgeS003G023082P01AtanH4 := by
  have hBridge1 : q11EdgeS003G023082P01AtanDown = N3.frac (-22067650769) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-22067650769 : Int) * (-22067650769 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (486981210462546291361 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G023082P01AtanDown * q11EdgeS003G023082P01AtanDown) = N3.frac (486981210462546291361) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G023082P01AtanDown ^ 2) = (q11EdgeS003G023082P01AtanDown * q11EdgeS003G023082P01AtanDown) := pow_two q11EdgeS003G023082P01AtanDown
  have hBridge8 : (q11EdgeS003G023082P01AtanDown ^ 2) = N3.frac (486981210462546291361) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G023082P01AtanDown ^ 2)) = N3.frac (-486981210462546291361) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (486981210462546291361) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G023082P01AtanH4 = N3.frac (826753670090894640988247) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_1dfc40ee2dea3562
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G023082P01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-486981210462546291361 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-486981210462546291361 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G023082P01AtanDown ^ 2)) * q11EdgeS003G023082P01AtanH5) = N3.frac (-486981210462546291361) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-486981210462546291361 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (826753670090894640988247 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G023082P01AtanDown ^ 2)) * q11EdgeS003G023082P01AtanH5)) = N3.frac (826753670090894640988247) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (826753670090894640988247 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (826753670090894640988247 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G023082P01AtanDown ^ 2)) * q11EdgeS003G023082P01AtanH5)) = q11EdgeS003G023082P01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G023082P01AtanDown ^ 2) 4 1 q11EdgeS003G023082P01AtanH5 q11EdgeS003G023082P01AtanH4 q11EdgeS003G023082P01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_cd22afaa59ec1df1 : q11EdgeS003G023082P01AtanH3 = N3.frac (562371791790453597215536965895382061678697223935) (((693 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS003G023082P01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G023082P01AtanH3_exact : hsum (-q11EdgeS003G023082P01AtanDown ^ 2) 3 3 = q11EdgeS003G023082P01AtanH3 := by
  have hBridge1 : q11EdgeS003G023082P01AtanDown = N3.frac (-22067650769) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-22067650769 : Int) * (-22067650769 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (486981210462546291361 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G023082P01AtanDown * q11EdgeS003G023082P01AtanDown) = N3.frac (486981210462546291361) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G023082P01AtanDown ^ 2) = (q11EdgeS003G023082P01AtanDown * q11EdgeS003G023082P01AtanDown) := pow_two q11EdgeS003G023082P01AtanDown
  have hBridge8 : (q11EdgeS003G023082P01AtanDown ^ 2) = N3.frac (486981210462546291361) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G023082P01AtanDown ^ 2)) = N3.frac (-486981210462546291361) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (486981210462546291361) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G023082P01AtanH3 = N3.frac (562371791790453597215536965895382061678697223935) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_cd22afaa59ec1df1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G023082P01AtanH4 = N3.frac (826753670090894640988247) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_1dfc40ee2dea3562
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-486981210462546291361 : Int) * (826753670090894640988247 : Int) * (((99 * 2 ^ 152 : Nat) : Int) : Int) = (-402613503015216526220611143802573189838634167 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G023082P01AtanDown ^ 2)) * q11EdgeS003G023082P01AtanH4) = N3.frac (-402613503015216526220611143802573189838634167) (((99 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 152 : Nat) : Int) + (-402613503015216526220611143802573189838634167 : Int) * 7) * (((693 * 2 ^ 152 : Nat) : Int) : Int) = (562371791790453597215536965895382061678697223935 : Int) * 7 * ((99 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G023082P01AtanDown ^ 2)) * q11EdgeS003G023082P01AtanH4)) = N3.frac (562371791790453597215536965895382061678697223935) (((693 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (562371791790453597215536965895382061678697223935 : Int) * ((693 * 2 ^ 152 : Nat) : Int) = (562371791790453597215536965895382061678697223935 : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G023082P01AtanDown ^ 2)) * q11EdgeS003G023082P01AtanH4)) = q11EdgeS003G023082P01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G023082P01AtanDown ^ 2) 3 2 q11EdgeS003G023082P01AtanH4 q11EdgeS003G023082P01AtanH3 q11EdgeS003G023082P01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_63bd3d1d61b55ab6 : q11EdgeS003G023082P01AtanH2 = N3.frac (297562566165885763313869915285436313961530167773724093569181128578679333) (((3465 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS003G023082P01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G023082P01AtanH2_exact : hsum (-q11EdgeS003G023082P01AtanDown ^ 2) 2 4 = q11EdgeS003G023082P01AtanH2 := by
  have hBridge1 : q11EdgeS003G023082P01AtanDown = N3.frac (-22067650769) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-22067650769 : Int) * (-22067650769 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (486981210462546291361 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G023082P01AtanDown * q11EdgeS003G023082P01AtanDown) = N3.frac (486981210462546291361) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G023082P01AtanDown ^ 2) = (q11EdgeS003G023082P01AtanDown * q11EdgeS003G023082P01AtanDown) := pow_two q11EdgeS003G023082P01AtanDown
  have hBridge8 : (q11EdgeS003G023082P01AtanDown ^ 2) = N3.frac (486981210462546291361) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G023082P01AtanDown ^ 2)) = N3.frac (-486981210462546291361) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (486981210462546291361) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G023082P01AtanH2 = N3.frac (297562566165885763313869915285436313961530167773724093569181128578679333) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_63bd3d1d61b55ab6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G023082P01AtanH3 = N3.frac (562371791790453597215536965895382061678697223935) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_cd22afaa59ec1df1
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-486981210462546291361 : Int) * (562371791790453597215536965895382061678697223935 : Int) * (((693 * 2 ^ 228 : Nat) : Int) : Int) = (-273864495896106145879589599887470189551697916681154820259140372925535 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G023082P01AtanDown ^ 2)) * q11EdgeS003G023082P01AtanH3) = N3.frac (-273864495896106145879589599887470189551697916681154820259140372925535) (((693 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 228 : Nat) : Int) + (-273864495896106145879589599887470189551697916681154820259140372925535 : Int) * 5) * (((3465 * 2 ^ 228 : Nat) : Int) : Int) = (297562566165885763313869915285436313961530167773724093569181128578679333 : Int) * 5 * ((693 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G023082P01AtanDown ^ 2)) * q11EdgeS003G023082P01AtanH3)) = N3.frac (297562566165885763313869915285436313961530167773724093569181128578679333) (((3465 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (297562566165885763313869915285436313961530167773724093569181128578679333 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) = (297562566165885763313869915285436313961530167773724093569181128578679333 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G023082P01AtanDown ^ 2)) * q11EdgeS003G023082P01AtanH3)) = q11EdgeS003G023082P01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G023082P01AtanDown ^ 2) 2 3 q11EdgeS003G023082P01AtanH3 q11EdgeS003G023082P01AtanH2 q11EdgeS003G023082P01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_be9b69736193fce1 : q11EdgeS003G023082P01AtanH1 = N3.frac (37499517464001498303072621703740589985952140247634890941334946262060479497130392785694776366267) (((3465 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS003G023082P01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G023082P01AtanH1_exact : hsum (-q11EdgeS003G023082P01AtanDown ^ 2) 1 5 = q11EdgeS003G023082P01AtanH1 := by
  have hBridge1 : q11EdgeS003G023082P01AtanDown = N3.frac (-22067650769) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-22067650769 : Int) * (-22067650769 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (486981210462546291361 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G023082P01AtanDown * q11EdgeS003G023082P01AtanDown) = N3.frac (486981210462546291361) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G023082P01AtanDown ^ 2) = (q11EdgeS003G023082P01AtanDown * q11EdgeS003G023082P01AtanDown) := pow_two q11EdgeS003G023082P01AtanDown
  have hBridge8 : (q11EdgeS003G023082P01AtanDown ^ 2) = N3.frac (486981210462546291361) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G023082P01AtanDown ^ 2)) = N3.frac (-486981210462546291361) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (486981210462546291361) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G023082P01AtanH1 = N3.frac (37499517464001498303072621703740589985952140247634890941334946262060479497130392785694776366267) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_be9b69736193fce1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G023082P01AtanH2 = N3.frac (297562566165885763313869915285436313961530167773724093569181128578679333) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_63bd3d1d61b55ab6
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-486981210462546291361 : Int) * (297562566165885763313869915285436313961530167773724093569181128578679333 : Int) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (-144907378659804571168254618064718430278995667311610970420929242008486922496069544574407142213 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G023082P01AtanDown ^ 2)) * q11EdgeS003G023082P01AtanH2) = N3.frac (-144907378659804571168254618064718430278995667311610970420929242008486922496069544574407142213) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) + (-144907378659804571168254618064718430278995667311610970420929242008486922496069544574407142213 : Int) * 3) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (37499517464001498303072621703740589985952140247634890941334946262060479497130392785694776366267 : Int) * 3 * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G023082P01AtanDown ^ 2)) * q11EdgeS003G023082P01AtanH2)) = N3.frac (37499517464001498303072621703740589985952140247634890941334946262060479497130392785694776366267) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (37499517464001498303072621703740589985952140247634890941334946262060479497130392785694776366267 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) = (37499517464001498303072621703740589985952140247634890941334946262060479497130392785694776366267 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G023082P01AtanDown ^ 2)) * q11EdgeS003G023082P01AtanH2)) = q11EdgeS003G023082P01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G023082P01AtanDown ^ 2) 1 4 q11EdgeS003G023082P01AtanH2 q11EdgeS003G023082P01AtanH1 q11EdgeS003G023082P01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_3b0143e935ed8c84 : q11EdgeS003G023082P01AtanH0 = N3.frac (8514735406500298560592935424789157934664987652341086097638738896254480758129149618418166081513130088157188301516900453) (((3465 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS003G023082P01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G023082P01AtanH0_exact : hsum (-q11EdgeS003G023082P01AtanDown ^ 2) 0 6 = q11EdgeS003G023082P01AtanH0 := by
  have hBridge1 : q11EdgeS003G023082P01AtanDown = N3.frac (-22067650769) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-22067650769 : Int) * (-22067650769 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (486981210462546291361 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G023082P01AtanDown * q11EdgeS003G023082P01AtanDown) = N3.frac (486981210462546291361) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G023082P01AtanDown ^ 2) = (q11EdgeS003G023082P01AtanDown * q11EdgeS003G023082P01AtanDown) := pow_two q11EdgeS003G023082P01AtanDown
  have hBridge8 : (q11EdgeS003G023082P01AtanDown ^ 2) = N3.frac (486981210462546291361) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G023082P01AtanDown ^ 2)) = N3.frac (-486981210462546291361) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (486981210462546291361) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G023082P01AtanH0 = N3.frac (8514735406500298560592935424789157934664987652341086097638738896254480758129149618418166081513130088157188301516900453) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_3b0143e935ed8c84
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G023082P01AtanH1 = N3.frac (37499517464001498303072621703740589985952140247634890941334946262060479497130392785694776366267) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_be9b69736193fce1
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-486981210462546291361 : Int) * (37499517464001498303072621703740589985952140247634890941334946262060479497130392785694776366267 : Int) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (-18261560406380843816244196898193429997593383419087196388813394102483363010715054616235954310384455304997072633919387 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G023082P01AtanDown ^ 2)) * q11EdgeS003G023082P01AtanH1) = N3.frac (-18261560406380843816244196898193429997593383419087196388813394102483363010715054616235954310384455304997072633919387) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) + (-18261560406380843816244196898193429997593383419087196388813394102483363010715054616235954310384455304997072633919387 : Int) * 1) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (8514735406500298560592935424789157934664987652341086097638738896254480758129149618418166081513130088157188301516900453 : Int) * 1 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G023082P01AtanDown ^ 2)) * q11EdgeS003G023082P01AtanH1)) = N3.frac (8514735406500298560592935424789157934664987652341086097638738896254480758129149618418166081513130088157188301516900453) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8514735406500298560592935424789157934664987652341086097638738896254480758129149618418166081513130088157188301516900453 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) = (8514735406500298560592935424789157934664987652341086097638738896254480758129149618418166081513130088157188301516900453 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G023082P01AtanDown ^ 2)) * q11EdgeS003G023082P01AtanH1)) = q11EdgeS003G023082P01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G023082P01AtanDown ^ 2) 0 5 q11EdgeS003G023082P01AtanH1 q11EdgeS003G023082P01AtanH0 q11EdgeS003G023082P01AtanH1_exact hBridge33
theorem q11EdgeS003G023082P01AtanP0_exact : (q11EdgeS003G023082P01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G023082P01AtanP0 := by
  have hBridge1 : q11EdgeS003G023082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G023082P01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_0e578ccefd4045c8 : q11EdgeS003G023082P01AtanP1 = N3.frac (486981210462546291361) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS003G023082P01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G023082P01AtanP1_exact : (q11EdgeS003G023082P01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G023082P01AtanP1 := by
  have hBridge1 : q11EdgeS003G023082P01AtanP1 = N3.frac (486981210462546291361) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_0e578ccefd4045c8
  have hBridge2 : q11EdgeS003G023082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G023082P01AtanDown = N3.frac (-22067650769) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-22067650769 : Int) * (-22067650769 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (486981210462546291361 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G023082P01AtanDown * q11EdgeS003G023082P01AtanDown) = N3.frac (486981210462546291361) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G023082P01AtanDown ^ 2) = (q11EdgeS003G023082P01AtanDown * q11EdgeS003G023082P01AtanDown) := pow_two q11EdgeS003G023082P01AtanDown
  have hBridge10 : (q11EdgeS003G023082P01AtanDown ^ 2) = N3.frac (486981210462546291361) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (486981210462546291361 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (486981210462546291361 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G023082P01AtanP0 * (q11EdgeS003G023082P01AtanDown ^ 2)) = N3.frac (486981210462546291361) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (486981210462546291361 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (486981210462546291361 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G023082P01AtanP0 * (q11EdgeS003G023082P01AtanDown ^ 2)) = q11EdgeS003G023082P01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G023082P01AtanDown ^ 2) 0 q11EdgeS003G023082P01AtanP0 q11EdgeS003G023082P01AtanP1 q11EdgeS003G023082P01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_eed733f35b7836c1 : q11EdgeS003G023082P01AtanP2 = N3.frac (237150699343566805509933725271815103232321) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS003G023082P01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G023082P01AtanP2_exact : (q11EdgeS003G023082P01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G023082P01AtanP2 := by
  have hBridge1 : q11EdgeS003G023082P01AtanP2 = N3.frac (237150699343566805509933725271815103232321) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_eed733f35b7836c1
  have hBridge2 : q11EdgeS003G023082P01AtanP1 = N3.frac (486981210462546291361) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_0e578ccefd4045c8
  have hBridge3 : q11EdgeS003G023082P01AtanDown = N3.frac (-22067650769) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-22067650769 : Int) * (-22067650769 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (486981210462546291361 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G023082P01AtanDown * q11EdgeS003G023082P01AtanDown) = N3.frac (486981210462546291361) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G023082P01AtanDown ^ 2) = (q11EdgeS003G023082P01AtanDown * q11EdgeS003G023082P01AtanDown) := pow_two q11EdgeS003G023082P01AtanDown
  have hBridge10 : (q11EdgeS003G023082P01AtanDown ^ 2) = N3.frac (486981210462546291361) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (486981210462546291361 : Int) * (486981210462546291361 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (237150699343566805509933725271815103232321 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G023082P01AtanP1 * (q11EdgeS003G023082P01AtanDown ^ 2)) = N3.frac (237150699343566805509933725271815103232321) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (237150699343566805509933725271815103232321 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (237150699343566805509933725271815103232321 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G023082P01AtanP1 * (q11EdgeS003G023082P01AtanDown ^ 2)) = q11EdgeS003G023082P01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G023082P01AtanDown ^ 2) 1 q11EdgeS003G023082P01AtanP1 q11EdgeS003G023082P01AtanP2 q11EdgeS003G023082P01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_2b83839212da90ae : q11EdgeS003G023082P01AtanP3 = N3.frac (115487934628369545138096555615041922937727709349427442138278881) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS003G023082P01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G023082P01AtanP3_exact : (q11EdgeS003G023082P01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G023082P01AtanP3 := by
  have hBridge1 : q11EdgeS003G023082P01AtanP3 = N3.frac (115487934628369545138096555615041922937727709349427442138278881) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_2b83839212da90ae
  have hBridge2 : q11EdgeS003G023082P01AtanP2 = N3.frac (237150699343566805509933725271815103232321) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_eed733f35b7836c1
  have hBridge3 : q11EdgeS003G023082P01AtanDown = N3.frac (-22067650769) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-22067650769 : Int) * (-22067650769 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (486981210462546291361 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G023082P01AtanDown * q11EdgeS003G023082P01AtanDown) = N3.frac (486981210462546291361) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G023082P01AtanDown ^ 2) = (q11EdgeS003G023082P01AtanDown * q11EdgeS003G023082P01AtanDown) := pow_two q11EdgeS003G023082P01AtanDown
  have hBridge10 : (q11EdgeS003G023082P01AtanDown ^ 2) = N3.frac (486981210462546291361) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (237150699343566805509933725271815103232321 : Int) * (486981210462546291361 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (115487934628369545138096555615041922937727709349427442138278881 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G023082P01AtanP2 * (q11EdgeS003G023082P01AtanDown ^ 2)) = N3.frac (115487934628369545138096555615041922937727709349427442138278881) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (115487934628369545138096555615041922937727709349427442138278881 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (115487934628369545138096555615041922937727709349427442138278881 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G023082P01AtanP2 * (q11EdgeS003G023082P01AtanDown ^ 2)) = q11EdgeS003G023082P01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G023082P01AtanDown ^ 2) 2 q11EdgeS003G023082P01AtanP2 q11EdgeS003G023082P01AtanP3 q11EdgeS003G023082P01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_cb98441a6732d683 : q11EdgeS003G023082P01AtanP4 = N3.frac (56240454199142817277793818632070460227407116390896398687727426196647322142099047041) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS003G023082P01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G023082P01AtanP4_exact : (q11EdgeS003G023082P01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G023082P01AtanP4 := by
  have hBridge1 : q11EdgeS003G023082P01AtanP4 = N3.frac (56240454199142817277793818632070460227407116390896398687727426196647322142099047041) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_cb98441a6732d683
  have hBridge2 : q11EdgeS003G023082P01AtanP3 = N3.frac (115487934628369545138096555615041922937727709349427442138278881) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_2b83839212da90ae
  have hBridge3 : q11EdgeS003G023082P01AtanDown = N3.frac (-22067650769) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-22067650769 : Int) * (-22067650769 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (486981210462546291361 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G023082P01AtanDown * q11EdgeS003G023082P01AtanDown) = N3.frac (486981210462546291361) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G023082P01AtanDown ^ 2) = (q11EdgeS003G023082P01AtanDown * q11EdgeS003G023082P01AtanDown) := pow_two q11EdgeS003G023082P01AtanDown
  have hBridge10 : (q11EdgeS003G023082P01AtanDown ^ 2) = N3.frac (486981210462546291361) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (115487934628369545138096555615041922937727709349427442138278881 : Int) * (486981210462546291361 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (56240454199142817277793818632070460227407116390896398687727426196647322142099047041 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G023082P01AtanP3 * (q11EdgeS003G023082P01AtanDown ^ 2)) = N3.frac (56240454199142817277793818632070460227407116390896398687727426196647322142099047041) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (56240454199142817277793818632070460227407116390896398687727426196647322142099047041 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (56240454199142817277793818632070460227407116390896398687727426196647322142099047041 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G023082P01AtanP3 * (q11EdgeS003G023082P01AtanDown ^ 2)) = q11EdgeS003G023082P01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G023082P01AtanDown ^ 2) 3 q11EdgeS003G023082P01AtanP3 q11EdgeS003G023082P01AtanP4 q11EdgeS003G023082P01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_88f19565078849bc : q11EdgeS003G023082P01AtanP5 = N3.frac (27388044462861963635020629404991022035074046257677175593300318554808199012524242216772872066746830912801) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS003G023082P01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G023082P01AtanP5_exact : (q11EdgeS003G023082P01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G023082P01AtanP5 := by
  have hBridge1 : q11EdgeS003G023082P01AtanP5 = N3.frac (27388044462861963635020629404991022035074046257677175593300318554808199012524242216772872066746830912801) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_88f19565078849bc
  have hBridge2 : q11EdgeS003G023082P01AtanP4 = N3.frac (56240454199142817277793818632070460227407116390896398687727426196647322142099047041) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_cb98441a6732d683
  have hBridge3 : q11EdgeS003G023082P01AtanDown = N3.frac (-22067650769) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-22067650769 : Int) * (-22067650769 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (486981210462546291361 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G023082P01AtanDown * q11EdgeS003G023082P01AtanDown) = N3.frac (486981210462546291361) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G023082P01AtanDown ^ 2) = (q11EdgeS003G023082P01AtanDown * q11EdgeS003G023082P01AtanDown) := pow_two q11EdgeS003G023082P01AtanDown
  have hBridge10 : (q11EdgeS003G023082P01AtanDown ^ 2) = N3.frac (486981210462546291361) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (56240454199142817277793818632070460227407116390896398687727426196647322142099047041 : Int) * (486981210462546291361 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (27388044462861963635020629404991022035074046257677175593300318554808199012524242216772872066746830912801 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G023082P01AtanP4 * (q11EdgeS003G023082P01AtanDown ^ 2)) = N3.frac (27388044462861963635020629404991022035074046257677175593300318554808199012524242216772872066746830912801) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (27388044462861963635020629404991022035074046257677175593300318554808199012524242216772872066746830912801 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (27388044462861963635020629404991022035074046257677175593300318554808199012524242216772872066746830912801 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G023082P01AtanP4 * (q11EdgeS003G023082P01AtanDown ^ 2)) = q11EdgeS003G023082P01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G023082P01AtanDown ^ 2) 4 q11EdgeS003G023082P01AtanP4 q11EdgeS003G023082P01AtanP5 q11EdgeS003G023082P01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_0db5160a9e92bf57 : q11EdgeS003G023082P01AtanP6 = N3.frac (13337463044726557507885317058052946661783602831984133721320595568264195258866288296975846162714733885727493360025852930612161) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS003G023082P01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G023082P01AtanP6_exact : (q11EdgeS003G023082P01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G023082P01AtanP6 := by
  have hBridge1 : q11EdgeS003G023082P01AtanP6 = N3.frac (13337463044726557507885317058052946661783602831984133721320595568264195258866288296975846162714733885727493360025852930612161) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_0db5160a9e92bf57
  have hBridge2 : q11EdgeS003G023082P01AtanP5 = N3.frac (27388044462861963635020629404991022035074046257677175593300318554808199012524242216772872066746830912801) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_88f19565078849bc
  have hBridge3 : q11EdgeS003G023082P01AtanDown = N3.frac (-22067650769) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-22067650769 : Int) * (-22067650769 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (486981210462546291361 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G023082P01AtanDown * q11EdgeS003G023082P01AtanDown) = N3.frac (486981210462546291361) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G023082P01AtanDown ^ 2) = (q11EdgeS003G023082P01AtanDown * q11EdgeS003G023082P01AtanDown) := pow_two q11EdgeS003G023082P01AtanDown
  have hBridge10 : (q11EdgeS003G023082P01AtanDown ^ 2) = N3.frac (486981210462546291361) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (27388044462861963635020629404991022035074046257677175593300318554808199012524242216772872066746830912801 : Int) * (486981210462546291361 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (13337463044726557507885317058052946661783602831984133721320595568264195258866288296975846162714733885727493360025852930612161 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G023082P01AtanP5 * (q11EdgeS003G023082P01AtanDown ^ 2)) = N3.frac (13337463044726557507885317058052946661783602831984133721320595568264195258866288296975846162714733885727493360025852930612161) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (13337463044726557507885317058052946661783602831984133721320595568264195258866288296975846162714733885727493360025852930612161 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (13337463044726557507885317058052946661783602831984133721320595568264195258866288296975846162714733885727493360025852930612161 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G023082P01AtanP5 * (q11EdgeS003G023082P01AtanDown ^ 2)) = q11EdgeS003G023082P01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G023082P01AtanDown ^ 2) 5 q11EdgeS003G023082P01AtanP5 q11EdgeS003G023082P01AtanP6 q11EdgeS003G023082P01AtanP5_exact hBridge19
def q11EdgeS003G023082P01AtanSeries : QI := ⟨((-184565397384537516134687374261962142913844585303000265673699552134681502056220805981717230399326978498861774762151369159193338266173571120802532042142361 : Rat) / (45045 * 2 ^ 494)), ((-184565397382440087630707109868484895890146472931085357747203085146100263672848585915312616350597404644887686945817776338493657865965064045256187878116711 : Rat) / (45045 * 2 ^ 494))⟩
def q11EdgeS003G023082P01AtanShifted : QI := ⟨((36224557506314812182124348792956983921732677288233113350035983645499493296235284682780947886662381458317396964697011066819475420390824592118216570815610587135006059191 : Rat) / (4295825958251953125 * 2 ^ 494)), ((36224557506514838552038219904004113598352098906798661583603118933614665329873600783023199033748986675332805574300342522471150476291631286792986224403935990855406343497 : Rat) / (4295825958251953125 * 2 ^ 494))⟩
def q11EdgeS003G023082P01AtanPositive : QI := ⟨((308906794716352425748143774353347619503990876440421141718204855742765151711653158671713003142164575972466996639574907912556764993410435125880960573125149647421601589943 : Rat) / (4295825958251953125 * 2 ^ 494)), ((308906794716552452119156232678839935665474235927861949141166097306945508319435621062942167335931933864156773908650856523215427581439083705933272836592174588732797506889 : Rat) / (4295825958251953125 * 2 ^ 494))⟩
def q11EdgeS003G023082P01AtanValue : QI := ⟨((772916815851 : Rat) / 549755813888), ((193229203963 : Rat) / 137438953472)⟩
private theorem root158SharedFracBridge_a029b9e13ecf6490 : q11EdgeS003G023082P01AtanSeries.lo = N3.frac (-184565397384537516134687374261962142913844585303000265673699552134681502056220805981717230399326978498861774762151369159193338266173571120802532042142361) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G023082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b8097ab1646dbe1a : q11EdgeS003G023082P01AtanSeries.hi = N3.frac (-184565397382440087630707109868484895890146472931085357747203085146100263672848585915312616350597404644887686945817776338493657865965064045256187878116711) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G023082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G023082P01AtanSeries_exact : atser q11EdgeS003G023082P01AtanRatio = q11EdgeS003G023082P01AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G023082P01AtanRatio q11EdgeS003G023082P01AtanDown q11EdgeS003G023082P01AtanUp q11EdgeS003G023082P01AtanH0 q11EdgeS003G023082P01AtanP6 q11EdgeS003G023082P01AtanSeries
    q11EdgeS003G023082P01AtanDown_exact q11EdgeS003G023082P01AtanUp_exact q11EdgeS003G023082P01AtanH0_exact q11EdgeS003G023082P01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G023082P01AtanDown = N3.frac (-22067650769) (274877906944) := rfl
  have hBridge5 : q11EdgeS003G023082P01AtanUp = N3.frac (-88270603075) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G023082P01AtanH0 = N3.frac (8514735406500298560592935424789157934664987652341086097638738896254480758129149618418166081513130088157188301516900453) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_3b0143e935ed8c84
  have hBridge7 : q11EdgeS003G023082P01AtanP6 = N3.frac (13337463044726557507885317058052946661783602831984133721320595568264195258866288296975846162714733885727493360025852930612161) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_0db5160a9e92bf57
  have hInt8 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-22067650769 : Int) * 1 < (0 : Int) * 274877906944 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22067650768 rfl
  have hBridge11 : q11EdgeS003G023082P01AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-22067650769 : Int) * (8514735406500298560592935424789157934664987652341086097638738896254480758129149618418166081513130088157188301516900453 : Int) * (((3465 * 2 ^ 418 : Nat) : Int) : Int) = (-187900207341087841129398284522815802759772266523560273272852725488120403521824431578201699292272941873519014214847232148141898357 : Int) * 274877906944 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G023082P01AtanDown * q11EdgeS003G023082P01AtanH0) = N3.frac (-187900207341087841129398284522815802759772266523560273272852725488120403521824431578201699292272941873519014214847232148141898357) (((3465 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS003G023082P01AtanDown) = N3.frac (22067650769) (274877906944) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-22067650769) (274877906944))
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (22067650769 : Int) * (13337463044726557507885317058052946661783602831984133721320595568264195258866288296975846162714733885727493360025852930612161 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (294326476615469098183608140539950926043624905946825246311099272487543360499486801004934731947057496361004676970816907284104358332401809 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS003G023082P01AtanDown) * q11EdgeS003G023082P01AtanP6) = N3.frac (294326476615469098183608140539950926043624905946825246311099272487543360499486801004934731947057496361004676970816907284104358332401809) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (294326476615469098183608140539950926043624905946825246311099272487543360499486801004934731947057496361004676970816907284104358332401809 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (294326476615469098183608140539950926043624905946825246311099272487543360499486801004934731947057496361004676970816907284104358332401809 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS003G023082P01AtanDown) * q11EdgeS003G023082P01AtanP6) / (13 : Rat)) = N3.frac (294326476615469098183608140539950926043624905946825246311099272487543360499486801004934731947057496361004676970816907284104358332401809) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-187900207341087841129398284522815802759772266523560273272852725488120403521824431578201699292272941873519014214847232148141898357 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (294326476615469098183608140539950926043624905946825246311099272487543360499486801004934731947057496361004676970816907284104358332401809 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (-184565397384537516134687374261962142913844585303000265673699552134681502056220805981717230399326978498861774762151369159193338266173571120802532042142361 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS003G023082P01AtanDown * q11EdgeS003G023082P01AtanH0) - (((-q11EdgeS003G023082P01AtanDown) * q11EdgeS003G023082P01AtanP6) / (13 : Rat))) = N3.frac (-184565397384537516134687374261962142913844585303000265673699552134681502056220805981717230399326978498861774762151369159193338266173571120802532042142361) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-187900207341087841129398284522815802759772266523560273272852725488120403521824431578201699292272941873519014214847232148141898357 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (294326476615469098183608140539950926043624905946825246311099272487543360499486801004934731947057496361004676970816907284104358332401809 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (-184565397384535476452204429061111730509430643443082783353101340635724566138262467306228968955796014301169381653701587396781930505006092277599288497605991 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS003G023082P01AtanDown * q11EdgeS003G023082P01AtanH0) + (((-q11EdgeS003G023082P01AtanDown) * q11EdgeS003G023082P01AtanP6) / (13 : Rat))) = N3.frac (-184565397384535476452204429061111730509430643443082783353101340635724566138262467306228968955796014301169381653701587396781930505006092277599288497605991) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-88270603075 : Int) * 274877906944 - (-22067650769 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge44 : (q11EdgeS003G023082P01AtanUp - q11EdgeS003G023082P01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-184565397384535476452204429061111730509430643443082783353101340635724566138262467306228968955796014301169381653701587396781930505006092277599288497605991 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 494 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (-184565397382440087630707109868484895890146472931085357747203085146100263672848585915312616350597404644887686945817776338493657865965064045256187878116711 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS003G023082P01AtanDown * q11EdgeS003G023082P01AtanH0) + (((-q11EdgeS003G023082P01AtanDown) * q11EdgeS003G023082P01AtanP6) / (13 : Rat))) + (q11EdgeS003G023082P01AtanUp - q11EdgeS003G023082P01AtanDown)) = N3.frac (-184565397382440087630707109868484895890146472931085357747203085146100263672848585915312616350597404644887686945817776338493657865965064045256187878116711) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS003G023082P01AtanSeries.lo = N3.frac (-184565397384537516134687374261962142913844585303000265673699552134681502056220805981717230399326978498861774762151369159193338266173571120802532042142361) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_a029b9e13ecf6490
  have hBridge53 : q11EdgeS003G023082P01AtanSeries.hi = N3.frac (-184565397382440087630707109868484895890146472931085357747203085146100263672848585915312616350597404644887686945817776338493657865965064045256187878116711) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_b8097ab1646dbe1a
  have hInt54 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-184565397384537516134687374261962142913844585303000265673699552134681502056220805981717230399326978498861774762151369159193338266173571120802532042142361 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (-184565397384537516134687374261962142913844585303000265673699552134681502056220805981717230399326978498861774762151369159193338266173571120802532042142361 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS003G023082P01AtanDown * q11EdgeS003G023082P01AtanH0) - (((-q11EdgeS003G023082P01AtanDown) * q11EdgeS003G023082P01AtanP6) / (13 : Rat))) = q11EdgeS003G023082P01AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-184565397382440087630707109868484895890146472931085357747203085146100263672848585915312616350597404644887686945817776338493657865965064045256187878116711 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (-184565397382440087630707109868484895890146472931085357747203085146100263672848585915312616350597404644887686945817776338493657865965064045256187878116711 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS003G023082P01AtanDown * q11EdgeS003G023082P01AtanH0) + (((-q11EdgeS003G023082P01AtanDown) * q11EdgeS003G023082P01AtanP6) / (13 : Rat))) + (q11EdgeS003G023082P01AtanUp - q11EdgeS003G023082P01AtanDown)) = q11EdgeS003G023082P01AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_f4cd500a40108c91 : q11EdgeS003G023082P01AtanShifted.lo = N3.frac (36224557506314812182124348792956983921732677288233113350035983645499493296235284682780947886662381458317396964697011066819475420390824592118216570815610587135006059191) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G023082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_2491314f0792a22d : q11EdgeS003G023082P01AtanShifted.hi = N3.frac (36224557506514838552038219904004113598352098906798661583603118933614665329873600783023199033748986675332805574300342522471150476291631286792986224403935990855406343497) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G023082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G023082P01AtanShifted_exact : atanS q11EdgeS003G023082P01AtanReduced = q11EdgeS003G023082P01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G023082P01AtanReduced q11EdgeS003G023082P01AtanRatio q11EdgeS003G023082P01AtanIndex q11EdgeS003G023082P01AtanSeries q11EdgeS003G023082P01AtanShifted
    q11EdgeS003G023082P01AtanIndex_exact q11EdgeS003G023082P01AtanRatio_exact q11EdgeS003G023082P01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G023082P01AtanSeries.lo = N3.frac (-184565397384537516134687374261962142913844585303000265673699552134681502056220805981717230399326978498861774762151369159193338266173571120802532042142361) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_a029b9e13ecf6490
  have hBridge9 : q11EdgeS003G023082P01AtanSeries.hi = N3.frac (-184565397382440087630707109868484895890146472931085357747203085146100263672848585915312616350597404644887686945817776338493657865965064045256187878116711) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_b8097ab1646dbe1a
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (-184565397384537516134687374261962142913844585303000265673699552134681502056220805981717230399326978498861774762151369159193338266173571120802532042142361 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (36224557506314812182124348792956983921732677288233113350035983645499493296235284682780947886662381458317396964697011066819475420390824592118216570815610587135006059191 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS003G023082P01AtanSeries.lo) = N3.frac (36224557506314812182124348792956983921732677288233113350035983645499493296235284682780947886662381458317396964697011066819475420390824592118216570815610587135006059191) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (-184565397382440087630707109868484895890146472931085357747203085146100263672848585915312616350597404644887686945817776338493657865965064045256187878116711 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (36224557506514838552038219904004113598352098906798661583603118933614665329873600783023199033748986675332805574300342522471150476291631286792986224403935990855406343497 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS003G023082P01AtanSeries.hi) = N3.frac (36224557506514838552038219904004113598352098906798661583603118933614665329873600783023199033748986675332805574300342522471150476291631286792986224403935990855406343497) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G023082P01AtanShifted.lo = N3.frac (36224557506314812182124348792956983921732677288233113350035983645499493296235284682780947886662381458317396964697011066819475420390824592118216570815610587135006059191) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_f4cd500a40108c91
  have hBridge21 : q11EdgeS003G023082P01AtanShifted.hi = N3.frac (36224557506514838552038219904004113598352098906798661583603118933614665329873600783023199033748986675332805574300342522471150476291631286792986224403935990855406343497) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_2491314f0792a22d
  have hInt22 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (36224557506314812182124348792956983921732677288233113350035983645499493296235284682780947886662381458317396964697011066819475420390824592118216570815610587135006059191 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (36224557506314812182124348792956983921732677288233113350035983645499493296235284682780947886662381458317396964697011066819475420390824592118216570815610587135006059191 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS003G023082P01AtanSeries.lo) = q11EdgeS003G023082P01AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (36224557506514838552038219904004113598352098906798661583603118933614665329873600783023199033748986675332805574300342522471150476291631286792986224403935990855406343497 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (36224557506514838552038219904004113598352098906798661583603118933614665329873600783023199033748986675332805574300342522471150476291631286792986224403935990855406343497 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS003G023082P01AtanSeries.hi) = q11EdgeS003G023082P01AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G023082P01AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_63c91e9d1e8c082c : q11EdgeS003G023082P01AtanPositive.lo = N3.frac (308906794716352425748143774353347619503990876440421141718204855742765151711653158671713003142164575972466996639574907912556764993410435125880960573125149647421601589943) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G023082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e4e8c99181e5f602 : q11EdgeS003G023082P01AtanPositive.hi = N3.frac (308906794716552452119156232678839935665474235927861949141166097306945508319435621062942167335931933864156773908650856523215427581439083705933272836592174588732797506889) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G023082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G023082P01AtanPositive_exact : atanP q11EdgeS003G023082P01AtanMagnitude = q11EdgeS003G023082P01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G023082P01AtanMagnitude q11EdgeS003G023082P01AtanReduced q11EdgeS003G023082P01AtanShifted q11EdgeS003G023082P01AtanPositive
    q11EdgeS003G023082P01AtanReduced_exact q11EdgeS003G023082P01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G023082P01AtanMagnitude = N3.frac (5050216634716225321247) (840250286525000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (840250286525000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 840250286524999999999 rfl
  have hInt7 : (1 : Int) * 840250286525000000000 < (5050216634716225321247 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4209966348191225321246 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G023082P01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G023082P01AtanShifted.lo = N3.frac (36224557506314812182124348792956983921732677288233113350035983645499493296235284682780947886662381458317396964697011066819475420390824592118216570815610587135006059191) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_f4cd500a40108c91
  have hBridge24 : q11EdgeS003G023082P01AtanShifted.hi = N3.frac (36224557506514838552038219904004113598352098906798661583603118933614665329873600783023199033748986675332805574300342522471150476291631286792986224403935990855406343497) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_2491314f0792a22d
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) - (36224557506514838552038219904004113598352098906798661583603118933614665329873600783023199033748986675332805574300342522471150476291631286792986224403935990855406343497 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (308906794716352425748143774353347619503990876440421141718204855742765151711653158671713003142164575972466996639574907912556764993410435125880960573125149647421601589943 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G023082P01AtanShifted.hi) = N3.frac (308906794716352425748143774353347619503990876440421141718204855742765151711653158671713003142164575972466996639574907912556764993410435125880960573125149647421601589943) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) - (36224557506314812182124348792956983921732677288233113350035983645499493296235284682780947886662381458317396964697011066819475420390824592118216570815610587135006059191 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (308906794716552452119156232678839935665474235927861949141166097306945508319435621062942167335931933864156773908650856523215427581439083705933272836592174588732797506889 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G023082P01AtanShifted.lo) = N3.frac (308906794716552452119156232678839935665474235927861949141166097306945508319435621062942167335931933864156773908650856523215427581439083705933272836592174588732797506889) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G023082P01AtanPositive.lo = N3.frac (308906794716352425748143774353347619503990876440421141718204855742765151711653158671713003142164575972466996639574907912556764993410435125880960573125149647421601589943) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_63c91e9d1e8c082c
  have hBridge46 : q11EdgeS003G023082P01AtanPositive.hi = N3.frac (308906794716552452119156232678839935665474235927861949141166097306945508319435621062942167335931933864156773908650856523215427581439083705933272836592174588732797506889) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_e4e8c99181e5f602
  have hInt47 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (308906794716352425748143774353347619503990876440421141718204855742765151711653158671713003142164575972466996639574907912556764993410435125880960573125149647421601589943 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (308906794716352425748143774353347619503990876440421141718204855742765151711653158671713003142164575972466996639574907912556764993410435125880960573125149647421601589943 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G023082P01AtanShifted.hi) = q11EdgeS003G023082P01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (308906794716552452119156232678839935665474235927861949141166097306945508319435621062942167335931933864156773908650856523215427581439083705933272836592174588732797506889 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (308906794716552452119156232678839935665474235927861949141166097306945508319435621062942167335931933864156773908650856523215427581439083705933272836592174588732797506889 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G023082P01AtanShifted.lo) = q11EdgeS003G023082P01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G023082P01AtanValue_exact : atanI q11EdgeS003G023082P01AtanArgument = q11EdgeS003G023082P01AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G023082P01AtanArgument q11EdgeS003G023082P01AtanMagnitude q11EdgeS003G023082P01AtanPositive q11EdgeS003G023082P01AtanValue
    q11EdgeS003G023082P01AtanMagnitude_exact q11EdgeS003G023082P01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G023082P01AtanArgument = N3.frac (5050216634716225321247) (840250286525000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (840250286525000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 840250286524999999999 rfl
  have hInt7 : (0 : Int) * 840250286525000000000 ≤ (5050216634716225321247 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5050216634716225321247 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G023082P01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G023082P01AtanPositive.lo = N3.frac (308906794716352425748143774353347619503990876440421141718204855742765151711653158671713003142164575972466996639574907912556764993410435125880960573125149647421601589943) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_63c91e9d1e8c082c
  have hBridge10 : q11EdgeS003G023082P01AtanPositive.hi = N3.frac (308906794716552452119156232678839935665474235927861949141166097306945508319435621062942167335931933864156773908650856523215427581439083705933272836592174588732797506889) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_e4e8c99181e5f602
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1545833631702 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) ≤ (308906794716352425748143774353347619503990876440421141718204855742765151711653158671713003142164575972466996639574907912556764993410435125880960573125149647421601589943 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 206032057654030114464046364079705146381284467109012542220360552848684344121289065833751518148283638453683895461090543697103861552286351448941177544117645503177601056768 rfl
  have hInt13 : (308906794716352425748143774353347619503990876440421141718204855742765151711653158671713003142164575972466996639574907912556764993410435125880960573125149647421601589943 : Int) * 1099511627776 < ((1545833631702 : Int)+1) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 13685385235007182508741209695346691497536788104024372608468705348698265214861469101122213746239792547713610964477833378404660423453556069217948983882354496822398943231 rfl
  have hBridge14 : (rdn q11EdgeS003G023082P01AtanPositive.lo) = N3.frac (1545833631702) 1099511627776 := root129_rdn_cert (1545833631702 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1545833631704 : Int)-1) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) < (308906794716552452119156232678839935665474235927861949141166097306945508319435621062942167335931933864156773908650856523215427581439083705933272836592174588732797506889 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 206245935555026972128678569597653973275478409963834057781423563718354548271018199032000135600346715792866593312153932300127630751335343968057621537181535917718963748863 rfl
  have hInt17 : (308906794716552452119156232678839935665474235927861949141166097306945508319435621062942167335931933864156773908650856523215427581439083705933272836592174588732797506889 : Int) * 1099511627776 ≤ (1545833631704 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 13471507334010324844109004177397864603342845249202857047405694479028061065132335902873596294176715208530913113414444775380891224404563550101504990818464082281036251136 rfl
  have hBridge18 : (rup q11EdgeS003G023082P01AtanPositive.hi) = N3.frac (1545833631704) 1099511627776 := root129_rup_cert (1545833631704 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G023082P01AtanValue.lo = N3.frac (772916815851) (549755813888) := rfl
  have hBridge20 : q11EdgeS003G023082P01AtanValue.hi = N3.frac (193229203963) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1545833631702 : Int) * 549755813888 = (772916815851 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G023082P01AtanPositive.lo) = q11EdgeS003G023082P01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1545833631704 : Int) * 137438953472 = (193229203963 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G023082P01AtanPositive.hi) = q11EdgeS003G023082P01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G023082P01 : EV := ⟨⟨((-19188529653 : Rat) / 137438953472), ((-38377059305 : Rat) / 274877906944)⟩, ⟨((1529378890131 : Rat) / 2199023255552), ((1529378890133 : Rat) / 2199023255552)⟩, ⟨((772916815851 : Rat) / 549755813888), ((193229203963 : Rat) / 137438953472)⟩⟩
theorem q11EdgeS003G023082P01AtU_exact : edge q11EdgeS003G023082P01U q11EdgeS003G023082Y = q11EdgeS003G023082P01 := by
  refine q11Edge082_exact q11EdgeS003G023082P01U q11EdgeS003G023082Y q11EdgeS003G023082P01LogArgument q11EdgeS003G023082P01AtanArgument q11EdgeS003G023082P01LogValue q11EdgeS003G023082P01AtanValue q11EdgeS003G023082P01
    q11EdgeS003G023082P01LogArgument_exact q11EdgeS003G023082P01AtanArgument_exact q11EdgeS003G023082P01LogValue_exact q11EdgeS003G023082P01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G023082P01U = N3.frac (5050216634716225321247) (2553852561469487202500) := rfl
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
  have hInt17 : 0 < (2553852561469487202500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2553852561469487202499 rfl
  have hInt18 : (0 : Int) * 2553852561469487202500 ≤ (5050216634716225321247 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5050216634716225321247 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G023082P01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1021541024587794881 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1021541024587794880 rfl
  have hInt22 : (0 : Int) * 1021541024587794881 ≤ (336100114610000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 336100114610000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G023082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G023082P01LogValue.lo = N3.frac (1529378890131) (1099511627776) := rfl
  have hBridge25 : q11EdgeS003G023082P01LogValue.hi = N3.frac (1529378890133) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1529378890131 : Int) * (2199023255552 : Int) = (1529378890131 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G023082P01LogValue.lo) = N3.frac (1529378890131) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1529378890133 : Int) * (2199023255552 : Int) = (1529378890133 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G023082P01LogValue.hi) = N3.frac (1529378890133) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G023082P01AtanValue.lo = N3.frac (772916815851) (549755813888) := rfl
  have hBridge37 : q11EdgeS003G023082P01AtanValue.hi = N3.frac (193229203963) (137438953472) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1529378890131 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-669644365421 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G023082P01LogValue.lo) - (1 : Rat)) = N3.frac (-669644365421) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (2553852561469487202500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5615981173922445945153551073280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (5050216634716225321247 : Int) * (-669644365421 : Int) * (5615981173922445945153551073280000 : Int) = (-3381849113593124863658899183399987 : Int) * 2553852561469487202500 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS003G023082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G023082P01LogValue.lo) - (1 : Rat))) = N3.frac (-3381849113593124863658899183399987) (5615981173922445945153551073280000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1021541024587794881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4387485292126910894651211776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (336100114610000000 : Int) * (772916815851 : Int) * (4387485292126910894651211776 : Int) = (2029511174933729411586796875 : Int) * 1021541024587794881 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS003G023082Y * q11EdgeS003G023082P01AtanValue.lo) = N3.frac (2029511174933729411586796875) (4387485292126910894651211776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (5615981173922445945153551073280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4387485292126910894651211776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (5615981173922445945153551073280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-3381849113593124863658899183399987 : Int) * 4387485292126910894651211776 + (2029511174933729411586796875 : Int) * 5615981173922445945153551073280000) * (5615981173922445945153551073280000 : Int) = (-784074809677951216827799183399987 : Int) * 5615981173922445945153551073280000 * 4387485292126910894651211776 := rfl
  have hBridge57 : ((q11EdgeS003G023082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G023082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS003G023082Y * q11EdgeS003G023082P01AtanValue.lo)) = N3.frac (-784074809677951216827799183399987) (5615981173922445945153551073280000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1529378890133 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-669644365419 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G023082P01LogValue.hi) - (1 : Rat)) = N3.frac (-669644365419) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (2553852561469487202500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (5615981173922445945153551073280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (5050216634716225321247 : Int) * (-669644365419 : Int) * (5615981173922445945153551073280000 : Int) = (-3381849113583024430389466732757493 : Int) * 2553852561469487202500 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS003G023082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G023082P01LogValue.hi) - (1 : Rat))) = N3.frac (-3381849113583024430389466732757493) (5615981173922445945153551073280000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1021541024587794881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1096871323031727723662802944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (336100114610000000 : Int) * (193229203963 : Int) * (1096871323031727723662802944 : Int) = (507377793734088798433046875 : Int) * 1021541024587794881 * 137438953472 := rfl
  have hBridge72 : (q11EdgeS003G023082Y * q11EdgeS003G023082P01AtanValue.hi) = N3.frac (507377793734088798433046875) (1096871323031727723662802944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (5615981173922445945153551073280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1096871323031727723662802944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (5615981173922445945153551073280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-3381849113583024430389466732757493 : Int) * 1096871323031727723662802944 + (507377793734088798433046875 : Int) * 5615981173922445945153551073280000) * (5615981173922445945153551073280000 : Int) = (-784074809664489782412266732757493 : Int) * 5615981173922445945153551073280000 * 1096871323031727723662802944 := rfl
  have hBridge77 : ((q11EdgeS003G023082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G023082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS003G023082Y * q11EdgeS003G023082P01AtanValue.hi)) = N3.frac (-784074809664489782412266732757493) (5615981173922445945153551073280000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (5615981173922445945153551073280000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-153508237224 : Int) * 5615981173922445945153551073280000 ≤ (-784074809677951216827799183399987 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4843293975894808035302783307481088 rfl
  have hInt80 : (-784074809677951216827799183399987 : Int) * 1099511627776 < ((-153508237224 : Int)+1) * 5615981173922445945153551073280000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 772687198027637909850767765798911 rfl
  have hBridge81 : (rdn ((q11EdgeS003G023082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G023082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS003G023082Y * q11EdgeS003G023082P01AtanValue.lo))) = N3.frac (-153508237224) 1099511627776 := root129_rdn_cert (-153508237224 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (5615981173922445945153551073280000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-153508237220 : Int)-1) * 5615981173922445945153551073280000 < (-784074809664489782412266732757493 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2796354120549422183521085063954431 rfl
  have hInt84 : (-784074809664489782412266732757493 : Int) * 1099511627776 ≤ (-153508237220 : Int) * 5615981173922445945153551073280000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2819627053373023761632466009325568 rfl
  have hBridge85 : (rup ((q11EdgeS003G023082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G023082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS003G023082Y * q11EdgeS003G023082P01AtanValue.hi))) = N3.frac (-153508237220) 1099511627776 := root129_rup_cert (-153508237220 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G023082P01.g.lo = N3.frac (-19188529653) (137438953472) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-153508237224 : Int) * 137438953472 = (-19188529653 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G023082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G023082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS003G023082Y * q11EdgeS003G023082P01AtanValue.lo))) = q11EdgeS003G023082P01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G023082P01.g.hi = N3.frac (-38377059305) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-153508237220 : Int) * 274877906944 = (-38377059305 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G023082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G023082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS003G023082Y * q11EdgeS003G023082P01AtanValue.hi))) = q11EdgeS003G023082P01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G023082P01.l.lo = N3.frac (1529378890131) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1529378890131 : Int) * 2199023255552 = (1529378890131 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G023082P01LogValue.lo) = q11EdgeS003G023082P01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G023082P01.l.hi = N3.frac (1529378890133) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1529378890133 : Int) * 2199023255552 = (1529378890133 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G023082P01LogValue.hi) = q11EdgeS003G023082P01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G023082P01.a.lo = N3.frac (772916815851) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (772916815851 : Int) * 549755813888 = (772916815851 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS003G023082P01AtanValue.lo = q11EdgeS003G023082P01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G023082P01.a.hi = N3.frac (193229203963) (137438953472) := rfl
  have hInt112 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (193229203963 : Int) * 137438953472 = (193229203963 : Int) * 137438953472 := rfl
  have hBridge115 : q11EdgeS003G023082P01AtanValue.hi = q11EdgeS003G023082P01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G023082P01_exact : edge (q11EdgeS003G023082X - pinnedEdge 1) q11EdgeS003G023082Y = q11EdgeS003G023082P01 := by
  rw [q11EdgeS003G023082P01U_exact]
  exact q11EdgeS003G023082P01AtU_exact

end Li2Lean.P0.Q11Data
end
