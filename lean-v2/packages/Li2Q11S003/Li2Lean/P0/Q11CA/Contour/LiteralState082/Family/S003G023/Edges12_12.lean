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
def q11EdgeS003G023082F03U : Rat := ((29892790620820976461869 : Rat) / 5107705122938974405000)
def q11EdgeS003G023082F03LogArgument : Rat := ((896403013276263917744173364088502941610973161 : Rat) / 26088651622897043640572477753245104025000000)
def q11EdgeS003G023082F03AtanArgument : Rat := ((29892790620820976461869 : Rat) / 1680500573050000000000)
theorem q11EdgeS003G023082F03U_exact : q11EdgeS003G023082X + frequencyEdge 3 = q11EdgeS003G023082F03U := by
  have hBridge1 : q11EdgeS003G023082X = N3.frac (12015822690534566044369) (5107705122938974405000) := rfl
  have hBridge2 : frequencyEdge 3 = N3.frac (7) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5107705122938974405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5107705122938974405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12015822690534566044369 : Int) * 2 + (7 : Int) * 5107705122938974405000) * (5107705122938974405000 : Int) = (29892790620820976461869 : Int) * 5107705122938974405000 * 2 := rfl
  have hBridge7 : (q11EdgeS003G023082X + frequencyEdge 3) = N3.frac (29892790620820976461869) (5107705122938974405000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G023082F03U = N3.frac (29892790620820976461869) (5107705122938974405000) := rfl
  have hInt9 : (5107705122938974405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5107705122938974405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (29892790620820976461869 : Int) * 5107705122938974405000 = (29892790620820976461869 : Int) * 5107705122938974405000 := rfl
  have hBridge12 : (q11EdgeS003G023082X + frequencyEdge 3) = q11EdgeS003G023082F03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G023082F03LogArgument_exact : q11EdgeS003G023082F03U ^ 2 + q11EdgeS003G023082Y ^ 2 = q11EdgeS003G023082F03LogArgument := by
  have hBridge1 : q11EdgeS003G023082F03U = N3.frac (29892790620820976461869) (5107705122938974405000) := rfl
  have hInt2 : (5107705122938974405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5107705122938974405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (26088651622897043640572477753245104025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (29892790620820976461869 : Int) * (29892790620820976461869 : Int) * (26088651622897043640572477753245104025000000 : Int) = (893578931100242539357870864088502941610973161 : Int) * 5107705122938974405000 * 5107705122938974405000 := rfl
  have hBridge6 : (q11EdgeS003G023082F03U * q11EdgeS003G023082F03U) = N3.frac (893578931100242539357870864088502941610973161) (26088651622897043640572477753245104025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G023082F03U ^ 2) = (q11EdgeS003G023082F03U * q11EdgeS003G023082F03U) := pow_two q11EdgeS003G023082F03U
  have hBridge8 : (q11EdgeS003G023082F03U ^ 2) = N3.frac (893578931100242539357870864088502941610973161) (26088651622897043640572477753245104025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((893578931100242539357870864088502941610973161 : Int) * 1043546064915881745622899110129804161 + (112963287040855135452100000000000000 : Int) * 26088651622897043640572477753245104025000000) * (26088651622897043640572477753245104025000000 : Int) = (896403013276263917744173364088502941610973161 : Int) * 26088651622897043640572477753245104025000000 * 1043546064915881745622899110129804161 := rfl
  have hBridge21 : ((q11EdgeS003G023082F03U ^ 2) + (q11EdgeS003G023082Y ^ 2)) = N3.frac (896403013276263917744173364088502941610973161) (26088651622897043640572477753245104025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G023082F03LogArgument = N3.frac (896403013276263917744173364088502941610973161) (26088651622897043640572477753245104025000000) := rfl
  have hInt23 : (26088651622897043640572477753245104025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (26088651622897043640572477753245104025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (896403013276263917744173364088502941610973161 : Int) * 26088651622897043640572477753245104025000000 = (896403013276263917744173364088502941610973161 : Int) * 26088651622897043640572477753245104025000000 := rfl
  have hBridge26 : ((q11EdgeS003G023082F03U ^ 2) + (q11EdgeS003G023082Y ^ 2)) = q11EdgeS003G023082F03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G023082F03AtanArgument_exact : q11EdgeS003G023082F03U / q11EdgeS003G023082Y = q11EdgeS003G023082F03AtanArgument := by
  have hBridge1 : q11EdgeS003G023082F03U = N3.frac (29892790620820976461869) (5107705122938974405000) := rfl
  have hBridge2 : q11EdgeS003G023082Y = N3.frac (336100114610000000) (1021541024587794881) := rfl
  have hInt3 : (5107705122938974405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1021541024587794881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1680500573050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (336100114610000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (29892790620820976461869 : Int) * 1021541024587794881 * (1680500573050000000000 : Int) = (29892790620820976461869 : Int) * 5107705122938974405000 * (336100114610000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G023082F03U / q11EdgeS003G023082Y) = N3.frac (29892790620820976461869) (1680500573050000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G023082F03AtanArgument = N3.frac (29892790620820976461869) (1680500573050000000000) := rfl
  have hInt10 : (1680500573050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1680500573050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (29892790620820976461869 : Int) * 1680500573050000000000 = (29892790620820976461869 : Int) * 1680500573050000000000 := rfl
  have hBridge13 : (q11EdgeS003G023082F03U / q11EdgeS003G023082Y) = q11EdgeS003G023082F03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G023082F03LogK : Int := 5
def q11EdgeS003G023082F03LogDown : Rat := ((73787286551 : Rat) / 68719476736)
def q11EdgeS003G023082F03LogUp : Rat := ((1180596584817 : Rat) / 1099511627776)
def q11EdgeS003G023082F03LogY : Rat := ((5067809815 : Rat) / 142506763287)
theorem q11EdgeS003G023082F03LogK_exact : logRed q11EdgeS003G023082F03LogArgument = q11EdgeS003G023082F03LogK := by
  have hBridge1 : q11EdgeS003G023082F03LogArgument = N3.frac (896403013276263917744173364088502941610973161) (26088651622897043640572477753245104025000000) := rfl
  have hInt2 : (26088651622897043640572477753245104025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (6220099927944351691536153402923807464676441 : Int) * 896403013276263917744173364088502941610973161 + (-213721904791552705104941227605003481958328880 : Int) * 26088651622897043640572477753245104025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G023082F03LogArgument.num = (896403013276263917744173364088502941610973161 : Int) ∧ q11EdgeS003G023082F03LogArgument.den = (26088651622897043640572477753245104025000000 : Nat) := N3.canonical hInt2 (6220099927944351691536153402923807464676441) (-213721904791552705104941227605003481958328880) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 149 ≤ 896403013276263917744173364088502941610973161 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (896403013276263917744173364088502941610973161 : Nat) < 2 ^ (149 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 896403013276263917744173364088502941610973161 = 149 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 26088651622897043640572477753245104025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (26088651622897043640572477753245104025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 26088651622897043640572477753245104025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt12 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt13 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge14 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (5 : Int) = (32 : Rat) := hBridge14
  have hBridge16 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge15.trans hBridge11
  have hInt17 : (26088651622897043640572477753245104025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (834836851932705396498319288103843328800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (896403013276263917744173364088502941610973161 : Int) * 1 * (834836851932705396498319288103843328800000000 : Int) = (896403013276263917744173364088502941610973161 : Int) * 26088651622897043640572477753245104025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS003G023082F03LogArgument / pow2z (5 : Int)) = N3.frac (896403013276263917744173364088502941610973161) (834836851932705396498319288103843328800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (834836851932705396498319288103843328800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 834836851932705396498319288103843328799999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (896403013276263917744173364088502941610973161 : Int) * 3 ≤ (4 : Int) * 834836851932705396498319288103843328800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 650138367902029832760757060149864490367080517 rfl
  have hBridge42 : (q11EdgeS003G023082F03LogArgument / pow2z (5 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (834836851932705396498319288103843328800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 834836851932705396498319288103843328799999999 rfl
  have hInt45 : (2 : Int) * 834836851932705396498319288103843328800000000 ≤ (896403013276263917744173364088502941610973161 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1019535335963380960235881516057822167232919483 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G023082F03LogArgument / pow2z (5 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (149 : Int) - 144 = 5 := rfl
  have he : (Nat.log2 q11EdgeS003G023082F03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G023082F03LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 896403013276263917744173364088502941610973161 : Int) - (Nat.log2 26088651622897043640572477753245104025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G023082F03LogArgument (5) he hBridge42 hBridge46
theorem q11EdgeS003G023082F03LogDown_exact : rdn (q11EdgeS003G023082F03LogArgument / pow2z q11EdgeS003G023082F03LogK) = q11EdgeS003G023082F03LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G023082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS003G023082F03LogK]
  have hBridge8 : pow2z q11EdgeS003G023082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G023082F03LogArgument = N3.frac (896403013276263917744173364088502941610973161) (26088651622897043640572477753245104025000000) := rfl
  have hInt10 : (26088651622897043640572477753245104025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (834836851932705396498319288103843328800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (896403013276263917744173364088502941610973161 : Int) * 1 * (834836851932705396498319288103843328800000000 : Int) = (896403013276263917744173364088502941610973161 : Int) * 26088651622897043640572477753245104025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS003G023082F03LogArgument / pow2z q11EdgeS003G023082F03LogK) = N3.frac (896403013276263917744173364088502941610973161) (834836851932705396498319288103843328800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (834836851932705396498319288103843328800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1180596584816 : Int) * 834836851932705396498319288103843328800000000 ≤ (896403013276263917744173364088502941610973161 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 403618821302108669153961512440408493758119936 rfl
  have hInt18 : (896403013276263917744173364088502941610973161 : Int) * 1099511627776 < ((1180596584816 : Int)+1) * 834836851932705396498319288103843328800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 431218030630596727344357775663434835041880063 rfl
  have hBridge19 : (rdn (q11EdgeS003G023082F03LogArgument / pow2z q11EdgeS003G023082F03LogK)) = N3.frac (1180596584816) 1099511627776 := root129_rdn_cert (1180596584816 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G023082F03LogDown = N3.frac (73787286551) (68719476736) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1180596584816 : Int) * 68719476736 = (73787286551 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G023082F03LogArgument / pow2z q11EdgeS003G023082F03LogK)) = q11EdgeS003G023082F03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G023082F03LogUp_exact : rup (q11EdgeS003G023082F03LogArgument / pow2z q11EdgeS003G023082F03LogK) = q11EdgeS003G023082F03LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G023082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS003G023082F03LogK]
  have hBridge8 : pow2z q11EdgeS003G023082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G023082F03LogArgument = N3.frac (896403013276263917744173364088502941610973161) (26088651622897043640572477753245104025000000) := rfl
  have hInt10 : (26088651622897043640572477753245104025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (834836851932705396498319288103843328800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (896403013276263917744173364088502941610973161 : Int) * 1 * (834836851932705396498319288103843328800000000 : Int) = (896403013276263917744173364088502941610973161 : Int) * 26088651622897043640572477753245104025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS003G023082F03LogArgument / pow2z q11EdgeS003G023082F03LogK) = N3.frac (896403013276263917744173364088502941610973161) (834836851932705396498319288103843328800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (834836851932705396498319288103843328800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1180596584817 : Int)-1) * 834836851932705396498319288103843328800000000 < (896403013276263917744173364088502941610973161 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 403618821302108669153961512440408493758119935 rfl
  have hInt18 : (896403013276263917744173364088502941610973161 : Int) * 1099511627776 ≤ (1180596584817 : Int) * 834836851932705396498319288103843328800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 431218030630596727344357775663434835041880064 rfl
  have hBridge19 : (rup (q11EdgeS003G023082F03LogArgument / pow2z q11EdgeS003G023082F03LogK)) = N3.frac (1180596584817) 1099511627776 := root129_rup_cert (1180596584817 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G023082F03LogUp = N3.frac (1180596584817) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1180596584817 : Int) * 1099511627776 = (1180596584817 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G023082F03LogArgument / pow2z q11EdgeS003G023082F03LogK)) = q11EdgeS003G023082F03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G023082F03LogY_exact : logCoordinate q11EdgeS003G023082F03LogDown = q11EdgeS003G023082F03LogY := by
  have hBridge1 : q11EdgeS003G023082F03LogDown = N3.frac (73787286551) (68719476736) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((73787286551 : Int) * 1 - (1 : Int) * 68719476736) * (68719476736 : Int) = (5067809815 : Int) * 68719476736 * 1 := rfl
  have hBridge7 : (q11EdgeS003G023082F03LogDown - (1 : Rat)) = N3.frac (5067809815) (68719476736) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((73787286551 : Int) * 1 + (1 : Int) * 68719476736) * (68719476736 : Int) = (142506763287 : Int) * 68719476736 * 1 := rfl
  have hBridge13 : (q11EdgeS003G023082F03LogDown + (1 : Rat)) = N3.frac (142506763287) (68719476736) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (142506763287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (142506763287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5067809815 : Int) * 68719476736 * (142506763287 : Int) = (5067809815 : Int) * 68719476736 * (142506763287 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G023082F03LogDown - (1 : Rat)) / (q11EdgeS003G023082F03LogDown + (1 : Rat))) = N3.frac (5067809815) (142506763287) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G023082F03LogDown = ((q11EdgeS003G023082F03LogDown - (1 : Rat)) / (q11EdgeS003G023082F03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G023082F03LogDown = N3.frac (5067809815) (142506763287) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G023082F03LogY = N3.frac (5067809815) (142506763287) := rfl
  have hInt23 : (142506763287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (142506763287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5067809815 : Int) * 142506763287 = (5067809815 : Int) * 142506763287 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G023082F03LogDown = q11EdgeS003G023082F03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G023082F03LogH0 : Rat := ((4223651868758039683547968593074208569141514171385896927939826387645332667057667976452347038147501720223597285796 : Rat) / 4221870790272188990600734069309102406754443783640504520717976393778282488301193159400774166043806367528503862371)
def q11EdgeS003G023082F03LogH1 : Rat := ((69349357387901665536018381401809918924861379482999103062151033041618944224379770371969073 : Rat) / 207890184784604438158497183387665386590007472113094154654025692512841292736092506323313459)
def q11EdgeS003G023082F03LogH2 : Rat := ((10246028241940921318087363099145238026759309941010034262693769400736 : Rat) / 51183860279853143012286360155466924389535317961217268273562718583055)
def q11EdgeS003G023082F03LogH3 : Rat := ((72081107486525663834531257108200627766507817 : Rat) / 504071427106940516613260594561501352185854419)
def q11EdgeS003G023082F03LogH4 : Rat := ((2760754292281440178964 : Rat) / 24821105934211951276451)
def q11EdgeS003G023082F03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G023082F03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G023082F03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G023082F03LogP1 : Rat := ((25682696321010334225 : Rat) / 20308177582537051044369)
def q11EdgeS003G023082F03LogP2 : Rat := ((659600890317237756565775879246206350625 : Rat) / 412422076723860422683576850095773833606608161)
def q11EdgeS003G023082F03LogP3 : Rat := ((16940329359085663117444884424781930049639226677448787640625 : Rat) / 8375540773066877947465040752712769445560324757290098444764808495409)
def q11EdgeS003G023082F03LogP4 : Rat := ((435073334507292713245418021173546952973893406407266264941100715838080437890625 : Rat) / 170091969369221813038770422771726225391824295365258853807839202965051966784075686991801921)
def q11EdgeS003G023082F03LogP5 : Rat := ((11173856327520145059868504009540493061713234396042151763858047767561945840460755474703885244140625 : Rat) / 3454257919313609174127873329434720150980908550251321880587435231273140217700976221327906135854023391614230432849)
def q11EdgeS003G023082F03LogP6 : Rat := ((286974758794299673727877419540680689647436504582153111516287182872017305510093430424811217674842188252627754150390625 : Rat) / 70149683241305715480620474292761958448919999975699561777904787288010434686031949880900938958965911548348127726763196121841778374077281)
theorem q11EdgeS003G023082F03LogH6_exact : hsum (q11EdgeS003G023082F03LogY ^ 2) 6 0 = q11EdgeS003G023082F03LogH6 := by
  have hBridge1 : q11EdgeS003G023082F03LogY = N3.frac (5067809815) (142506763287) := rfl
  have hInt2 : (142506763287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (142506763287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (20308177582537051044369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5067809815 : Int) * (5067809815 : Int) * (20308177582537051044369 : Int) = (25682696321010334225 : Int) * 142506763287 * 142506763287 := rfl
  have hBridge6 : (q11EdgeS003G023082F03LogY * q11EdgeS003G023082F03LogY) = N3.frac (25682696321010334225) (20308177582537051044369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G023082F03LogY ^ 2) = (q11EdgeS003G023082F03LogY * q11EdgeS003G023082F03LogY) := pow_two q11EdgeS003G023082F03LogY
  have hBridge8 : (q11EdgeS003G023082F03LogY ^ 2) = N3.frac (25682696321010334225) (20308177582537051044369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G023082F03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G023082F03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G023082F03LogH5_exact : hsum (q11EdgeS003G023082F03LogY ^ 2) 5 1 = q11EdgeS003G023082F03LogH5 := by
  have hBridge1 : q11EdgeS003G023082F03LogY = N3.frac (5067809815) (142506763287) := rfl
  have hInt2 : (142506763287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (142506763287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (20308177582537051044369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5067809815 : Int) * (5067809815 : Int) * (20308177582537051044369 : Int) = (25682696321010334225 : Int) * 142506763287 * 142506763287 := rfl
  have hBridge6 : (q11EdgeS003G023082F03LogY * q11EdgeS003G023082F03LogY) = N3.frac (25682696321010334225) (20308177582537051044369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G023082F03LogY ^ 2) = (q11EdgeS003G023082F03LogY * q11EdgeS003G023082F03LogY) := pow_two q11EdgeS003G023082F03LogY
  have hBridge8 : (q11EdgeS003G023082F03LogY ^ 2) = N3.frac (25682696321010334225) (20308177582537051044369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G023082F03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G023082F03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (20308177582537051044369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (25682696321010334225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 20308177582537051044369 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G023082F03LogY ^ 2) * q11EdgeS003G023082F03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G023082F03LogY ^ 2) * q11EdgeS003G023082F03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G023082F03LogY ^ 2) * q11EdgeS003G023082F03LogH6)) = q11EdgeS003G023082F03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G023082F03LogY ^ 2) 5 0 q11EdgeS003G023082F03LogH6 q11EdgeS003G023082F03LogH5 q11EdgeS003G023082F03LogH6_exact hBridge32
theorem q11EdgeS003G023082F03LogH4_exact : hsum (q11EdgeS003G023082F03LogY ^ 2) 4 2 = q11EdgeS003G023082F03LogH4 := by
  have hBridge1 : q11EdgeS003G023082F03LogY = N3.frac (5067809815) (142506763287) := rfl
  have hInt2 : (142506763287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (142506763287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (20308177582537051044369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5067809815 : Int) * (5067809815 : Int) * (20308177582537051044369 : Int) = (25682696321010334225 : Int) * 142506763287 * 142506763287 := rfl
  have hBridge6 : (q11EdgeS003G023082F03LogY * q11EdgeS003G023082F03LogY) = N3.frac (25682696321010334225) (20308177582537051044369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G023082F03LogY ^ 2) = (q11EdgeS003G023082F03LogY * q11EdgeS003G023082F03LogY) := pow_two q11EdgeS003G023082F03LogY
  have hBridge8 : (q11EdgeS003G023082F03LogY ^ 2) = N3.frac (25682696321010334225) (20308177582537051044369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G023082F03LogH4 = N3.frac (2760754292281440178964) (24821105934211951276451) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G023082F03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (20308177582537051044369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (223389953407907561488059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (25682696321010334225 : Int) * (1 : Int) * (223389953407907561488059 : Int) = (25682696321010334225 : Int) * 20308177582537051044369 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G023082F03LogY ^ 2) * q11EdgeS003G023082F03LogH5) = N3.frac (25682696321010334225) (223389953407907561488059) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (223389953407907561488059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (24821105934211951276451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 223389953407907561488059 + (25682696321010334225 : Int) * 9) * (24821105934211951276451 : Int) = (2760754292281440178964 : Int) * 9 * 223389953407907561488059 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G023082F03LogY ^ 2) * q11EdgeS003G023082F03LogH5)) = N3.frac (2760754292281440178964) (24821105934211951276451) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (24821105934211951276451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (24821105934211951276451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2760754292281440178964 : Int) * 24821105934211951276451 = (2760754292281440178964 : Int) * 24821105934211951276451 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G023082F03LogY ^ 2) * q11EdgeS003G023082F03LogH5)) = q11EdgeS003G023082F03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G023082F03LogY ^ 2) 4 1 q11EdgeS003G023082F03LogH5 q11EdgeS003G023082F03LogH4 q11EdgeS003G023082F03LogH5_exact hBridge32
theorem q11EdgeS003G023082F03LogH3_exact : hsum (q11EdgeS003G023082F03LogY ^ 2) 3 3 = q11EdgeS003G023082F03LogH3 := by
  have hBridge1 : q11EdgeS003G023082F03LogY = N3.frac (5067809815) (142506763287) := rfl
  have hInt2 : (142506763287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (142506763287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (20308177582537051044369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5067809815 : Int) * (5067809815 : Int) * (20308177582537051044369 : Int) = (25682696321010334225 : Int) * 142506763287 * 142506763287 := rfl
  have hBridge6 : (q11EdgeS003G023082F03LogY * q11EdgeS003G023082F03LogY) = N3.frac (25682696321010334225) (20308177582537051044369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G023082F03LogY ^ 2) = (q11EdgeS003G023082F03LogY * q11EdgeS003G023082F03LogY) := pow_two q11EdgeS003G023082F03LogY
  have hBridge8 : (q11EdgeS003G023082F03LogY ^ 2) = N3.frac (25682696321010334225) (20308177582537051044369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G023082F03LogH3 = N3.frac (72081107486525663834531257108200627766507817) (504071427106940516613260594561501352185854419) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G023082F03LogH4 = N3.frac (2760754292281440178964) (24821105934211951276451) := rfl
  have hInt19 : (20308177582537051044369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (24821105934211951276451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (504071427106940516613260594561501352185854419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (25682696321010334225 : Int) * (2760754292281440178964 : Int) * (504071427106940516613260594561501352185854419 : Int) = (70903614105590032636886456557577454242900 : Int) * 20308177582537051044369 * 24821105934211951276451 := rfl
  have hBridge23 : ((q11EdgeS003G023082F03LogY ^ 2) * q11EdgeS003G023082F03LogH4) = N3.frac (70903614105590032636886456557577454242900) (504071427106940516613260594561501352185854419) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (504071427106940516613260594561501352185854419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (504071427106940516613260594561501352185854419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 504071427106940516613260594561501352185854419 + (70903614105590032636886456557577454242900 : Int) * 7) * (504071427106940516613260594561501352185854419 : Int) = (72081107486525663834531257108200627766507817 : Int) * 7 * 504071427106940516613260594561501352185854419 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G023082F03LogY ^ 2) * q11EdgeS003G023082F03LogH4)) = N3.frac (72081107486525663834531257108200627766507817) (504071427106940516613260594561501352185854419) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (504071427106940516613260594561501352185854419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (504071427106940516613260594561501352185854419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (72081107486525663834531257108200627766507817 : Int) * 504071427106940516613260594561501352185854419 = (72081107486525663834531257108200627766507817 : Int) * 504071427106940516613260594561501352185854419 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G023082F03LogY ^ 2) * q11EdgeS003G023082F03LogH4)) = q11EdgeS003G023082F03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G023082F03LogY ^ 2) 3 2 q11EdgeS003G023082F03LogH4 q11EdgeS003G023082F03LogH3 q11EdgeS003G023082F03LogH4_exact hBridge32
theorem q11EdgeS003G023082F03LogH2_exact : hsum (q11EdgeS003G023082F03LogY ^ 2) 2 4 = q11EdgeS003G023082F03LogH2 := by
  have hBridge1 : q11EdgeS003G023082F03LogY = N3.frac (5067809815) (142506763287) := rfl
  have hInt2 : (142506763287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (142506763287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (20308177582537051044369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5067809815 : Int) * (5067809815 : Int) * (20308177582537051044369 : Int) = (25682696321010334225 : Int) * 142506763287 * 142506763287 := rfl
  have hBridge6 : (q11EdgeS003G023082F03LogY * q11EdgeS003G023082F03LogY) = N3.frac (25682696321010334225) (20308177582537051044369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G023082F03LogY ^ 2) = (q11EdgeS003G023082F03LogY * q11EdgeS003G023082F03LogY) := pow_two q11EdgeS003G023082F03LogY
  have hBridge8 : (q11EdgeS003G023082F03LogY ^ 2) = N3.frac (25682696321010334225) (20308177582537051044369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G023082F03LogH2 = N3.frac (10246028241940921318087363099145238026759309941010034262693769400736) (51183860279853143012286360155466924389535317961217268273562718583055) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G023082F03LogH3 = N3.frac (72081107486525663834531257108200627766507817) (504071427106940516613260594561501352185854419) := rfl
  have hInt19 : (20308177582537051044369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (504071427106940516613260594561501352185854419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10236772055970628602457272031093384877907063592243453654712543716611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (25682696321010334225 : Int) * (72081107486525663834531257108200627766507817 : Int) * (10236772055970628602457272031093384877907063592243453654712543716611 : Int) = (1851237194058543126018213610370629770449269753316121596245136825 : Int) * 20308177582537051044369 * 504071427106940516613260594561501352185854419 := rfl
  have hBridge23 : ((q11EdgeS003G023082F03LogY ^ 2) * q11EdgeS003G023082F03LogH3) = N3.frac (1851237194058543126018213610370629770449269753316121596245136825) (10236772055970628602457272031093384877907063592243453654712543716611) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10236772055970628602457272031093384877907063592243453654712543716611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (51183860279853143012286360155466924389535317961217268273562718583055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10236772055970628602457272031093384877907063592243453654712543716611 + (1851237194058543126018213610370629770449269753316121596245136825 : Int) * 5) * (51183860279853143012286360155466924389535317961217268273562718583055 : Int) = (10246028241940921318087363099145238026759309941010034262693769400736 : Int) * 5 * 10236772055970628602457272031093384877907063592243453654712543716611 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G023082F03LogY ^ 2) * q11EdgeS003G023082F03LogH3)) = N3.frac (10246028241940921318087363099145238026759309941010034262693769400736) (51183860279853143012286360155466924389535317961217268273562718583055) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (51183860279853143012286360155466924389535317961217268273562718583055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (51183860279853143012286360155466924389535317961217268273562718583055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (10246028241940921318087363099145238026759309941010034262693769400736 : Int) * 51183860279853143012286360155466924389535317961217268273562718583055 = (10246028241940921318087363099145238026759309941010034262693769400736 : Int) * 51183860279853143012286360155466924389535317961217268273562718583055 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G023082F03LogY ^ 2) * q11EdgeS003G023082F03LogH3)) = q11EdgeS003G023082F03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G023082F03LogY ^ 2) 2 3 q11EdgeS003G023082F03LogH3 q11EdgeS003G023082F03LogH2 q11EdgeS003G023082F03LogH3_exact hBridge32
theorem q11EdgeS003G023082F03LogH1_exact : hsum (q11EdgeS003G023082F03LogY ^ 2) 1 5 = q11EdgeS003G023082F03LogH1 := by
  have hBridge1 : q11EdgeS003G023082F03LogY = N3.frac (5067809815) (142506763287) := rfl
  have hInt2 : (142506763287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (142506763287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (20308177582537051044369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5067809815 : Int) * (5067809815 : Int) * (20308177582537051044369 : Int) = (25682696321010334225 : Int) * 142506763287 * 142506763287 := rfl
  have hBridge6 : (q11EdgeS003G023082F03LogY * q11EdgeS003G023082F03LogY) = N3.frac (25682696321010334225) (20308177582537051044369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G023082F03LogY ^ 2) = (q11EdgeS003G023082F03LogY * q11EdgeS003G023082F03LogY) := pow_two q11EdgeS003G023082F03LogY
  have hBridge8 : (q11EdgeS003G023082F03LogY ^ 2) = N3.frac (25682696321010334225) (20308177582537051044369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G023082F03LogH1 = N3.frac (69349357387901665536018381401809918924861379482999103062151033041618944224379770371969073) (207890184784604438158497183387665386590007472113094154654025692512841292736092506323313459) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G023082F03LogH2 = N3.frac (10246028241940921318087363099145238026759309941010034262693769400736) (51183860279853143012286360155466924389535317961217268273562718583055) := rfl
  have hInt19 : (20308177582537051044369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (51183860279853143012286360155466924389535317961217268273562718583055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (207890184784604438158497183387665386590007472113094154654025692512841292736092506323313459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (25682696321010334225 : Int) * (10246028241940921318087363099145238026759309941010034262693769400736 : Int) * (207890184784604438158497183387665386590007472113094154654025692512841292736092506323313459 : Int) = (52629126366852816519320272588123394858888778634384844142468870671846645682268264197920 : Int) * 20308177582537051044369 * 51183860279853143012286360155466924389535317961217268273562718583055 := rfl
  have hBridge23 : ((q11EdgeS003G023082F03LogY ^ 2) * q11EdgeS003G023082F03LogH2) = N3.frac (52629126366852816519320272588123394858888778634384844142468870671846645682268264197920) (207890184784604438158497183387665386590007472113094154654025692512841292736092506323313459) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (207890184784604438158497183387665386590007472113094154654025692512841292736092506323313459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (207890184784604438158497183387665386590007472113094154654025692512841292736092506323313459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 207890184784604438158497183387665386590007472113094154654025692512841292736092506323313459 + (52629126366852816519320272588123394858888778634384844142468870671846645682268264197920 : Int) * 3) * (207890184784604438158497183387665386590007472113094154654025692512841292736092506323313459 : Int) = (69349357387901665536018381401809918924861379482999103062151033041618944224379770371969073 : Int) * 3 * 207890184784604438158497183387665386590007472113094154654025692512841292736092506323313459 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G023082F03LogY ^ 2) * q11EdgeS003G023082F03LogH2)) = N3.frac (69349357387901665536018381401809918924861379482999103062151033041618944224379770371969073) (207890184784604438158497183387665386590007472113094154654025692512841292736092506323313459) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (207890184784604438158497183387665386590007472113094154654025692512841292736092506323313459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (207890184784604438158497183387665386590007472113094154654025692512841292736092506323313459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (69349357387901665536018381401809918924861379482999103062151033041618944224379770371969073 : Int) * 207890184784604438158497183387665386590007472113094154654025692512841292736092506323313459 = (69349357387901665536018381401809918924861379482999103062151033041618944224379770371969073 : Int) * 207890184784604438158497183387665386590007472113094154654025692512841292736092506323313459 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G023082F03LogY ^ 2) * q11EdgeS003G023082F03LogH2)) = q11EdgeS003G023082F03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G023082F03LogY ^ 2) 1 4 q11EdgeS003G023082F03LogH2 q11EdgeS003G023082F03LogH1 q11EdgeS003G023082F03LogH2_exact hBridge32
theorem q11EdgeS003G023082F03LogH0_exact : hsum (q11EdgeS003G023082F03LogY ^ 2) 0 6 = q11EdgeS003G023082F03LogH0 := by
  have hBridge1 : q11EdgeS003G023082F03LogY = N3.frac (5067809815) (142506763287) := rfl
  have hInt2 : (142506763287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (142506763287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (20308177582537051044369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5067809815 : Int) * (5067809815 : Int) * (20308177582537051044369 : Int) = (25682696321010334225 : Int) * 142506763287 * 142506763287 := rfl
  have hBridge6 : (q11EdgeS003G023082F03LogY * q11EdgeS003G023082F03LogY) = N3.frac (25682696321010334225) (20308177582537051044369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G023082F03LogY ^ 2) = (q11EdgeS003G023082F03LogY * q11EdgeS003G023082F03LogY) := pow_two q11EdgeS003G023082F03LogY
  have hBridge8 : (q11EdgeS003G023082F03LogY ^ 2) = N3.frac (25682696321010334225) (20308177582537051044369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G023082F03LogH0 = N3.frac (4223651868758039683547968593074208569141514171385896927939826387645332667057667976452347038147501720223597285796) (4221870790272188990600734069309102406754443783640504520717976393778282488301193159400774166043806367528503862371) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G023082F03LogH1 = N3.frac (69349357387901665536018381401809918924861379482999103062151033041618944224379770371969073) (207890184784604438158497183387665386590007472113094154654025692512841292736092506323313459) := rfl
  have hInt19 : (20308177582537051044369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (207890184784604438158497183387665386590007472113094154654025692512841292736092506323313459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4221870790272188990600734069309102406754443783640504520717976393778282488301193159400774166043806367528503862371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (25682696321010334225 : Int) * (69349357387901665536018381401809918924861379482999103062151033041618944224379770371969073 : Int) * (4221870790272188990600734069309102406754443783640504520717976393778282488301193159400774166043806367528503862371 : Int) = (1781078485850692947234523765106162387070387745392407221849993867050178756474817051572872103695352695093423425 : Int) * 20308177582537051044369 * 207890184784604438158497183387665386590007472113094154654025692512841292736092506323313459 := rfl
  have hBridge23 : ((q11EdgeS003G023082F03LogY ^ 2) * q11EdgeS003G023082F03LogH1) = N3.frac (1781078485850692947234523765106162387070387745392407221849993867050178756474817051572872103695352695093423425) (4221870790272188990600734069309102406754443783640504520717976393778282488301193159400774166043806367528503862371) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4221870790272188990600734069309102406754443783640504520717976393778282488301193159400774166043806367528503862371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4221870790272188990600734069309102406754443783640504520717976393778282488301193159400774166043806367528503862371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4221870790272188990600734069309102406754443783640504520717976393778282488301193159400774166043806367528503862371 + (1781078485850692947234523765106162387070387745392407221849993867050178756474817051572872103695352695093423425 : Int) * 1) * (4221870790272188990600734069309102406754443783640504520717976393778282488301193159400774166043806367528503862371 : Int) = (4223651868758039683547968593074208569141514171385896927939826387645332667057667976452347038147501720223597285796 : Int) * 1 * 4221870790272188990600734069309102406754443783640504520717976393778282488301193159400774166043806367528503862371 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G023082F03LogY ^ 2) * q11EdgeS003G023082F03LogH1)) = N3.frac (4223651868758039683547968593074208569141514171385896927939826387645332667057667976452347038147501720223597285796) (4221870790272188990600734069309102406754443783640504520717976393778282488301193159400774166043806367528503862371) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4221870790272188990600734069309102406754443783640504520717976393778282488301193159400774166043806367528503862371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4221870790272188990600734069309102406754443783640504520717976393778282488301193159400774166043806367528503862371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4223651868758039683547968593074208569141514171385896927939826387645332667057667976452347038147501720223597285796 : Int) * 4221870790272188990600734069309102406754443783640504520717976393778282488301193159400774166043806367528503862371 = (4223651868758039683547968593074208569141514171385896927939826387645332667057667976452347038147501720223597285796 : Int) * 4221870790272188990600734069309102406754443783640504520717976393778282488301193159400774166043806367528503862371 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G023082F03LogY ^ 2) * q11EdgeS003G023082F03LogH1)) = q11EdgeS003G023082F03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G023082F03LogY ^ 2) 0 5 q11EdgeS003G023082F03LogH1 q11EdgeS003G023082F03LogH0 q11EdgeS003G023082F03LogH1_exact hBridge32
theorem q11EdgeS003G023082F03LogP0_exact : (q11EdgeS003G023082F03LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G023082F03LogP0 := by
  have hBridge1 : q11EdgeS003G023082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G023082F03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G023082F03LogP1_exact : (q11EdgeS003G023082F03LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G023082F03LogP1 := by
  have hBridge1 : q11EdgeS003G023082F03LogP1 = N3.frac (25682696321010334225) (20308177582537051044369) := rfl
  have hBridge2 : q11EdgeS003G023082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G023082F03LogY = N3.frac (5067809815) (142506763287) := rfl
  have hInt4 : (142506763287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (142506763287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (20308177582537051044369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (5067809815 : Int) * (5067809815 : Int) * (20308177582537051044369 : Int) = (25682696321010334225 : Int) * 142506763287 * 142506763287 := rfl
  have hBridge8 : (q11EdgeS003G023082F03LogY * q11EdgeS003G023082F03LogY) = N3.frac (25682696321010334225) (20308177582537051044369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G023082F03LogY ^ 2) = (q11EdgeS003G023082F03LogY * q11EdgeS003G023082F03LogY) := pow_two q11EdgeS003G023082F03LogY
  have hBridge10 : (q11EdgeS003G023082F03LogY ^ 2) = N3.frac (25682696321010334225) (20308177582537051044369) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (20308177582537051044369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (20308177582537051044369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (25682696321010334225 : Int) * (20308177582537051044369 : Int) = (25682696321010334225 : Int) * 1 * 20308177582537051044369 := rfl
  have hBridge15 : (q11EdgeS003G023082F03LogP0 * (q11EdgeS003G023082F03LogY ^ 2)) = N3.frac (25682696321010334225) (20308177582537051044369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (20308177582537051044369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (20308177582537051044369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (25682696321010334225 : Int) * 20308177582537051044369 = (25682696321010334225 : Int) * 20308177582537051044369 := rfl
  have hBridge19 : (q11EdgeS003G023082F03LogP0 * (q11EdgeS003G023082F03LogY ^ 2)) = q11EdgeS003G023082F03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G023082F03LogY ^ 2) 0 q11EdgeS003G023082F03LogP0 q11EdgeS003G023082F03LogP1 q11EdgeS003G023082F03LogP0_exact hBridge19
theorem q11EdgeS003G023082F03LogP2_exact : (q11EdgeS003G023082F03LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G023082F03LogP2 := by
  have hBridge1 : q11EdgeS003G023082F03LogP2 = N3.frac (659600890317237756565775879246206350625) (412422076723860422683576850095773833606608161) := rfl
  have hBridge2 : q11EdgeS003G023082F03LogP1 = N3.frac (25682696321010334225) (20308177582537051044369) := rfl
  have hBridge3 : q11EdgeS003G023082F03LogY = N3.frac (5067809815) (142506763287) := rfl
  have hInt4 : (142506763287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (142506763287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (20308177582537051044369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (5067809815 : Int) * (5067809815 : Int) * (20308177582537051044369 : Int) = (25682696321010334225 : Int) * 142506763287 * 142506763287 := rfl
  have hBridge8 : (q11EdgeS003G023082F03LogY * q11EdgeS003G023082F03LogY) = N3.frac (25682696321010334225) (20308177582537051044369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G023082F03LogY ^ 2) = (q11EdgeS003G023082F03LogY * q11EdgeS003G023082F03LogY) := pow_two q11EdgeS003G023082F03LogY
  have hBridge10 : (q11EdgeS003G023082F03LogY ^ 2) = N3.frac (25682696321010334225) (20308177582537051044369) := hBridge9.trans hBridge8
  have hInt11 : (20308177582537051044369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (20308177582537051044369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (412422076723860422683576850095773833606608161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (25682696321010334225 : Int) * (25682696321010334225 : Int) * (412422076723860422683576850095773833606608161 : Int) = (659600890317237756565775879246206350625 : Int) * 20308177582537051044369 * 20308177582537051044369 := rfl
  have hBridge15 : (q11EdgeS003G023082F03LogP1 * (q11EdgeS003G023082F03LogY ^ 2)) = N3.frac (659600890317237756565775879246206350625) (412422076723860422683576850095773833606608161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (412422076723860422683576850095773833606608161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (412422076723860422683576850095773833606608161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (659600890317237756565775879246206350625 : Int) * 412422076723860422683576850095773833606608161 = (659600890317237756565775879246206350625 : Int) * 412422076723860422683576850095773833606608161 := rfl
  have hBridge19 : (q11EdgeS003G023082F03LogP1 * (q11EdgeS003G023082F03LogY ^ 2)) = q11EdgeS003G023082F03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G023082F03LogY ^ 2) 1 q11EdgeS003G023082F03LogP1 q11EdgeS003G023082F03LogP2 q11EdgeS003G023082F03LogP1_exact hBridge19
theorem q11EdgeS003G023082F03LogP3_exact : (q11EdgeS003G023082F03LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G023082F03LogP3 := by
  have hBridge1 : q11EdgeS003G023082F03LogP3 = N3.frac (16940329359085663117444884424781930049639226677448787640625) (8375540773066877947465040752712769445560324757290098444764808495409) := rfl
  have hBridge2 : q11EdgeS003G023082F03LogP2 = N3.frac (659600890317237756565775879246206350625) (412422076723860422683576850095773833606608161) := rfl
  have hBridge3 : q11EdgeS003G023082F03LogY = N3.frac (5067809815) (142506763287) := rfl
  have hInt4 : (142506763287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (142506763287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (20308177582537051044369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (5067809815 : Int) * (5067809815 : Int) * (20308177582537051044369 : Int) = (25682696321010334225 : Int) * 142506763287 * 142506763287 := rfl
  have hBridge8 : (q11EdgeS003G023082F03LogY * q11EdgeS003G023082F03LogY) = N3.frac (25682696321010334225) (20308177582537051044369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G023082F03LogY ^ 2) = (q11EdgeS003G023082F03LogY * q11EdgeS003G023082F03LogY) := pow_two q11EdgeS003G023082F03LogY
  have hBridge10 : (q11EdgeS003G023082F03LogY ^ 2) = N3.frac (25682696321010334225) (20308177582537051044369) := hBridge9.trans hBridge8
  have hInt11 : (412422076723860422683576850095773833606608161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (20308177582537051044369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8375540773066877947465040752712769445560324757290098444764808495409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (659600890317237756565775879246206350625 : Int) * (25682696321010334225 : Int) * (8375540773066877947465040752712769445560324757290098444764808495409 : Int) = (16940329359085663117444884424781930049639226677448787640625 : Int) * 412422076723860422683576850095773833606608161 * 20308177582537051044369 := rfl
  have hBridge15 : (q11EdgeS003G023082F03LogP2 * (q11EdgeS003G023082F03LogY ^ 2)) = N3.frac (16940329359085663117444884424781930049639226677448787640625) (8375540773066877947465040752712769445560324757290098444764808495409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (8375540773066877947465040752712769445560324757290098444764808495409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (8375540773066877947465040752712769445560324757290098444764808495409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (16940329359085663117444884424781930049639226677448787640625 : Int) * 8375540773066877947465040752712769445560324757290098444764808495409 = (16940329359085663117444884424781930049639226677448787640625 : Int) * 8375540773066877947465040752712769445560324757290098444764808495409 := rfl
  have hBridge19 : (q11EdgeS003G023082F03LogP2 * (q11EdgeS003G023082F03LogY ^ 2)) = q11EdgeS003G023082F03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G023082F03LogY ^ 2) 2 q11EdgeS003G023082F03LogP2 q11EdgeS003G023082F03LogP3 q11EdgeS003G023082F03LogP2_exact hBridge19
theorem q11EdgeS003G023082F03LogP4_exact : (q11EdgeS003G023082F03LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G023082F03LogP4 := by
  have hBridge1 : q11EdgeS003G023082F03LogP4 = N3.frac (435073334507292713245418021173546952973893406407266264941100715838080437890625) (170091969369221813038770422771726225391824295365258853807839202965051966784075686991801921) := rfl
  have hBridge2 : q11EdgeS003G023082F03LogP3 = N3.frac (16940329359085663117444884424781930049639226677448787640625) (8375540773066877947465040752712769445560324757290098444764808495409) := rfl
  have hBridge3 : q11EdgeS003G023082F03LogY = N3.frac (5067809815) (142506763287) := rfl
  have hInt4 : (142506763287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (142506763287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (20308177582537051044369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (5067809815 : Int) * (5067809815 : Int) * (20308177582537051044369 : Int) = (25682696321010334225 : Int) * 142506763287 * 142506763287 := rfl
  have hBridge8 : (q11EdgeS003G023082F03LogY * q11EdgeS003G023082F03LogY) = N3.frac (25682696321010334225) (20308177582537051044369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G023082F03LogY ^ 2) = (q11EdgeS003G023082F03LogY * q11EdgeS003G023082F03LogY) := pow_two q11EdgeS003G023082F03LogY
  have hBridge10 : (q11EdgeS003G023082F03LogY ^ 2) = N3.frac (25682696321010334225) (20308177582537051044369) := hBridge9.trans hBridge8
  have hInt11 : (8375540773066877947465040752712769445560324757290098444764808495409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (20308177582537051044369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (170091969369221813038770422771726225391824295365258853807839202965051966784075686991801921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (16940329359085663117444884424781930049639226677448787640625 : Int) * (25682696321010334225 : Int) * (170091969369221813038770422771726225391824295365258853807839202965051966784075686991801921 : Int) = (435073334507292713245418021173546952973893406407266264941100715838080437890625 : Int) * 8375540773066877947465040752712769445560324757290098444764808495409 * 20308177582537051044369 := rfl
  have hBridge15 : (q11EdgeS003G023082F03LogP3 * (q11EdgeS003G023082F03LogY ^ 2)) = N3.frac (435073334507292713245418021173546952973893406407266264941100715838080437890625) (170091969369221813038770422771726225391824295365258853807839202965051966784075686991801921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (170091969369221813038770422771726225391824295365258853807839202965051966784075686991801921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (170091969369221813038770422771726225391824295365258853807839202965051966784075686991801921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (435073334507292713245418021173546952973893406407266264941100715838080437890625 : Int) * 170091969369221813038770422771726225391824295365258853807839202965051966784075686991801921 = (435073334507292713245418021173546952973893406407266264941100715838080437890625 : Int) * 170091969369221813038770422771726225391824295365258853807839202965051966784075686991801921 := rfl
  have hBridge19 : (q11EdgeS003G023082F03LogP3 * (q11EdgeS003G023082F03LogY ^ 2)) = q11EdgeS003G023082F03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G023082F03LogY ^ 2) 3 q11EdgeS003G023082F03LogP3 q11EdgeS003G023082F03LogP4 q11EdgeS003G023082F03LogP3_exact hBridge19
theorem q11EdgeS003G023082F03LogP5_exact : (q11EdgeS003G023082F03LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G023082F03LogP5 := by
  have hBridge1 : q11EdgeS003G023082F03LogP5 = N3.frac (11173856327520145059868504009540493061713234396042151763858047767561945840460755474703885244140625) (3454257919313609174127873329434720150980908550251321880587435231273140217700976221327906135854023391614230432849) := rfl
  have hBridge2 : q11EdgeS003G023082F03LogP4 = N3.frac (435073334507292713245418021173546952973893406407266264941100715838080437890625) (170091969369221813038770422771726225391824295365258853807839202965051966784075686991801921) := rfl
  have hBridge3 : q11EdgeS003G023082F03LogY = N3.frac (5067809815) (142506763287) := rfl
  have hInt4 : (142506763287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (142506763287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (20308177582537051044369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (5067809815 : Int) * (5067809815 : Int) * (20308177582537051044369 : Int) = (25682696321010334225 : Int) * 142506763287 * 142506763287 := rfl
  have hBridge8 : (q11EdgeS003G023082F03LogY * q11EdgeS003G023082F03LogY) = N3.frac (25682696321010334225) (20308177582537051044369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G023082F03LogY ^ 2) = (q11EdgeS003G023082F03LogY * q11EdgeS003G023082F03LogY) := pow_two q11EdgeS003G023082F03LogY
  have hBridge10 : (q11EdgeS003G023082F03LogY ^ 2) = N3.frac (25682696321010334225) (20308177582537051044369) := hBridge9.trans hBridge8
  have hInt11 : (170091969369221813038770422771726225391824295365258853807839202965051966784075686991801921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (20308177582537051044369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3454257919313609174127873329434720150980908550251321880587435231273140217700976221327906135854023391614230432849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (435073334507292713245418021173546952973893406407266264941100715838080437890625 : Int) * (25682696321010334225 : Int) * (3454257919313609174127873329434720150980908550251321880587435231273140217700976221327906135854023391614230432849 : Int) = (11173856327520145059868504009540493061713234396042151763858047767561945840460755474703885244140625 : Int) * 170091969369221813038770422771726225391824295365258853807839202965051966784075686991801921 * 20308177582537051044369 := rfl
  have hBridge15 : (q11EdgeS003G023082F03LogP4 * (q11EdgeS003G023082F03LogY ^ 2)) = N3.frac (11173856327520145059868504009540493061713234396042151763858047767561945840460755474703885244140625) (3454257919313609174127873329434720150980908550251321880587435231273140217700976221327906135854023391614230432849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3454257919313609174127873329434720150980908550251321880587435231273140217700976221327906135854023391614230432849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3454257919313609174127873329434720150980908550251321880587435231273140217700976221327906135854023391614230432849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (11173856327520145059868504009540493061713234396042151763858047767561945840460755474703885244140625 : Int) * 3454257919313609174127873329434720150980908550251321880587435231273140217700976221327906135854023391614230432849 = (11173856327520145059868504009540493061713234396042151763858047767561945840460755474703885244140625 : Int) * 3454257919313609174127873329434720150980908550251321880587435231273140217700976221327906135854023391614230432849 := rfl
  have hBridge19 : (q11EdgeS003G023082F03LogP4 * (q11EdgeS003G023082F03LogY ^ 2)) = q11EdgeS003G023082F03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G023082F03LogY ^ 2) 4 q11EdgeS003G023082F03LogP4 q11EdgeS003G023082F03LogP5 q11EdgeS003G023082F03LogP4_exact hBridge19
theorem q11EdgeS003G023082F03LogP6_exact : (q11EdgeS003G023082F03LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G023082F03LogP6 := by
  have hBridge1 : q11EdgeS003G023082F03LogP6 = N3.frac (286974758794299673727877419540680689647436504582153111516287182872017305510093430424811217674842188252627754150390625) (70149683241305715480620474292761958448919999975699561777904787288010434686031949880900938958965911548348127726763196121841778374077281) := rfl
  have hBridge2 : q11EdgeS003G023082F03LogP5 = N3.frac (11173856327520145059868504009540493061713234396042151763858047767561945840460755474703885244140625) (3454257919313609174127873329434720150980908550251321880587435231273140217700976221327906135854023391614230432849) := rfl
  have hBridge3 : q11EdgeS003G023082F03LogY = N3.frac (5067809815) (142506763287) := rfl
  have hInt4 : (142506763287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (142506763287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (20308177582537051044369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (5067809815 : Int) * (5067809815 : Int) * (20308177582537051044369 : Int) = (25682696321010334225 : Int) * 142506763287 * 142506763287 := rfl
  have hBridge8 : (q11EdgeS003G023082F03LogY * q11EdgeS003G023082F03LogY) = N3.frac (25682696321010334225) (20308177582537051044369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G023082F03LogY ^ 2) = (q11EdgeS003G023082F03LogY * q11EdgeS003G023082F03LogY) := pow_two q11EdgeS003G023082F03LogY
  have hBridge10 : (q11EdgeS003G023082F03LogY ^ 2) = N3.frac (25682696321010334225) (20308177582537051044369) := hBridge9.trans hBridge8
  have hInt11 : (3454257919313609174127873329434720150980908550251321880587435231273140217700976221327906135854023391614230432849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (20308177582537051044369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (70149683241305715480620474292761958448919999975699561777904787288010434686031949880900938958965911548348127726763196121841778374077281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11173856327520145059868504009540493061713234396042151763858047767561945840460755474703885244140625 : Int) * (25682696321010334225 : Int) * (70149683241305715480620474292761958448919999975699561777904787288010434686031949880900938958965911548348127726763196121841778374077281 : Int) = (286974758794299673727877419540680689647436504582153111516287182872017305510093430424811217674842188252627754150390625 : Int) * 3454257919313609174127873329434720150980908550251321880587435231273140217700976221327906135854023391614230432849 * 20308177582537051044369 := rfl
  have hBridge15 : (q11EdgeS003G023082F03LogP5 * (q11EdgeS003G023082F03LogY ^ 2)) = N3.frac (286974758794299673727877419540680689647436504582153111516287182872017305510093430424811217674842188252627754150390625) (70149683241305715480620474292761958448919999975699561777904787288010434686031949880900938958965911548348127726763196121841778374077281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (70149683241305715480620474292761958448919999975699561777904787288010434686031949880900938958965911548348127726763196121841778374077281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (70149683241305715480620474292761958448919999975699561777904787288010434686031949880900938958965911548348127726763196121841778374077281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (286974758794299673727877419540680689647436504582153111516287182872017305510093430424811217674842188252627754150390625 : Int) * 70149683241305715480620474292761958448919999975699561777904787288010434686031949880900938958965911548348127726763196121841778374077281 = (286974758794299673727877419540680689647436504582153111516287182872017305510093430424811217674842188252627754150390625 : Int) * 70149683241305715480620474292761958448919999975699561777904787288010434686031949880900938958965911548348127726763196121841778374077281 := rfl
  have hBridge19 : (q11EdgeS003G023082F03LogP5 * (q11EdgeS003G023082F03LogY ^ 2)) = q11EdgeS003G023082F03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G023082F03LogY ^ 2) 5 q11EdgeS003G023082F03LogP5 q11EdgeS003G023082F03LogP6 q11EdgeS003G023082F03LogP5_exact hBridge19
def q11EdgeS003G023082F03LogPositive : QI := ⟨((3888851337455 : Rat) / 1099511627776), ((243053208591 : Rat) / 68719476736)⟩
theorem q11EdgeS003G023082F03LogPositive_exact : logPos q11EdgeS003G023082F03LogArgument q11EdgeS003G023082F03LogK = q11EdgeS003G023082F03LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G023082F03LogArgument q11EdgeS003G023082F03LogK q11EdgeS003G023082F03LogDown q11EdgeS003G023082F03LogUp q11EdgeS003G023082F03LogY q11EdgeS003G023082F03LogH0 q11EdgeS003G023082F03LogP6 q11EdgeS003G023082F03LogPositive
    q11EdgeS003G023082F03LogDown_exact q11EdgeS003G023082F03LogUp_exact q11EdgeS003G023082F03LogY_exact q11EdgeS003G023082F03LogH0_exact q11EdgeS003G023082F03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G023082F03LogDown = N3.frac (73787286551) (68719476736) := rfl
  have hBridge5 : q11EdgeS003G023082F03LogUp = N3.frac (1180596584817) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G023082F03LogY = N3.frac (5067809815) (142506763287) := rfl
  have hBridge7 : q11EdgeS003G023082F03LogH0 = N3.frac (4223651868758039683547968593074208569141514171385896927939826387645332667057667976452347038147501720223597285796) (4221870790272188990600734069309102406754443783640504520717976393778282488301193159400774166043806367528503862371) := rfl
  have hBridge8 : q11EdgeS003G023082F03LogP6 = N3.frac (286974758794299673727877419540680689647436504582153111516287182872017305510093430424811217674842188252627754150390625) (70149683241305715480620474292761958448919999975699561777904787288010434686031949880900938958965911548348127726763196121841778374077281) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (68719476736 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 68719476735 rfl
  have hInt11 : (0 : Int) * 68719476736 < (73787286551 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 73787286550 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G023082F03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (142506763287 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 142506763286 rfl
  have hInt15 : (0 : Int) * 142506763287 ≤ (5067809815 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5067809815 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS003G023082F03LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (142506763287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4221870790272188990600734069309102406754443783640504520717976393778282488301193159400774166043806367528503862371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (601645141337618458782866277943468508313797510210606020839210049233815602121755480326389782844949547289847823140169323573477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5067809815 : Int) * (4223651868758039683547968593074208569141514171385896927939826387645332667057667976452347038147501720223597285796 : Int) * (601645141337618458782866277943468508313797510210606020839210049233815602121755480326389782844949547289847823140169323573477 : Int) = (21404664395635085368443889259293215210052471641711040603991799896705011629054976942076393199710088635478530319564328887740 : Int) * 142506763287 * 4221870790272188990600734069309102406754443783640504520717976393778282488301193159400774166043806367528503862371 := rfl
  have hBridge21 : (q11EdgeS003G023082F03LogY * q11EdgeS003G023082F03LogH0) = N3.frac (21404664395635085368443889259293215210052471641711040603991799896705011629054976942076393199710088635478530319564328887740) (601645141337618458782866277943468508313797510210606020839210049233815602121755480326389782844949547289847823140169323573477) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (601645141337618458782866277943468508313797510210606020839210049233815602121755480326389782844949547289847823140169323573477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (601645141337618458782866277943468508313797510210606020839210049233815602121755480326389782844949547289847823140169323573477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (21404664395635085368443889259293215210052471641711040603991799896705011629054976942076393199710088635478530319564328887740 : Int) * (601645141337618458782866277943468508313797510210606020839210049233815602121755480326389782844949547289847823140169323573477 : Int) = (42809328791270170736887778518586430420104943283422081207983599793410023258109953884152786399420177270957060639128657775480 : Int) * 1 * 601645141337618458782866277943468508313797510210606020839210049233815602121755480326389782844949547289847823140169323573477 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS003G023082F03LogY * q11EdgeS003G023082F03LogH0)) = N3.frac (42809328791270170736887778518586430420104943283422081207983599793410023258109953884152786399420177270957060639128657775480) (601645141337618458782866277943468508313797510210606020839210049233815602121755480326389782844949547289847823140169323573477) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (142506763287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (70149683241305715480620474292761958448919999975699561777904787288010434686031949880900938958965911548348127726763196121841778374077281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (9996804304326784496796953365924297150118772117337063202513510388876589708988329246996597950521391363322626293827484204438862721221746820511582647 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5067809815 : Int) * (286974758794299673727877419540680689647436504582153111516287182872017305510093430424811217674842188252627754150390625 : Int) * (9996804304326784496796953365924297150118772117337063202513510388876589708988329246996597950521391363322626293827484204438862721221746820511582647 : Int) = (1454333499275009452569434825865134390776247607510728012375029717717509189713905068273877908454666720202744632024756595458984375 : Int) * 142506763287 * 70149683241305715480620474292761958448919999975699561777904787288010434686031949880900938958965911548348127726763196121841778374077281 := rfl
  have hBridge31 : (q11EdgeS003G023082F03LogY * q11EdgeS003G023082F03LogP6) = N3.frac (1454333499275009452569434825865134390776247607510728012375029717717509189713905068273877908454666720202744632024756595458984375) (9996804304326784496796953365924297150118772117337063202513510388876589708988329246996597950521391363322626293827484204438862721221746820511582647) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (142506763287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (142506763287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (20308177582537051044369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (5067809815 : Int) * (5067809815 : Int) * (20308177582537051044369 : Int) = (25682696321010334225 : Int) * 142506763287 * 142506763287 := rfl
  have hBridge36 : (q11EdgeS003G023082F03LogY * q11EdgeS003G023082F03LogY) = N3.frac (25682696321010334225) (20308177582537051044369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS003G023082F03LogY ^ 2) = (q11EdgeS003G023082F03LogY * q11EdgeS003G023082F03LogY) := pow_two q11EdgeS003G023082F03LogY
  have hBridge38 : (q11EdgeS003G023082F03LogY ^ 2) = N3.frac (25682696321010334225) (20308177582537051044369) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (20308177582537051044369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (20308177582537051044369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 20308177582537051044369 - (25682696321010334225 : Int) * 1) * (20308177582537051044369 : Int) = (20282494886216040710144 : Int) * 1 * 20308177582537051044369 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS003G023082F03LogY ^ 2)) = N3.frac (20282494886216040710144) (20308177582537051044369) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (9996804304326784496796953365924297150118772117337063202513510388876589708988329246996597950521391363322626293827484204438862721221746820511582647 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (20308177582537051044369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (9984161865679341899949780061669713688551826503688987567689331909860582139236521731235677136059344649165027484781054655254017340918414619780841472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (20282494886216040710144 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (1454333499275009452569434825865134390776247607510728012375029717717509189713905068273877908454666720202744632024756595458984375 : Int) * 20308177582537051044369 * (9984161865679341899949780061669713688551826503688987567689331909860582139236521731235677136059344649165027484781054655254017340918414619780841472 : Int) = (1454333499275009452569434825865134390776247607510728012375029717717509189713905068273877908454666720202744632024756595458984375 : Int) * 9996804304326784496796953365924297150118772117337063202513510388876589708988329246996597950521391363322626293827484204438862721221746820511582647 * (20282494886216040710144 : Int) := rfl
  have hBridge49 : ((q11EdgeS003G023082F03LogY * q11EdgeS003G023082F03LogP6) / ((1 : Rat) - (q11EdgeS003G023082F03LogY ^ 2))) = N3.frac (1454333499275009452569434825865134390776247607510728012375029717717509189713905068273877908454666720202744632024756595458984375) (9984161865679341899949780061669713688551826503688987567689331909860582139236521731235677136059344649165027484781054655254017340918414619780841472) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (9984161865679341899949780061669713688551826503688987567689331909860582139236521731235677136059344649165027484781054655254017340918414619780841472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (4992080932839670949974890030834856844275913251844493783844665954930291069618260865617838568029672324582513742390527327627008670459207309890420736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (1454333499275009452569434825865134390776247607510728012375029717717509189713905068273877908454666720202744632024756595458984375 : Int) * (4992080932839670949974890030834856844275913251844493783844665954930291069618260865617838568029672324582513742390527327627008670459207309890420736 : Int) = (1454333499275009452569434825865134390776247607510728012375029717717509189713905068273877908454666720202744632024756595458984375 : Int) * 1 * 9984161865679341899949780061669713688551826503688987567689331909860582139236521731235677136059344649165027484781054655254017340918414619780841472 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS003G023082F03LogY * q11EdgeS003G023082F03LogP6) / ((1 : Rat) - (q11EdgeS003G023082F03LogY ^ 2)))) = N3.frac (1454333499275009452569434825865134390776247607510728012375029717717509189713905068273877908454666720202744632024756595458984375) (4992080932839670949974890030834856844275913251844493783844665954930291069618260865617838568029672324582513742390527327627008670459207309890420736) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge60 : (q11EdgeS003G023082F03LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS003G023082F03LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS003G023082F03LogK : Rat) = N3.frac (5) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS003G023082F03LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1180596584817 : Int) * 68719476736 - (73787286551 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 68719476736 := rfl
  have hBridge70 : (q11EdgeS003G023082F03LogUp - q11EdgeS003G023082F03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1180596584816 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (73787286551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 68719476736 * (1180596584816 : Int) = (1 : Int) * 1099511627776 * (73787286551 : Int) := rfl
  have hBridge76 : ((q11EdgeS003G023082F03LogUp - q11EdgeS003G023082F03LogDown) / q11EdgeS003G023082F03LogDown) = N3.frac (1) (1180596584816) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (601645141337618458782866277943468508313797510210606020839210049233815602121755480326389782844949547289847823140169323573477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (4992080932839670949974890030834856844275913251844493783844665954930291069618260865617838568029672324582513742390527327627008670459207309890420736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (4992080932839670949974890030834856844275913251844493783844665954930291069618260865617838568029672324582513742390527327627008670459207309890420736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((42809328791270170736887778518586430420104943283422081207983599793410023258109953884152786399420177270957060639128657775480 : Int) * 4992080932839670949974890030834856844275913251844493783844665954930291069618260865617838568029672324582513742390527327627008670459207309890420736 - (1454333499275009452569434825865134390776247607510728012375029717717509189713905068273877908454666720202744632024756595458984375 : Int) * 601645141337618458782866277943468508313797510210606020839210049233815602121755480326389782844949547289847823140169323573477) * (4992080932839670949974890030834856844275913251844493783844665954930291069618260865617838568029672324582513742390527327627008670459207309890420736 : Int) = (355205451391886599221718542076627895136531996868636942948353971217242624327646187608566683863336659976319540999679162389438511493892778113480265 : Int) * 601645141337618458782866277943468508313797510210606020839210049233815602121755480326389782844949547289847823140169323573477 * 4992080932839670949974890030834856844275913251844493783844665954930291069618260865617838568029672324582513742390527327627008670459207309890420736 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS003G023082F03LogY * q11EdgeS003G023082F03LogH0)) - ((2 : Rat) * ((q11EdgeS003G023082F03LogY * q11EdgeS003G023082F03LogP6) / ((1 : Rat) - (q11EdgeS003G023082F03LogY ^ 2))))) = N3.frac (355205451391886599221718542076627895136531996868636942948353971217242624327646187608566683863336659976319540999679162389438511493892778113480265) (4992080932839670949974890030834856844275913251844493783844665954930291069618260865617838568029672324582513742390527327627008670459207309890420736) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS003G023082F03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (4992080932839670949974890030834856844275913251844493783844665954930291069618260865617838568029672324582513742390527327627008670459207309890420736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (476081937107054800984848979075895008494941067871522310623613925450352770768953405916007859042136414011241316069653256190014712377472620953600000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((355205451391886599221718542076627895136531996868636942948353971217242624327646187608566683863336659976319540999679162389438511493892778113480265 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 4992080932839670949974890030834856844275913251844493783844665954930291069618260865617838568029672324582513742390527327627008670459207309890420736) * (476081937107054800984848979075895008494941067871522310623613925450352770768953405916007859042136414011241316069653256190014712377472620953600000000000000000000 : Int) = (1683849293710354296455848384206188093680013369708702318436358583787928328680542966209576638397920481659798173844649134238244680300248579909825286762745057765881 : Int) * 4992080932839670949974890030834856844275913251844493783844665954930291069618260865617838568029672324582513742390527327627008670459207309890420736 * 200000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS003G023082F03LogY * q11EdgeS003G023082F03LogH0)) - ((2 : Rat) * ((q11EdgeS003G023082F03LogY * q11EdgeS003G023082F03LogP6) / ((1 : Rat) - (q11EdgeS003G023082F03LogY ^ 2))))) + ((q11EdgeS003G023082F03LogK : Rat) * L2.lo)) = N3.frac (1683849293710354296455848384206188093680013369708702318436358583787928328680542966209576638397920481659798173844649134238244680300248579909825286762745057765881) (476081937107054800984848979075895008494941067871522310623613925450352770768953405916007859042136414011241316069653256190014712377472620953600000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (601645141337618458782866277943468508313797510210606020839210049233815602121755480326389782844949547289847823140169323573477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (4992080932839670949974890030834856844275913251844493783844665954930291069618260865617838568029672324582513742390527327627008670459207309890420736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (453825539349060995452262730075896076752355750167681253076787814084571915419841896874348960729970211325683067490047938875182606405382482717310976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((42809328791270170736887778518586430420104943283422081207983599793410023258109953884152786399420177270957060639128657775480 : Int) * 4992080932839670949974890030834856844275913251844493783844665954930291069618260865617838568029672324582513742390527327627008670459207309890420736 + (1454333499275009452569434825865134390776247607510728012375029717717509189713905068273877908454666720202744632024756595458984375 : Int) * 601645141337618458782866277943468508313797510210606020839210049233815602121755480326389782844949547289847823140169323573477) * (453825539349060995452262730075896076752355750167681253076787814084571915419841896874348960729970211325683067490047938875182606405382482717310976 : Int) = (32291404671989691102762321875149709115945604418082338590986289658063513552518693003962278481013345138552305264455691163175252322127815366495365 : Int) * 601645141337618458782866277943468508313797510210606020839210049233815602121755480326389782844949547289847823140169323573477 * 4992080932839670949974890030834856844275913251844493783844665954930291069618260865617838568029672324582513742390527327627008670459207309890420736 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS003G023082F03LogY * q11EdgeS003G023082F03LogH0)) + ((2 : Rat) * ((q11EdgeS003G023082F03LogY * q11EdgeS003G023082F03LogP6) / ((1 : Rat) - (q11EdgeS003G023082F03LogY ^ 2))))) = N3.frac (32291404671989691102762321875149709115945604418082338590986289658063513552518693003962278481013345138552305264455691163175252322127815366495365) (453825539349060995452262730075896076752355750167681253076787814084571915419841896874348960729970211325683067490047938875182606405382482717310976) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (453825539349060995452262730075896076752355750167681253076787814084571915419841896874348960729970211325683067490047938875182606405382482717310976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1180596584816 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (4992080932839670949974890030834856844275913251844493783844665954930291069618260865617838568029672324582513742390527327627008670459207309890420736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((32291404671989691102762321875149709115945604418082338590986289658063513552518693003962278481013345138552305264455691163175252322127815366495365 : Int) * 1180596584816 + (1 : Int) * 453825539349060995452262730075896076752355750167681253076787814084571915419841896874348960729970211325683067490047938875182606405382482717310976) * (4992080932839670949974890030834856844275913251844493783844665954930291069618260865617838568029672324582513742390527327627008670459207309890420736 : Int) = (355205451396115041376309417131189529668160919584382629902174097218081542663779094100979134560782349198185976327088805794715843437561374506371511 : Int) * 453825539349060995452262730075896076752355750167681253076787814084571915419841896874348960729970211325683067490047938875182606405382482717310976 * 1180596584816 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS003G023082F03LogY * q11EdgeS003G023082F03LogH0)) + ((2 : Rat) * ((q11EdgeS003G023082F03LogY * q11EdgeS003G023082F03LogP6) / ((1 : Rat) - (q11EdgeS003G023082F03LogY ^ 2))))) + ((q11EdgeS003G023082F03LogUp - q11EdgeS003G023082F03LogDown) / q11EdgeS003G023082F03LogDown)) = N3.frac (355205451396115041376309417131189529668160919584382629902174097218081542663779094100979134560782349198185976327088805794715843437561374506371511) (4992080932839670949974890030834856844275913251844493783844665954930291069618260865617838568029672324582513742390527327627008670459207309890420736) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS003G023082F03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (4992080932839670949974890030834856844275913251844493783844665954930291069618260865617838568029672324582513742390527327627008670459207309890420736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (476081937107054800984848979075895008494941067871522310623613925450352770768953405916007859042136414011241316069653256190014712377472620953600000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((355205451396115041376309417131189529668160919584382629902174097218081542663779094100979134560782349198185976327088805794715843437561374506371511 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 4992080932839670949974890030834856844275913251844493783844665954930291069618260865617838568029672324582513742390527327627008670459207309890420736) * (476081937107054800984848979075895008494941067871522310623613925450352770768953405916007859042136414011241316069653256190014712377472620953600000000000000000000 : Int) = (1683849293710757552126353076257003674933208500330604781507723910884873269939484257662658141888896528560543148759920703016110080677104547720553959682237401339399 : Int) * 4992080932839670949974890030834856844275913251844493783844665954930291069618260865617838568029672324582513742390527327627008670459207309890420736 * 100000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS003G023082F03LogY * q11EdgeS003G023082F03LogH0)) + ((2 : Rat) * ((q11EdgeS003G023082F03LogY * q11EdgeS003G023082F03LogP6) / ((1 : Rat) - (q11EdgeS003G023082F03LogY ^ 2))))) + ((q11EdgeS003G023082F03LogUp - q11EdgeS003G023082F03LogDown) / q11EdgeS003G023082F03LogDown)) + ((q11EdgeS003G023082F03LogK : Rat) * L2.hi)) = N3.frac (1683849293710757552126353076257003674933208500330604781507723910884873269939484257662658141888896528560543148759920703016110080677104547720553959682237401339399) (476081937107054800984848979075895008494941067871522310623613925450352770768953405916007859042136414011241316069653256190014712377472620953600000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (476081937107054800984848979075895008494941067871522310623613925450352770768953405916007859042136414011241316069653256190014712377472620953600000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (3888851337455 : Int) * 476081937107054800984848979075895008494941067871522310623613925450352770768953405916007859042136414011241316069653256190014712377472620953600000000000000000000 ≤ (1683849293710354296455848384206188093680013369708702318436358583787928328680542966209576638397920481659798173844649134238244680300248579909825286762745057765881 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2314835936321163119706757431719812282709321072752429528124839957461689554302414416384775001250981336948461247070384637491706032794847183803978262968224710656 rfl
  have hInt114 : (1683849293710354296455848384206188093680013369708702318436358583787928328680542966209576638397920481659798173844649134238244680300248579909825286762745057765881 : Int) * 1099511627776 < ((3888851337455 : Int)+1) * 476081937107054800984848979075895008494941067871522310623613925450352770768953405916007859042136414011241316069653256190014712377472620953600000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 473767101170733637865142221644175196212231746798769881095489085492891081214650991499623084040885432674292854822582871552523006344677773769796021737031775289343 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS003G023082F03LogY * q11EdgeS003G023082F03LogH0)) - ((2 : Rat) * ((q11EdgeS003G023082F03LogY * q11EdgeS003G023082F03LogP6) / ((1 : Rat) - (q11EdgeS003G023082F03LogY ^ 2))))) + ((q11EdgeS003G023082F03LogK : Rat) * L2.lo))) = N3.frac (3888851337455) 1099511627776 := root129_rdn_cert (3888851337455 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (476081937107054800984848979075895008494941067871522310623613925450352770768953405916007859042136414011241316069653256190014712377472620953600000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((3888851337456 : Int)-1) * 476081937107054800984848979075895008494941067871522310623613925450352770768953405916007859042136414011241316069653256190014712377472620953600000000000000000000 < (1683849293710757552126353076257003674933208500330604781507723910884873269939484257662658141888896528560543148759920703016110080677104547720553959682237401339399 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 445699134622837431357554209515887883327629690573371680656737760224703769551582648976884629865078257479478729290995711624360710706937085571120860350797131546623 rfl
  have hInt118 : (1683849293710757552126353076257003674933208500330604781507723910884873269939484257662658141888896528560543148759920703016110080677104547720553959682237401339399 : Int) * 1099511627776 ≤ (3888851337456 : Int) * 476081937107054800984848979075895008494941067871522310623613925450352770768953405916007859042136414011241316069653256190014712377472620953600000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 30382802484217369627294769560007125167311377298150629966876165225649001217370756939123229177058156531762586778657544565654001670535535382479139649202868453376 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS003G023082F03LogY * q11EdgeS003G023082F03LogH0)) + ((2 : Rat) * ((q11EdgeS003G023082F03LogY * q11EdgeS003G023082F03LogP6) / ((1 : Rat) - (q11EdgeS003G023082F03LogY ^ 2))))) + ((q11EdgeS003G023082F03LogUp - q11EdgeS003G023082F03LogDown) / q11EdgeS003G023082F03LogDown)) + ((q11EdgeS003G023082F03LogK : Rat) * L2.hi))) = N3.frac (3888851337456) 1099511627776 := root129_rup_cert (3888851337456 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS003G023082F03LogPositive.lo = N3.frac (3888851337455) (1099511627776) := rfl
  have hBridge121 : q11EdgeS003G023082F03LogPositive.hi = N3.frac (243053208591) (68719476736) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (3888851337455 : Int) * 1099511627776 = (3888851337455 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS003G023082F03LogY * q11EdgeS003G023082F03LogH0)) - ((2 : Rat) * ((q11EdgeS003G023082F03LogY * q11EdgeS003G023082F03LogP6) / ((1 : Rat) - (q11EdgeS003G023082F03LogY ^ 2))))) + ((q11EdgeS003G023082F03LogK : Rat) * L2.lo))) = q11EdgeS003G023082F03LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (3888851337456 : Int) * 68719476736 = (243053208591 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS003G023082F03LogY * q11EdgeS003G023082F03LogH0)) + ((2 : Rat) * ((q11EdgeS003G023082F03LogY * q11EdgeS003G023082F03LogP6) / ((1 : Rat) - (q11EdgeS003G023082F03LogY ^ 2))))) + ((q11EdgeS003G023082F03LogUp - q11EdgeS003G023082F03LogDown) / q11EdgeS003G023082F03LogDown)) + ((q11EdgeS003G023082F03LogK : Rat) * L2.hi))) = q11EdgeS003G023082F03LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS003G023082F03LogValue : QI := ⟨((3888851337455 : Rat) / 1099511627776), ((243053208591 : Rat) / 68719476736)⟩
theorem q11EdgeS003G023082F03LogValue_exact : logI q11EdgeS003G023082F03LogArgument = q11EdgeS003G023082F03LogValue := by
  refine q11LogI082_exact q11EdgeS003G023082F03LogArgument q11EdgeS003G023082F03LogK q11EdgeS003G023082F03LogPositive q11EdgeS003G023082F03LogValue q11EdgeS003G023082F03LogK_exact q11EdgeS003G023082F03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G023082F03LogArgument = N3.frac (896403013276263917744173364088502941610973161) (26088651622897043640572477753245104025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (26088651622897043640572477753245104025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26088651622897043640572477753245104024999999 rfl
  have hInt7 : (0 : Int) * 26088651622897043640572477753245104025000000 < (896403013276263917744173364088502941610973161 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 896403013276263917744173364088502941610973160 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G023082F03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G023082F03LogPositive.lo = N3.frac (3888851337455) (1099511627776) := rfl
  have hBridge10 : q11EdgeS003G023082F03LogPositive.hi = N3.frac (243053208591) (68719476736) := rfl
  have hBridge11 : q11EdgeS003G023082F03LogValue.lo = N3.frac (3888851337455) (1099511627776) := rfl
  have hBridge12 : q11EdgeS003G023082F03LogValue.hi = N3.frac (243053208591) (68719476736) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3888851337455 : Int) * 1099511627776 = (3888851337455 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS003G023082F03LogPositive.lo = q11EdgeS003G023082F03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (243053208591 : Int) * 68719476736 = (243053208591 : Int) * 68719476736 := rfl
  have hBridge20 : q11EdgeS003G023082F03LogPositive.hi = q11EdgeS003G023082F03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G023082F03AtanMagnitude : Rat := ((29892790620820976461869 : Rat) / 1680500573050000000000)
def q11EdgeS003G023082F03AtanReduced : Rat := ((1680500573050000000000 : Rat) / 29892790620820976461869)
def q11EdgeS003G023082F03AtanRatio : Rat := ((1680500573050000000000 : Rat) / 29892790620820976461869)
def q11EdgeS003G023082F03AtanDown : Rat := ((61811891167 : Rat) / 1099511627776)
def q11EdgeS003G023082F03AtanUp : Rat := ((1931621599 : Rat) / 34359738368)
def q11EdgeS003G023082F03AtanIndex : Nat := 0
theorem q11EdgeS003G023082F03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G023082F03AtanArgument = q11EdgeS003G023082F03AtanMagnitude := by
  have hBridge1 : q11EdgeS003G023082F03AtanArgument = N3.frac (29892790620820976461869) (1680500573050000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1680500573050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1680500573049999999999 rfl
  have hInt5 : (0 : Int) * 1680500573050000000000 ≤ (29892790620820976461869 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29892790620820976461869 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G023082F03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G023082F03AtanMagnitude = N3.frac (29892790620820976461869) (1680500573050000000000) := rfl
  have hInt8 : (1680500573050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1680500573050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (29892790620820976461869 : Int) * 1680500573050000000000 = (29892790620820976461869 : Int) * 1680500573050000000000 := rfl
  have hBridge11 : q11EdgeS003G023082F03AtanArgument = q11EdgeS003G023082F03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G023082F03AtanReduced_exact : q11AtanPArg082 q11EdgeS003G023082F03AtanMagnitude = q11EdgeS003G023082F03AtanReduced := by
  have hBridge1 : q11EdgeS003G023082F03AtanMagnitude = N3.frac (29892790620820976461869) (1680500573050000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1680500573050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1680500573049999999999 rfl
  have hInt5 : (1 : Int) * 1680500573050000000000 < (29892790620820976461869 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 28212290047770976461868 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G023082F03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1680500573050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (29892790620820976461869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (29892790620820976461869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 1680500573050000000000 * (29892790620820976461869 : Int) = (1680500573050000000000 : Int) * 1 * (29892790620820976461869 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G023082F03AtanMagnitude) = N3.frac (1680500573050000000000) (29892790620820976461869) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G023082F03AtanReduced = N3.frac (1680500573050000000000) (29892790620820976461869) := rfl
  have hInt14 : (29892790620820976461869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (29892790620820976461869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1680500573050000000000 : Int) * 29892790620820976461869 = (1680500573050000000000 : Int) * 29892790620820976461869 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G023082F03AtanMagnitude) = q11EdgeS003G023082F03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G023082F03AtanIndex_exact : atIdx q11EdgeS003G023082F03AtanReduced = q11EdgeS003G023082F03AtanIndex := by
  have hBridge1 : q11EdgeS003G023082F03AtanReduced = N3.frac (1680500573050000000000) (29892790620820976461869) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (29892790620820976461869 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29892790620820976461868 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (1680500573050000000000 : Int) * 8 < (1 : Int) * 29892790620820976461869 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16448786036420976461868 rfl
  have hBridge13 : q11EdgeS003G023082F03AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS003G023082F03AtanIndex]
theorem q11EdgeS003G023082F03AtanRatio_exact : (q11EdgeS003G023082F03AtanReduced - (q11EdgeS003G023082F03AtanIndex : Rat) / 4) / (1 + q11EdgeS003G023082F03AtanReduced * ((q11EdgeS003G023082F03AtanIndex : Rat) / 4)) = q11EdgeS003G023082F03AtanRatio := by
  have hBridge1 : q11EdgeS003G023082F03AtanReduced = N3.frac (1680500573050000000000) (29892790620820976461869) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS003G023082F03AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS003G023082F03AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS003G023082F03AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G023082F03AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (29892790620820976461869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (29892790620820976461869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1680500573050000000000 : Int) * 1 - (0 : Int) * 29892790620820976461869) * (29892790620820976461869 : Int) = (1680500573050000000000 : Int) * 29892790620820976461869 * 1 := rfl
  have hBridge16 : (q11EdgeS003G023082F03AtanReduced - ((q11EdgeS003G023082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (1680500573050000000000) (29892790620820976461869) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (29892790620820976461869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1680500573050000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 29892790620820976461869 * 1 := rfl
  have hBridge22 : (q11EdgeS003G023082F03AtanReduced * ((q11EdgeS003G023082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G023082F03AtanReduced * ((q11EdgeS003G023082F03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (29892790620820976461869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (29892790620820976461869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1680500573050000000000 : Int) * 1 * (29892790620820976461869 : Int) = (1680500573050000000000 : Int) * 29892790620820976461869 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G023082F03AtanReduced - ((q11EdgeS003G023082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G023082F03AtanReduced * ((q11EdgeS003G023082F03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (1680500573050000000000) (29892790620820976461869) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G023082F03AtanRatio = N3.frac (1680500573050000000000) (29892790620820976461869) := rfl
  have hInt35 : (29892790620820976461869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (29892790620820976461869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (1680500573050000000000 : Int) * 29892790620820976461869 = (1680500573050000000000 : Int) * 29892790620820976461869 := rfl
  have hBridge38 : ((q11EdgeS003G023082F03AtanReduced - ((q11EdgeS003G023082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G023082F03AtanReduced * ((q11EdgeS003G023082F03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G023082F03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G023082F03AtanDown_exact : rdn q11EdgeS003G023082F03AtanRatio = q11EdgeS003G023082F03AtanDown := by
  have hBridge1 : q11EdgeS003G023082F03AtanRatio = N3.frac (1680500573050000000000) (29892790620820976461869) := rfl
  have hInt2 : 0 < (29892790620820976461869 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (61811891167 : Int) * 29892790620820976461869 ≤ (1680500573050000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 20601735785084646588877 rfl
  have hInt4 : (1680500573050000000000 : Int) * 1099511627776 < ((61811891167 : Int)+1) * 29892790620820976461869 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9291054835736329872991 rfl
  have hBridge5 : (rdn q11EdgeS003G023082F03AtanRatio) = N3.frac (61811891167) 1099511627776 := root129_rdn_cert (61811891167 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G023082F03AtanDown = N3.frac (61811891167) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (61811891167 : Int) * 1099511627776 = (61811891167 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G023082F03AtanRatio) = q11EdgeS003G023082F03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G023082F03AtanUp_exact : rup q11EdgeS003G023082F03AtanRatio = q11EdgeS003G023082F03AtanUp := by
  have hBridge1 : q11EdgeS003G023082F03AtanRatio = N3.frac (1680500573050000000000) (29892790620820976461869) := rfl
  have hInt2 : 0 < (29892790620820976461869 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((61811891168 : Int)-1) * 29892790620820976461869 < (1680500573050000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 20601735785084646588876 rfl
  have hInt4 : (1680500573050000000000 : Int) * 1099511627776 ≤ (61811891168 : Int) * 29892790620820976461869 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9291054835736329872992 rfl
  have hBridge5 : (rup q11EdgeS003G023082F03AtanRatio) = N3.frac (61811891168) 1099511627776 := root129_rup_cert (61811891168 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G023082F03AtanUp = N3.frac (1931621599) (34359738368) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (61811891168 : Int) * 34359738368 = (1931621599 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G023082F03AtanRatio) = q11EdgeS003G023082F03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G023082F03AtanH0 : Rat := ((8938087721516565611259733195487245307882259292736612129790764643826326090978718683707572188052893945593987515576479163973893 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS003G023082F03AtanH1 : Rat := ((2462397388527324953349439516507264405833476532133745130371958976961751958249655642473235488815934523 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS003G023082F03AtanH2 : Rat := ((1221667725670924008277153097254943242793604530001020139751295980295132935813 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS003G023082F03AtanH3 : Rat := ((144333922236392229134582134990503227891710959581119 : Rat) / (693 * 2 ^ 160))
def q11EdgeS003G023082F03AtanH4 : Rat := ((13263797626754151448170935 : Rat) / (99 * 2 ^ 80))
def q11EdgeS003G023082F03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G023082F03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G023082F03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G023082F03AtanP1 : Rat := ((3820709889641052621889 : Rat) / (1 * 2 ^ 80))
def q11EdgeS003G023082F03AtanP2 : Rat := ((14597824060800944505052308784672761201928321 : Rat) / (1 * 2 ^ 160))
def q11EdgeS003G023082F03AtanP3 : Rat := ((55774050756342279319044341060172160306650362619243714139693618369 : Rat) / (1 * 2 ^ 240))
def q11EdgeS003G023082F03AtanP4 : Rat := ((213096467310098977533796281571064273292584014203083829514895315488163367103608821879041 : Rat) / (1 * 2 ^ 320))
def q11EdgeS003G023082F03AtanP5 : Rat := ((814179780099266442116586813466131938632303977899386262848245908505182964113346469767822357715838620666928449 : Rat) / (1 * 2 ^ 400))
def q11EdgeS003G023082F03AtanP6 : Rat := ((3110744737771044779762333546541479295899332594377663455240292323372359111314059317815675766742724865409985297350671945023814220161 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS003G023082F03AtanH6_exact : hsum (-q11EdgeS003G023082F03AtanDown ^ 2) 6 0 = q11EdgeS003G023082F03AtanH6 := by
  have hBridge1 : q11EdgeS003G023082F03AtanDown = N3.frac (61811891167) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (61811891167 : Int) * (61811891167 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3820709889641052621889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G023082F03AtanDown * q11EdgeS003G023082F03AtanDown) = N3.frac (3820709889641052621889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G023082F03AtanDown ^ 2) = (q11EdgeS003G023082F03AtanDown * q11EdgeS003G023082F03AtanDown) := pow_two q11EdgeS003G023082F03AtanDown
  have hBridge8 : (q11EdgeS003G023082F03AtanDown ^ 2) = N3.frac (3820709889641052621889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G023082F03AtanDown ^ 2)) = N3.frac (-3820709889641052621889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3820709889641052621889) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G023082F03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G023082F03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G023082F03AtanH5_exact : hsum (-q11EdgeS003G023082F03AtanDown ^ 2) 5 1 = q11EdgeS003G023082F03AtanH5 := by
  have hBridge1 : q11EdgeS003G023082F03AtanDown = N3.frac (61811891167) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (61811891167 : Int) * (61811891167 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3820709889641052621889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G023082F03AtanDown * q11EdgeS003G023082F03AtanDown) = N3.frac (3820709889641052621889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G023082F03AtanDown ^ 2) = (q11EdgeS003G023082F03AtanDown * q11EdgeS003G023082F03AtanDown) := pow_two q11EdgeS003G023082F03AtanDown
  have hBridge8 : (q11EdgeS003G023082F03AtanDown ^ 2) = N3.frac (3820709889641052621889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G023082F03AtanDown ^ 2)) = N3.frac (-3820709889641052621889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3820709889641052621889) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G023082F03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G023082F03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-3820709889641052621889 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G023082F03AtanDown ^ 2)) * q11EdgeS003G023082F03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G023082F03AtanDown ^ 2)) * q11EdgeS003G023082F03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G023082F03AtanDown ^ 2)) * q11EdgeS003G023082F03AtanH6)) = q11EdgeS003G023082F03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G023082F03AtanDown ^ 2) 5 0 q11EdgeS003G023082F03AtanH6 q11EdgeS003G023082F03AtanH5 q11EdgeS003G023082F03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_fd716bb5b5dacf78 : q11EdgeS003G023082F03AtanH4 = N3.frac (13263797626754151448170935) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G023082F03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G023082F03AtanH4_exact : hsum (-q11EdgeS003G023082F03AtanDown ^ 2) 4 2 = q11EdgeS003G023082F03AtanH4 := by
  have hBridge1 : q11EdgeS003G023082F03AtanDown = N3.frac (61811891167) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (61811891167 : Int) * (61811891167 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3820709889641052621889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G023082F03AtanDown * q11EdgeS003G023082F03AtanDown) = N3.frac (3820709889641052621889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G023082F03AtanDown ^ 2) = (q11EdgeS003G023082F03AtanDown * q11EdgeS003G023082F03AtanDown) := pow_two q11EdgeS003G023082F03AtanDown
  have hBridge8 : (q11EdgeS003G023082F03AtanDown ^ 2) = N3.frac (3820709889641052621889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G023082F03AtanDown ^ 2)) = N3.frac (-3820709889641052621889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3820709889641052621889) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G023082F03AtanH4 = N3.frac (13263797626754151448170935) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_fd716bb5b5dacf78
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G023082F03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-3820709889641052621889 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-3820709889641052621889 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G023082F03AtanDown ^ 2)) * q11EdgeS003G023082F03AtanH5) = N3.frac (-3820709889641052621889) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-3820709889641052621889 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13263797626754151448170935 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G023082F03AtanDown ^ 2)) * q11EdgeS003G023082F03AtanH5)) = N3.frac (13263797626754151448170935) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13263797626754151448170935 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13263797626754151448170935 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G023082F03AtanDown ^ 2)) * q11EdgeS003G023082F03AtanH5)) = q11EdgeS003G023082F03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G023082F03AtanDown ^ 2) 4 1 q11EdgeS003G023082F03AtanH5 q11EdgeS003G023082F03AtanH4 q11EdgeS003G023082F03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_569c1065cfcbf68d : q11EdgeS003G023082F03AtanH3 = N3.frac (144333922236392229134582134990503227891710959581119) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G023082F03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G023082F03AtanH3_exact : hsum (-q11EdgeS003G023082F03AtanDown ^ 2) 3 3 = q11EdgeS003G023082F03AtanH3 := by
  have hBridge1 : q11EdgeS003G023082F03AtanDown = N3.frac (61811891167) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (61811891167 : Int) * (61811891167 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3820709889641052621889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G023082F03AtanDown * q11EdgeS003G023082F03AtanDown) = N3.frac (3820709889641052621889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G023082F03AtanDown ^ 2) = (q11EdgeS003G023082F03AtanDown * q11EdgeS003G023082F03AtanDown) := pow_two q11EdgeS003G023082F03AtanDown
  have hBridge8 : (q11EdgeS003G023082F03AtanDown ^ 2) = N3.frac (3820709889641052621889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G023082F03AtanDown ^ 2)) = N3.frac (-3820709889641052621889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3820709889641052621889) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G023082F03AtanH3 = N3.frac (144333922236392229134582134990503227891710959581119) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_569c1065cfcbf68d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G023082F03AtanH4 = N3.frac (13263797626754151448170935) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_fd716bb5b5dacf78
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-3820709889641052621889 : Int) * (13263797626754151448170935 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-50677122766737109654666206915541579175194596215 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G023082F03AtanDown ^ 2)) * q11EdgeS003G023082F03AtanH4) = N3.frac (-50677122766737109654666206915541579175194596215) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-50677122766737109654666206915541579175194596215 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144333922236392229134582134990503227891710959581119 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G023082F03AtanDown ^ 2)) * q11EdgeS003G023082F03AtanH4)) = N3.frac (144333922236392229134582134990503227891710959581119) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144333922236392229134582134990503227891710959581119 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144333922236392229134582134990503227891710959581119 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G023082F03AtanDown ^ 2)) * q11EdgeS003G023082F03AtanH4)) = q11EdgeS003G023082F03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G023082F03AtanDown ^ 2) 3 2 q11EdgeS003G023082F03AtanH4 q11EdgeS003G023082F03AtanH3 q11EdgeS003G023082F03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_f451f8e87c10f9de : q11EdgeS003G023082F03AtanH2 = N3.frac (1221667725670924008277153097254943242793604530001020139751295980295132935813) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G023082F03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G023082F03AtanH2_exact : hsum (-q11EdgeS003G023082F03AtanDown ^ 2) 2 4 = q11EdgeS003G023082F03AtanH2 := by
  have hBridge1 : q11EdgeS003G023082F03AtanDown = N3.frac (61811891167) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (61811891167 : Int) * (61811891167 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3820709889641052621889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G023082F03AtanDown * q11EdgeS003G023082F03AtanDown) = N3.frac (3820709889641052621889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G023082F03AtanDown ^ 2) = (q11EdgeS003G023082F03AtanDown * q11EdgeS003G023082F03AtanDown) := pow_two q11EdgeS003G023082F03AtanDown
  have hBridge8 : (q11EdgeS003G023082F03AtanDown ^ 2) = N3.frac (3820709889641052621889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G023082F03AtanDown ^ 2)) = N3.frac (-3820709889641052621889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3820709889641052621889) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G023082F03AtanH2 = N3.frac (1221667725670924008277153097254943242793604530001020139751295980295132935813) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_f451f8e87c10f9de
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G023082F03AtanH3 = N3.frac (144333922236392229134582134990503227891710959581119) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_569c1065cfcbf68d
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-3820709889641052621889 : Int) * (144333922236392229134582134990503227891710959581119 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-551458044099266424814414151979857734968362106756759645395423440130513791 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G023082F03AtanDown ^ 2)) * q11EdgeS003G023082F03AtanH3) = N3.frac (-551458044099266424814414151979857734968362106756759645395423440130513791) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-551458044099266424814414151979857734968362106756759645395423440130513791 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1221667725670924008277153097254943242793604530001020139751295980295132935813 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G023082F03AtanDown ^ 2)) * q11EdgeS003G023082F03AtanH3)) = N3.frac (1221667725670924008277153097254943242793604530001020139751295980295132935813) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1221667725670924008277153097254943242793604530001020139751295980295132935813 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1221667725670924008277153097254943242793604530001020139751295980295132935813 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G023082F03AtanDown ^ 2)) * q11EdgeS003G023082F03AtanH3)) = q11EdgeS003G023082F03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G023082F03AtanDown ^ 2) 2 3 q11EdgeS003G023082F03AtanH3 q11EdgeS003G023082F03AtanH2 q11EdgeS003G023082F03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_786312cd65349973 : q11EdgeS003G023082F03AtanH1 = N3.frac (2462397388527324953349439516507264405833476532133745130371958976961751958249655642473235488815934523) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G023082F03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G023082F03AtanH1_exact : hsum (-q11EdgeS003G023082F03AtanDown ^ 2) 1 5 = q11EdgeS003G023082F03AtanH1 := by
  have hBridge1 : q11EdgeS003G023082F03AtanDown = N3.frac (61811891167) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (61811891167 : Int) * (61811891167 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3820709889641052621889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G023082F03AtanDown * q11EdgeS003G023082F03AtanDown) = N3.frac (3820709889641052621889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G023082F03AtanDown ^ 2) = (q11EdgeS003G023082F03AtanDown * q11EdgeS003G023082F03AtanDown) := pow_two q11EdgeS003G023082F03AtanDown
  have hBridge8 : (q11EdgeS003G023082F03AtanDown ^ 2) = N3.frac (3820709889641052621889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G023082F03AtanDown ^ 2)) = N3.frac (-3820709889641052621889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3820709889641052621889) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G023082F03AtanH1 = N3.frac (2462397388527324953349439516507264405833476532133745130371958976961751958249655642473235488815934523) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_786312cd65349973
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G023082F03AtanH2 = N3.frac (1221667725670924008277153097254943242793604530001020139751295980295132935813) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_f451f8e87c10f9de
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-3820709889641052621889 : Int) * (1221667725670924008277153097254943242793604530001020139751295980295132935813 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-4667637961326191816810554118568286532647191188188818916874080072911825026984192803285721595810757 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G023082F03AtanDown ^ 2)) * q11EdgeS003G023082F03AtanH2) = N3.frac (-4667637961326191816810554118568286532647191188188818916874080072911825026984192803285721595810757) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-4667637961326191816810554118568286532647191188188818916874080072911825026984192803285721595810757 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2462397388527324953349439516507264405833476532133745130371958976961751958249655642473235488815934523 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G023082F03AtanDown ^ 2)) * q11EdgeS003G023082F03AtanH2)) = N3.frac (2462397388527324953349439516507264405833476532133745130371958976961751958249655642473235488815934523) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2462397388527324953349439516507264405833476532133745130371958976961751958249655642473235488815934523 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2462397388527324953349439516507264405833476532133745130371958976961751958249655642473235488815934523 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G023082F03AtanDown ^ 2)) * q11EdgeS003G023082F03AtanH2)) = q11EdgeS003G023082F03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G023082F03AtanDown ^ 2) 1 4 q11EdgeS003G023082F03AtanH2 q11EdgeS003G023082F03AtanH1 q11EdgeS003G023082F03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_1a69e534876272ae : q11EdgeS003G023082F03AtanH0 = N3.frac (8938087721516565611259733195487245307882259292736612129790764643826326090978718683707572188052893945593987515576479163973893) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G023082F03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G023082F03AtanH0_exact : hsum (-q11EdgeS003G023082F03AtanDown ^ 2) 0 6 = q11EdgeS003G023082F03AtanH0 := by
  have hBridge1 : q11EdgeS003G023082F03AtanDown = N3.frac (61811891167) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (61811891167 : Int) * (61811891167 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3820709889641052621889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G023082F03AtanDown * q11EdgeS003G023082F03AtanDown) = N3.frac (3820709889641052621889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G023082F03AtanDown ^ 2) = (q11EdgeS003G023082F03AtanDown * q11EdgeS003G023082F03AtanDown) := pow_two q11EdgeS003G023082F03AtanDown
  have hBridge8 : (q11EdgeS003G023082F03AtanDown ^ 2) = N3.frac (3820709889641052621889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G023082F03AtanDown ^ 2)) = N3.frac (-3820709889641052621889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3820709889641052621889) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G023082F03AtanH0 = N3.frac (8938087721516565611259733195487245307882259292736612129790764643826326090978718683707572188052893945593987515576479163973893) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_1a69e534876272ae
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G023082F03AtanH1 = N3.frac (2462397388527324953349439516507264405833476532133745130371958976961751958249655642473235488815934523) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_786312cd65349973
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-3820709889641052621889 : Int) * (2462397388527324953349439516507264405833476532133745130371958976961751958249655642473235488815934523 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-9408106054572651898026735503190836670171279416647342167470026587017919309636055684148961062783640331416975309090900573947 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G023082F03AtanDown ^ 2)) * q11EdgeS003G023082F03AtanH1) = N3.frac (-9408106054572651898026735503190836670171279416647342167470026587017919309636055684148961062783640331416975309090900573947) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-9408106054572651898026735503190836670171279416647342167470026587017919309636055684148961062783640331416975309090900573947 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8938087721516565611259733195487245307882259292736612129790764643826326090978718683707572188052893945593987515576479163973893 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G023082F03AtanDown ^ 2)) * q11EdgeS003G023082F03AtanH1)) = N3.frac (8938087721516565611259733195487245307882259292736612129790764643826326090978718683707572188052893945593987515576479163973893) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8938087721516565611259733195487245307882259292736612129790764643826326090978718683707572188052893945593987515576479163973893 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8938087721516565611259733195487245307882259292736612129790764643826326090978718683707572188052893945593987515576479163973893 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G023082F03AtanDown ^ 2)) * q11EdgeS003G023082F03AtanH1)) = q11EdgeS003G023082F03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G023082F03AtanDown ^ 2) 0 5 q11EdgeS003G023082F03AtanH1 q11EdgeS003G023082F03AtanH0 q11EdgeS003G023082F03AtanH1_exact hBridge33
theorem q11EdgeS003G023082F03AtanP0_exact : (q11EdgeS003G023082F03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G023082F03AtanP0 := by
  have hBridge1 : q11EdgeS003G023082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G023082F03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_e2c32dac0e4d6fc5 : q11EdgeS003G023082F03AtanP1 = N3.frac (3820709889641052621889) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G023082F03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G023082F03AtanP1_exact : (q11EdgeS003G023082F03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G023082F03AtanP1 := by
  have hBridge1 : q11EdgeS003G023082F03AtanP1 = N3.frac (3820709889641052621889) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_e2c32dac0e4d6fc5
  have hBridge2 : q11EdgeS003G023082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G023082F03AtanDown = N3.frac (61811891167) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (61811891167 : Int) * (61811891167 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3820709889641052621889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G023082F03AtanDown * q11EdgeS003G023082F03AtanDown) = N3.frac (3820709889641052621889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G023082F03AtanDown ^ 2) = (q11EdgeS003G023082F03AtanDown * q11EdgeS003G023082F03AtanDown) := pow_two q11EdgeS003G023082F03AtanDown
  have hBridge10 : (q11EdgeS003G023082F03AtanDown ^ 2) = N3.frac (3820709889641052621889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (3820709889641052621889 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3820709889641052621889 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G023082F03AtanP0 * (q11EdgeS003G023082F03AtanDown ^ 2)) = N3.frac (3820709889641052621889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3820709889641052621889 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (3820709889641052621889 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G023082F03AtanP0 * (q11EdgeS003G023082F03AtanDown ^ 2)) = q11EdgeS003G023082F03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G023082F03AtanDown ^ 2) 0 q11EdgeS003G023082F03AtanP0 q11EdgeS003G023082F03AtanP1 q11EdgeS003G023082F03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_0648e12d547dcaeb : q11EdgeS003G023082F03AtanP2 = N3.frac (14597824060800944505052308784672761201928321) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G023082F03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G023082F03AtanP2_exact : (q11EdgeS003G023082F03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G023082F03AtanP2 := by
  have hBridge1 : q11EdgeS003G023082F03AtanP2 = N3.frac (14597824060800944505052308784672761201928321) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_0648e12d547dcaeb
  have hBridge2 : q11EdgeS003G023082F03AtanP1 = N3.frac (3820709889641052621889) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_e2c32dac0e4d6fc5
  have hBridge3 : q11EdgeS003G023082F03AtanDown = N3.frac (61811891167) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (61811891167 : Int) * (61811891167 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3820709889641052621889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G023082F03AtanDown * q11EdgeS003G023082F03AtanDown) = N3.frac (3820709889641052621889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G023082F03AtanDown ^ 2) = (q11EdgeS003G023082F03AtanDown * q11EdgeS003G023082F03AtanDown) := pow_two q11EdgeS003G023082F03AtanDown
  have hBridge10 : (q11EdgeS003G023082F03AtanDown ^ 2) = N3.frac (3820709889641052621889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3820709889641052621889 : Int) * (3820709889641052621889 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (14597824060800944505052308784672761201928321 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G023082F03AtanP1 * (q11EdgeS003G023082F03AtanDown ^ 2)) = N3.frac (14597824060800944505052308784672761201928321) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (14597824060800944505052308784672761201928321 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (14597824060800944505052308784672761201928321 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G023082F03AtanP1 * (q11EdgeS003G023082F03AtanDown ^ 2)) = q11EdgeS003G023082F03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G023082F03AtanDown ^ 2) 1 q11EdgeS003G023082F03AtanP1 q11EdgeS003G023082F03AtanP2 q11EdgeS003G023082F03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_29711271669b7e4f : q11EdgeS003G023082F03AtanP3 = N3.frac (55774050756342279319044341060172160306650362619243714139693618369) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G023082F03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G023082F03AtanP3_exact : (q11EdgeS003G023082F03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G023082F03AtanP3 := by
  have hBridge1 : q11EdgeS003G023082F03AtanP3 = N3.frac (55774050756342279319044341060172160306650362619243714139693618369) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_29711271669b7e4f
  have hBridge2 : q11EdgeS003G023082F03AtanP2 = N3.frac (14597824060800944505052308784672761201928321) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_0648e12d547dcaeb
  have hBridge3 : q11EdgeS003G023082F03AtanDown = N3.frac (61811891167) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (61811891167 : Int) * (61811891167 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3820709889641052621889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G023082F03AtanDown * q11EdgeS003G023082F03AtanDown) = N3.frac (3820709889641052621889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G023082F03AtanDown ^ 2) = (q11EdgeS003G023082F03AtanDown * q11EdgeS003G023082F03AtanDown) := pow_two q11EdgeS003G023082F03AtanDown
  have hBridge10 : (q11EdgeS003G023082F03AtanDown ^ 2) = N3.frac (3820709889641052621889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (14597824060800944505052308784672761201928321 : Int) * (3820709889641052621889 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (55774050756342279319044341060172160306650362619243714139693618369 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G023082F03AtanP2 * (q11EdgeS003G023082F03AtanDown ^ 2)) = N3.frac (55774050756342279319044341060172160306650362619243714139693618369) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (55774050756342279319044341060172160306650362619243714139693618369 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (55774050756342279319044341060172160306650362619243714139693618369 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G023082F03AtanP2 * (q11EdgeS003G023082F03AtanDown ^ 2)) = q11EdgeS003G023082F03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G023082F03AtanDown ^ 2) 2 q11EdgeS003G023082F03AtanP2 q11EdgeS003G023082F03AtanP3 q11EdgeS003G023082F03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_d054d16a107c1e61 : q11EdgeS003G023082F03AtanP4 = N3.frac (213096467310098977533796281571064273292584014203083829514895315488163367103608821879041) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G023082F03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G023082F03AtanP4_exact : (q11EdgeS003G023082F03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G023082F03AtanP4 := by
  have hBridge1 : q11EdgeS003G023082F03AtanP4 = N3.frac (213096467310098977533796281571064273292584014203083829514895315488163367103608821879041) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_d054d16a107c1e61
  have hBridge2 : q11EdgeS003G023082F03AtanP3 = N3.frac (55774050756342279319044341060172160306650362619243714139693618369) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_29711271669b7e4f
  have hBridge3 : q11EdgeS003G023082F03AtanDown = N3.frac (61811891167) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (61811891167 : Int) * (61811891167 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3820709889641052621889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G023082F03AtanDown * q11EdgeS003G023082F03AtanDown) = N3.frac (3820709889641052621889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G023082F03AtanDown ^ 2) = (q11EdgeS003G023082F03AtanDown * q11EdgeS003G023082F03AtanDown) := pow_two q11EdgeS003G023082F03AtanDown
  have hBridge10 : (q11EdgeS003G023082F03AtanDown ^ 2) = N3.frac (3820709889641052621889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (55774050756342279319044341060172160306650362619243714139693618369 : Int) * (3820709889641052621889 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (213096467310098977533796281571064273292584014203083829514895315488163367103608821879041 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G023082F03AtanP3 * (q11EdgeS003G023082F03AtanDown ^ 2)) = N3.frac (213096467310098977533796281571064273292584014203083829514895315488163367103608821879041) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (213096467310098977533796281571064273292584014203083829514895315488163367103608821879041 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (213096467310098977533796281571064273292584014203083829514895315488163367103608821879041 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G023082F03AtanP3 * (q11EdgeS003G023082F03AtanDown ^ 2)) = q11EdgeS003G023082F03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G023082F03AtanDown ^ 2) 3 q11EdgeS003G023082F03AtanP3 q11EdgeS003G023082F03AtanP4 q11EdgeS003G023082F03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_ef9ba2fdef08a6a5 : q11EdgeS003G023082F03AtanP5 = N3.frac (814179780099266442116586813466131938632303977899386262848245908505182964113346469767822357715838620666928449) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G023082F03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G023082F03AtanP5_exact : (q11EdgeS003G023082F03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G023082F03AtanP5 := by
  have hBridge1 : q11EdgeS003G023082F03AtanP5 = N3.frac (814179780099266442116586813466131938632303977899386262848245908505182964113346469767822357715838620666928449) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_ef9ba2fdef08a6a5
  have hBridge2 : q11EdgeS003G023082F03AtanP4 = N3.frac (213096467310098977533796281571064273292584014203083829514895315488163367103608821879041) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_d054d16a107c1e61
  have hBridge3 : q11EdgeS003G023082F03AtanDown = N3.frac (61811891167) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (61811891167 : Int) * (61811891167 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3820709889641052621889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G023082F03AtanDown * q11EdgeS003G023082F03AtanDown) = N3.frac (3820709889641052621889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G023082F03AtanDown ^ 2) = (q11EdgeS003G023082F03AtanDown * q11EdgeS003G023082F03AtanDown) := pow_two q11EdgeS003G023082F03AtanDown
  have hBridge10 : (q11EdgeS003G023082F03AtanDown ^ 2) = N3.frac (3820709889641052621889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (213096467310098977533796281571064273292584014203083829514895315488163367103608821879041 : Int) * (3820709889641052621889 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (814179780099266442116586813466131938632303977899386262848245908505182964113346469767822357715838620666928449 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G023082F03AtanP4 * (q11EdgeS003G023082F03AtanDown ^ 2)) = N3.frac (814179780099266442116586813466131938632303977899386262848245908505182964113346469767822357715838620666928449) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (814179780099266442116586813466131938632303977899386262848245908505182964113346469767822357715838620666928449 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (814179780099266442116586813466131938632303977899386262848245908505182964113346469767822357715838620666928449 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G023082F03AtanP4 * (q11EdgeS003G023082F03AtanDown ^ 2)) = q11EdgeS003G023082F03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G023082F03AtanDown ^ 2) 4 q11EdgeS003G023082F03AtanP4 q11EdgeS003G023082F03AtanP5 q11EdgeS003G023082F03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_510849fc94cba3b9 : q11EdgeS003G023082F03AtanP6 = N3.frac (3110744737771044779762333546541479295899332594377663455240292323372359111314059317815675766742724865409985297350671945023814220161) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS003G023082F03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G023082F03AtanP6_exact : (q11EdgeS003G023082F03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G023082F03AtanP6 := by
  have hBridge1 : q11EdgeS003G023082F03AtanP6 = N3.frac (3110744737771044779762333546541479295899332594377663455240292323372359111314059317815675766742724865409985297350671945023814220161) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_510849fc94cba3b9
  have hBridge2 : q11EdgeS003G023082F03AtanP5 = N3.frac (814179780099266442116586813466131938632303977899386262848245908505182964113346469767822357715838620666928449) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_ef9ba2fdef08a6a5
  have hBridge3 : q11EdgeS003G023082F03AtanDown = N3.frac (61811891167) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (61811891167 : Int) * (61811891167 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3820709889641052621889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G023082F03AtanDown * q11EdgeS003G023082F03AtanDown) = N3.frac (3820709889641052621889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G023082F03AtanDown ^ 2) = (q11EdgeS003G023082F03AtanDown * q11EdgeS003G023082F03AtanDown) := pow_two q11EdgeS003G023082F03AtanDown
  have hBridge10 : (q11EdgeS003G023082F03AtanDown ^ 2) = N3.frac (3820709889641052621889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (814179780099266442116586813466131938632303977899386262848245908505182964113346469767822357715838620666928449 : Int) * (3820709889641052621889 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (3110744737771044779762333546541479295899332594377663455240292323372359111314059317815675766742724865409985297350671945023814220161 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G023082F03AtanP5 * (q11EdgeS003G023082F03AtanDown ^ 2)) = N3.frac (3110744737771044779762333546541479295899332594377663455240292323372359111314059317815675766742724865409985297350671945023814220161) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3110744737771044779762333546541479295899332594377663455240292323372359111314059317815675766742724865409985297350671945023814220161 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (3110744737771044779762333546541479295899332594377663455240292323372359111314059317815675766742724865409985297350671945023814220161 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G023082F03AtanP5 * (q11EdgeS003G023082F03AtanDown ^ 2)) = q11EdgeS003G023082F03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G023082F03AtanDown ^ 2) 5 q11EdgeS003G023082F03AtanP5 q11EdgeS003G023082F03AtanP6 q11EdgeS003G023082F03AtanP5_exact hBridge19
def q11EdgeS003G023082F03AtanSeries : QI := ⟨((667907464342393947844399044278535257522714350896542616142270394232624571837372638785839180027141268785305087210191350771043947497122175377867293311944005531021 : Rat) / (3465 * 2 ^ 520)), ((667907464353210909071815895313572064810964438460659901086713479381326540401570377562063083729883303659140517428096394575446303132022838145613548200811445602931 : Rat) / (3465 * 2 ^ 520))⟩
def q11EdgeS003G023082F03AtanShifted : QI := ⟨((667907464342393947844399044278535257522714350896542616142270394232624571837372638785839180027141268785305087210191350771043947497122175377867293311944005531021 : Rat) / (3465 * 2 ^ 520)), ((667907464353210909071815895313572064810964438460659901086713479381326540401570377562063083729883303659140517428096394575446303132022838145613548200811445602931 : Rat) / (3465 * 2 ^ 520))⟩
def q11EdgeS003G023082F03AtanPositive : QI := ⟨((343589491163444810237150557415667964760985494353993136346538422185125229212604467381037779314576791392335319032537012736631838222771781805248284444738435956315092573797588889 : Rat) / (66089630126953125 * 2 ^ 520)), ((343589491163651127400367780788430992218113652985053924571503318738855113392159926946990436471119077891842214157070377869667368025710803215246087638973569804485114060462776423 : Rat) / (66089630126953125 * 2 ^ 520))⟩
def q11EdgeS003G023082F03AtanValue : QI := ⟨((832680964465 : Rat) / 549755813888), ((416340482233 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_cc83b0dc6c21ecb4 : q11EdgeS003G023082F03AtanSeries.lo = N3.frac (667907464342393947844399044278535257522714350896542616142270394232624571837372638785839180027141268785305087210191350771043947497122175377867293311944005531021) (((3465 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G023082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_11d824a68b33e4ae : q11EdgeS003G023082F03AtanSeries.hi = N3.frac (667907464353210909071815895313572064810964438460659901086713479381326540401570377562063083729883303659140517428096394575446303132022838145613548200811445602931) (((3465 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G023082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G023082F03AtanSeries_exact : atser q11EdgeS003G023082F03AtanRatio = q11EdgeS003G023082F03AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G023082F03AtanRatio q11EdgeS003G023082F03AtanDown q11EdgeS003G023082F03AtanUp q11EdgeS003G023082F03AtanH0 q11EdgeS003G023082F03AtanP6 q11EdgeS003G023082F03AtanSeries
    q11EdgeS003G023082F03AtanDown_exact q11EdgeS003G023082F03AtanUp_exact q11EdgeS003G023082F03AtanH0_exact q11EdgeS003G023082F03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G023082F03AtanDown = N3.frac (61811891167) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G023082F03AtanUp = N3.frac (1931621599) (34359738368) := rfl
  have hBridge6 : q11EdgeS003G023082F03AtanH0 = N3.frac (8938087721516565611259733195487245307882259292736612129790764643826326090978718683707572188052893945593987515576479163973893) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_1a69e534876272ae
  have hBridge7 : q11EdgeS003G023082F03AtanP6 = N3.frac (3110744737771044779762333546541479295899332594377663455240292323372359111314059317815675766742724865409985297350671945023814220161) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_510849fc94cba3b9
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (61811891167 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 61811891167 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS003G023082F03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (61811891167 : Int) * (8938087721516565611259733195487245307882259292736612129790764643826326090978718683707572188052893945593987515576479163973893 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (552480105483480957750801458048914742507449618652709862562918822645904386785029099790441948141721538204448775482370047348597421345303131 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G023082F03AtanDown * q11EdgeS003G023082F03AtanH0) = N3.frac (552480105483480957750801458048914742507449618652709862562918822645904386785029099790441948141721538204448775482370047348597421345303131) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (61811891167 : Int) * (3110744737771044779762333546541479295899332594377663455240292323372359111314059317815675766742724865409985297350671945023814220161 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (192281015179421774090552845304775047489313335711607889591066124925557831804585472909804814660460587469746734034909867700132211799818709217887 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS003G023082F03AtanDown * q11EdgeS003G023082F03AtanP6) = N3.frac (192281015179421774090552845304775047489313335711607889591066124925557831804585472909804814660460587469746734034909867700132211799818709217887) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (192281015179421774090552845304775047489313335711607889591066124925557831804585472909804814660460587469746734034909867700132211799818709217887 : Int) * 1 * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (14790847321493982622350218869598080576101025823969837660851240378889063984968113300754216512343122113057441079608451361548631676909131478299 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS003G023082F03AtanDown * q11EdgeS003G023082F03AtanP6) / (13 : Rat)) = N3.frac (14790847321493982622350218869598080576101025823969837660851240378889063984968113300754216512343122113057441079608451361548631676909131478299) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt31 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : ((552480105483480957750801458048914742507449618652709862562918822645904386785029099790441948141721538204448775482370047348597421345303131 : Int) * ((1 * 2 ^ 520 : Nat) : Int) - (14790847321493982622350218869598080576101025823969837660851240378889063984968113300754216512343122113057441079608451361548631676909131478299 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((3465 * 2 ^ 520 : Nat) : Int) : Int) = (667907464342393947844399044278535257522714350896542616142270394232624571837372638785839180027141268785305087210191350771043947497122175377867293311944005531021 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((1 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS003G023082F03AtanDown * q11EdgeS003G023082F03AtanH0) - ((q11EdgeS003G023082F03AtanDown * q11EdgeS003G023082F03AtanP6) / (13 : Rat))) = N3.frac (667907464342393947844399044278535257522714350896542616142270394232624571837372638785839180027141268785305087210191350771043947497122175377867293311944005531021) (((3465 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt36 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt37 : ((552480105483480957750801458048914742507449618652709862562918822645904386785029099790441948141721538204448775482370047348597421345303131 : Int) * ((1 * 2 ^ 520 : Nat) : Int) + (14790847321493982622350218869598080576101025823969837660851240378889063984968113300754216512343122113057441079608451361548631676909131478299 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((3465 * 2 ^ 520 : Nat) : Int) : Int) = (667907464342394050344970982231834830409731117211241008522379354343599561536468464487052595856166443012025517748027594259110629183690110909884814292225150143091 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((1 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS003G023082F03AtanDown * q11EdgeS003G023082F03AtanH0) + ((q11EdgeS003G023082F03AtanDown * q11EdgeS003G023082F03AtanP6) / (13 : Rat))) = N3.frac (667907464342394050344970982231834830409731117211241008522379354343599561536468464487052595856166443012025517748027594259110629183690110909884814292225150143091) (((3465 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1931621599 : Int) * 1099511627776 - (61811891167 : Int) * 34359738368) * (1099511627776 : Int) = (1 : Int) * 34359738368 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS003G023082F03AtanUp - q11EdgeS003G023082F03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt47 : ((667907464342394050344970982231834830409731117211241008522379354343599561536468464487052595856166443012025517748027594259110629183690110909884814292225150143091 : Int) * 1099511627776 + (1 : Int) * ((3465 * 2 ^ 520 : Nat) : Int)) * (((3465 * 2 ^ 520 : Nat) : Int) : Int) = (667907464353210909071815895313572064810964438460659901086713479381326540401570377562063083729883303659140517428096394575446303132022838145613548200811445602931 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS003G023082F03AtanDown * q11EdgeS003G023082F03AtanH0) + ((q11EdgeS003G023082F03AtanDown * q11EdgeS003G023082F03AtanP6) / (13 : Rat))) + (q11EdgeS003G023082F03AtanUp - q11EdgeS003G023082F03AtanDown)) = N3.frac (667907464353210909071815895313572064810964438460659901086713479381326540401570377562063083729883303659140517428096394575446303132022838145613548200811445602931) (((3465 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS003G023082F03AtanSeries.lo = N3.frac (667907464342393947844399044278535257522714350896542616142270394232624571837372638785839180027141268785305087210191350771043947497122175377867293311944005531021) (((3465 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cc83b0dc6c21ecb4
  have hBridge52 : q11EdgeS003G023082F03AtanSeries.hi = N3.frac (667907464353210909071815895313572064810964438460659901086713479381326540401570377562063083729883303659140517428096394575446303132022838145613548200811445602931) (((3465 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_11d824a68b33e4ae
  have hInt53 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt54 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt55 : (667907464342393947844399044278535257522714350896542616142270394232624571837372638785839180027141268785305087210191350771043947497122175377867293311944005531021 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) = (667907464342393947844399044278535257522714350896542616142270394232624571837372638785839180027141268785305087210191350771043947497122175377867293311944005531021 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS003G023082F03AtanDown * q11EdgeS003G023082F03AtanH0) - ((q11EdgeS003G023082F03AtanDown * q11EdgeS003G023082F03AtanP6) / (13 : Rat))) = q11EdgeS003G023082F03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt58 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt59 : (667907464353210909071815895313572064810964438460659901086713479381326540401570377562063083729883303659140517428096394575446303132022838145613548200811445602931 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) = (667907464353210909071815895313572064810964438460659901086713479381326540401570377562063083729883303659140517428096394575446303132022838145613548200811445602931 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS003G023082F03AtanDown * q11EdgeS003G023082F03AtanH0) + ((q11EdgeS003G023082F03AtanDown * q11EdgeS003G023082F03AtanP6) / (13 : Rat))) + (q11EdgeS003G023082F03AtanUp - q11EdgeS003G023082F03AtanDown)) = q11EdgeS003G023082F03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_7353325bf1abaac0 : q11EdgeS003G023082F03AtanShifted.lo = N3.frac (667907464342393947844399044278535257522714350896542616142270394232624571837372638785839180027141268785305087210191350771043947497122175377867293311944005531021) (((3465 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G023082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d842911be857ca7d : q11EdgeS003G023082F03AtanShifted.hi = N3.frac (667907464353210909071815895313572064810964438460659901086713479381326540401570377562063083729883303659140517428096394575446303132022838145613548200811445602931) (((3465 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G023082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G023082F03AtanShifted_exact : atanS q11EdgeS003G023082F03AtanReduced = q11EdgeS003G023082F03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G023082F03AtanReduced q11EdgeS003G023082F03AtanRatio q11EdgeS003G023082F03AtanIndex q11EdgeS003G023082F03AtanSeries q11EdgeS003G023082F03AtanShifted
    q11EdgeS003G023082F03AtanIndex_exact q11EdgeS003G023082F03AtanRatio_exact q11EdgeS003G023082F03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G023082F03AtanSeries.lo = N3.frac (667907464342393947844399044278535257522714350896542616142270394232624571837372638785839180027141268785305087210191350771043947497122175377867293311944005531021) (((3465 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cc83b0dc6c21ecb4
  have hBridge5 : q11EdgeS003G023082F03AtanSeries.hi = N3.frac (667907464353210909071815895313572064810964438460659901086713479381326540401570377562063083729883303659140517428096394575446303132022838145613548200811445602931) (((3465 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_11d824a68b33e4ae
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt8 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt9 : ((0 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) + (667907464342393947844399044278535257522714350896542616142270394232624571837372638785839180027141268785305087210191350771043947497122175377867293311944005531021 : Int) * 1) * (((3465 * 2 ^ 520 : Nat) : Int) : Int) = (667907464342393947844399044278535257522714350896542616142270394232624571837372638785839180027141268785305087210191350771043947497122175377867293311944005531021 : Int) * 1 * ((3465 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS003G023082F03AtanSeries.lo) = N3.frac (667907464342393947844399044278535257522714350896542616142270394232624571837372638785839180027141268785305087210191350771043947497122175377867293311944005531021) (((3465 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt13 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : ((0 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) + (667907464353210909071815895313572064810964438460659901086713479381326540401570377562063083729883303659140517428096394575446303132022838145613548200811445602931 : Int) * 1) * (((3465 * 2 ^ 520 : Nat) : Int) : Int) = (667907464353210909071815895313572064810964438460659901086713479381326540401570377562063083729883303659140517428096394575446303132022838145613548200811445602931 : Int) * 1 * ((3465 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS003G023082F03AtanSeries.hi) = N3.frac (667907464353210909071815895313572064810964438460659901086713479381326540401570377562063083729883303659140517428096394575446303132022838145613548200811445602931) (((3465 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS003G023082F03AtanShifted.lo = N3.frac (667907464342393947844399044278535257522714350896542616142270394232624571837372638785839180027141268785305087210191350771043947497122175377867293311944005531021) (((3465 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7353325bf1abaac0
  have hBridge17 : q11EdgeS003G023082F03AtanShifted.hi = N3.frac (667907464353210909071815895313572064810964438460659901086713479381326540401570377562063083729883303659140517428096394575446303132022838145613548200811445602931) (((3465 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d842911be857ca7d
  have hInt18 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt19 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt20 : (667907464342393947844399044278535257522714350896542616142270394232624571837372638785839180027141268785305087210191350771043947497122175377867293311944005531021 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) = (667907464342393947844399044278535257522714350896542616142270394232624571837372638785839180027141268785305087210191350771043947497122175377867293311944005531021 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS003G023082F03AtanSeries.lo) = q11EdgeS003G023082F03AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt24 : (667907464353210909071815895313572064810964438460659901086713479381326540401570377562063083729883303659140517428096394575446303132022838145613548200811445602931 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) = (667907464353210909071815895313572064810964438460659901086713479381326540401570377562063083729883303659140517428096394575446303132022838145613548200811445602931 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS003G023082F03AtanSeries.hi) = q11EdgeS003G023082F03AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS003G023082F03AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_de7616b0d3f42ad1 : q11EdgeS003G023082F03AtanPositive.lo = N3.frac (343589491163444810237150557415667964760985494353993136346538422185125229212604467381037779314576791392335319032537012736631838222771781805248284444738435956315092573797588889) (((66089630126953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G023082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_38533679add9e658 : q11EdgeS003G023082F03AtanPositive.hi = N3.frac (343589491163651127400367780788430992218113652985053924571503318738855113392159926946990436471119077891842214157070377869667368025710803215246087638973569804485114060462776423) (((66089630126953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G023082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G023082F03AtanPositive_exact : atanP q11EdgeS003G023082F03AtanMagnitude = q11EdgeS003G023082F03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G023082F03AtanMagnitude q11EdgeS003G023082F03AtanReduced q11EdgeS003G023082F03AtanShifted q11EdgeS003G023082F03AtanPositive
    q11EdgeS003G023082F03AtanReduced_exact q11EdgeS003G023082F03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G023082F03AtanMagnitude = N3.frac (29892790620820976461869) (1680500573050000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1680500573050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1680500573049999999999 rfl
  have hInt7 : (1 : Int) * 1680500573050000000000 < (29892790620820976461869 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 28212290047770976461868 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G023082F03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G023082F03AtanShifted.lo = N3.frac (667907464342393947844399044278535257522714350896542616142270394232624571837372638785839180027141268785305087210191350771043947497122175377867293311944005531021) (((3465 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7353325bf1abaac0
  have hBridge24 : q11EdgeS003G023082F03AtanShifted.hi = N3.frac (667907464353210909071815895313572064810964438460659901086713479381326540401570377562063083729883303659140517428096394575446303132022838145613548200811445602931) (((3465 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d842911be857ca7d
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (((66089630126953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt33 : ((157079632679489661923 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) - (667907464353210909071815895313572064810964438460659901086713479381326540401570377562063083729883303659140517428096394575446303132022838145613548200811445602931 : Int) * 100000000000000000000) * (((66089630126953125 * 2 ^ 520 : Nat) : Int) : Int) = (343589491163444810237150557415667964760985494353993136346538422185125229212604467381037779314576791392335319032537012736631838222771781805248284444738435956315092573797588889 : Int) * 100000000000000000000 * ((3465 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G023082F03AtanShifted.hi) = N3.frac (343589491163444810237150557415667964760985494353993136346538422185125229212604467381037779314576791392335319032537012736631838222771781805248284444738435956315092573797588889) (((66089630126953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt42 : (((66089630126953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt43 : ((314159265358979323847 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) - (667907464342393947844399044278535257522714350896542616142270394232624571837372638785839180027141268785305087210191350771043947497122175377867293311944005531021 : Int) * 200000000000000000000) * (((66089630126953125 * 2 ^ 520 : Nat) : Int) : Int) = (343589491163651127400367780788430992218113652985053924571503318738855113392159926946990436471119077891842214157070377869667368025710803215246087638973569804485114060462776423 : Int) * 200000000000000000000 * ((3465 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G023082F03AtanShifted.lo) = N3.frac (343589491163651127400367780788430992218113652985053924571503318738855113392159926946990436471119077891842214157070377869667368025710803215246087638973569804485114060462776423) (((66089630126953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G023082F03AtanPositive.lo = N3.frac (343589491163444810237150557415667964760985494353993136346538422185125229212604467381037779314576791392335319032537012736631838222771781805248284444738435956315092573797588889) (((66089630126953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_de7616b0d3f42ad1
  have hBridge46 : q11EdgeS003G023082F03AtanPositive.hi = N3.frac (343589491163651127400367780788430992218113652985053924571503318738855113392159926946990436471119077891842214157070377869667368025710803215246087638973569804485114060462776423) (((66089630126953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_38533679add9e658
  have hInt47 : (((66089630126953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt48 : (((66089630126953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt49 : (343589491163444810237150557415667964760985494353993136346538422185125229212604467381037779314576791392335319032537012736631838222771781805248284444738435956315092573797588889 : Int) * ((66089630126953125 * 2 ^ 520 : Nat) : Int) = (343589491163444810237150557415667964760985494353993136346538422185125229212604467381037779314576791392335319032537012736631838222771781805248284444738435956315092573797588889 : Int) * ((66089630126953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G023082F03AtanShifted.hi) = q11EdgeS003G023082F03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((66089630126953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt52 : (((66089630126953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt53 : (343589491163651127400367780788430992218113652985053924571503318738855113392159926946990436471119077891842214157070377869667368025710803215246087638973569804485114060462776423 : Int) * ((66089630126953125 * 2 ^ 520 : Nat) : Int) = (343589491163651127400367780788430992218113652985053924571503318738855113392159926946990436471119077891842214157070377869667368025710803215246087638973569804485114060462776423 : Int) * ((66089630126953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G023082F03AtanShifted.lo) = q11EdgeS003G023082F03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G023082F03AtanValue_exact : atanI q11EdgeS003G023082F03AtanArgument = q11EdgeS003G023082F03AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G023082F03AtanArgument q11EdgeS003G023082F03AtanMagnitude q11EdgeS003G023082F03AtanPositive q11EdgeS003G023082F03AtanValue
    q11EdgeS003G023082F03AtanMagnitude_exact q11EdgeS003G023082F03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G023082F03AtanArgument = N3.frac (29892790620820976461869) (1680500573050000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1680500573050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1680500573049999999999 rfl
  have hInt7 : (0 : Int) * 1680500573050000000000 ≤ (29892790620820976461869 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29892790620820976461869 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G023082F03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G023082F03AtanPositive.lo = N3.frac (343589491163444810237150557415667964760985494353993136346538422185125229212604467381037779314576791392335319032537012736631838222771781805248284444738435956315092573797588889) (((66089630126953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_de7616b0d3f42ad1
  have hBridge10 : q11EdgeS003G023082F03AtanPositive.hi = N3.frac (343589491163651127400367780788430992218113652985053924571503318738855113392159926946990436471119077891842214157070377869667368025710803215246087638973569804485114060462776423) (((66089630126953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_38533679add9e658
  have hInt11 : 0 < ((66089630126953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 66089630126953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt12 : (1665361928930 : Int) * ((66089630126953125 * 2 ^ 520 : Nat) : Int) ≤ (343589491163444810237150557415667964760985494353993136346538422185125229212604467381037779314576791392335319032537012736631838222771781805248284444738435956315092573797588889 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 173368288506705751165530673001827640021567469677876788792485954645251516236420416738736709351711536721258136718719751517499874209273408583290310261530438572316365288441380864 rfl
  have hInt13 : (343589491163444810237150557415667964760985494353993136346538422185125229212604467381037779314576791392335319032537012736631838222771781805248284444738435956315092573797588889 : Int) * 1099511627776 < ((1665361928930 : Int)+1) * ((66089630126953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 53477680620496880426383372988324981227045824112907601118706137163810555854423529914673908046473621369298310491320161403438881669356449155305356700413318227683634711558619135 rfl
  have hBridge14 : (rdn q11EdgeS003G023082F03AtanPositive.lo) = N3.frac (1665361928930) 1099511627776 := root129_rdn_cert (1665361928930 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((66089630126953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 66089630126953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt16 : ((1665361928932 : Int)-1) * ((66089630126953125 * 2 ^ 520 : Nat) : Int) < (343589491163651127400367780788430992218113652985053924571503318738855113392159926946990436471119077891842214157070377869667368025710803215246087638973569804485114060462776423 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 173370439346599063239285769108438769456145270723859489132291461315163051573932968427591168803301658342100219355538004268605057705842821522258959990241845380452188709084725247 rfl
  have hInt17 : (343589491163651127400367780788430992218113652985053924571503318738855113392159926946990436471119077891842214157070377869667368025710803215246087638973569804485114060462776423 : Int) * 1099511627776 ≤ (1665361928932 : Int) * ((66089630126953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 53475529780603568352628276881713851792468023066924900778900630493899020516910978225819448594883499748456227854501908652333698172787036216336706971701911419547811290915274752 rfl
  have hBridge18 : (rup q11EdgeS003G023082F03AtanPositive.hi) = N3.frac (1665361928932) 1099511627776 := root129_rup_cert (1665361928932 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G023082F03AtanValue.lo = N3.frac (832680964465) (549755813888) := rfl
  have hBridge20 : q11EdgeS003G023082F03AtanValue.hi = N3.frac (416340482233) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1665361928930 : Int) * 549755813888 = (832680964465 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G023082F03AtanPositive.lo) = q11EdgeS003G023082F03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1665361928932 : Int) * 274877906944 = (416340482233 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G023082F03AtanPositive.hi) = q11EdgeS003G023082F03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G023082F03 : EV := ⟨⟨((5492776015721 : Rat) / 1099511627776), ((2746388007863 : Rat) / 549755813888)⟩, ⟨((3888851337455 : Rat) / 2199023255552), ((243053208591 : Rat) / 137438953472)⟩, ⟨((832680964465 : Rat) / 549755813888), ((416340482233 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS003G023082F03AtU_exact : edge q11EdgeS003G023082F03U q11EdgeS003G023082Y = q11EdgeS003G023082F03 := by
  refine q11Edge082_exact q11EdgeS003G023082F03U q11EdgeS003G023082Y q11EdgeS003G023082F03LogArgument q11EdgeS003G023082F03AtanArgument q11EdgeS003G023082F03LogValue q11EdgeS003G023082F03AtanValue q11EdgeS003G023082F03
    q11EdgeS003G023082F03LogArgument_exact q11EdgeS003G023082F03AtanArgument_exact q11EdgeS003G023082F03LogValue_exact q11EdgeS003G023082F03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G023082F03U = N3.frac (29892790620820976461869) (5107705122938974405000) := rfl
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
  have hInt18 : (0 : Int) * 5107705122938974405000 ≤ (29892790620820976461869 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29892790620820976461869 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G023082F03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1021541024587794881 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1021541024587794880 rfl
  have hInt22 : (0 : Int) * 1021541024587794881 ≤ (336100114610000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 336100114610000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G023082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G023082F03LogValue.lo = N3.frac (3888851337455) (1099511627776) := rfl
  have hBridge25 : q11EdgeS003G023082F03LogValue.hi = N3.frac (243053208591) (68719476736) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (3888851337455 : Int) * (2199023255552 : Int) = (3888851337455 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G023082F03LogValue.lo) = N3.frac (3888851337455) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (243053208591 : Int) * (137438953472 : Int) = (243053208591 : Int) * 2 * 68719476736 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G023082F03LogValue.hi) = N3.frac (243053208591) (137438953472) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G023082F03AtanValue.lo = N3.frac (832680964465) (549755813888) := rfl
  have hBridge37 : q11EdgeS003G023082F03AtanValue.hi = N3.frac (416340482233) (274877906944) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((3888851337455 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1689828081903 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G023082F03LogValue.lo) - (1 : Rat)) = N3.frac (1689828081903) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5107705122938974405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (11231962347844891890307102146560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (29892790620820976461869 : Int) * (1689828081903 : Int) * (11231962347844891890307102146560000 : Int) = (50513677037509899229707603688456707 : Int) * 5107705122938974405000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS003G023082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G023082F03LogValue.lo) - (1 : Rat))) = N3.frac (50513677037509899229707603688456707) (11231962347844891890307102146560000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1021541024587794881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4387485292126910894651211776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (336100114610000000 : Int) * (832680964465 : Int) * (4387485292126910894651211776 : Int) = (2186438809298842479169140625 : Int) * 1021541024587794881 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS003G023082Y * q11EdgeS003G023082F03AtanValue.lo) = N3.frac (2186438809298842479169140625) (4387485292126910894651211776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (11231962347844891890307102146560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4387485292126910894651211776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (11231962347844891890307102146560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((50513677037509899229707603688456707 : Int) * 4387485292126910894651211776 + (2186438809298842479169140625 : Int) * 11231962347844891890307102146560000) * (11231962347844891890307102146560000 : Int) = (56110960389314935976380603688456707 : Int) * 11231962347844891890307102146560000 * 4387485292126910894651211776 := rfl
  have hBridge57 : ((q11EdgeS003G023082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G023082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS003G023082Y * q11EdgeS003G023082F03AtanValue.lo)) = N3.frac (56110960389314935976380603688456707) (11231962347844891890307102146560000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((243053208591 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (105614255119 : Int) * 137438953472 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G023082F03LogValue.hi) - (1 : Rat)) = N3.frac (105614255119) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5107705122938974405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (701997646740305743144193884160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (29892790620820976461869 : Int) * (105614255119 : Int) * (701997646740305743144193884160000 : Int) = (3157104814846237001270526541557411 : Int) * 5107705122938974405000 * 137438953472 := rfl
  have hBridge67 : (q11EdgeS003G023082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G023082F03LogValue.hi) - (1 : Rat))) = N3.frac (3157104814846237001270526541557411) (701997646740305743144193884160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1021541024587794881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2193742646063455447325605888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (336100114610000000 : Int) * (416340482233 : Int) * (2193742646063455447325605888 : Int) = (1093219404650734130657265625 : Int) * 1021541024587794881 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS003G023082Y * q11EdgeS003G023082F03AtanValue.hi) = N3.frac (1093219404650734130657265625) (2193742646063455447325605888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (701997646740305743144193884160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2193742646063455447325605888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (701997646740305743144193884160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((3157104814846237001270526541557411 : Int) * 2193742646063455447325605888 + (1093219404650734130657265625 : Int) * 701997646740305743144193884160000) * (701997646740305743144193884160000 : Int) = (3506935024334471923080851541557411 : Int) * 701997646740305743144193884160000 * 2193742646063455447325605888 := rfl
  have hBridge77 : ((q11EdgeS003G023082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G023082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS003G023082Y * q11EdgeS003G023082F03AtanValue.hi)) = N3.frac (3506935024334471923080851541557411) (701997646740305743144193884160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (11231962347844891890307102146560000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (5492776015721 : Int) * 11231962347844891890307102146560000 ≤ (56110960389314935976380603688456707 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6569964756432742717380088804933632 rfl
  have hInt80 : (56110960389314935976380603688456707 : Int) * 1099511627776 < ((5492776015721 : Int)+1) * 11231962347844891890307102146560000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4661997591412149172927013341626367 rfl
  have hBridge81 : (rdn ((q11EdgeS003G023082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G023082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS003G023082Y * q11EdgeS003G023082F03AtanValue.lo))) = N3.frac (5492776015721) 1099511627776 := root129_rdn_cert (5492776015721 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (701997646740305743144193884160000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((5492776015726 : Int)-1) * 701997646740305743144193884160000 < (3506935024334471923080851541557411 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 118781620095626110710890350247935 rfl
  have hInt84 : (3506935024334471923080851541557411 : Int) * 1099511627776 ≤ (5492776015726 : Int) * 701997646740305743144193884160000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 583216026644679632433303533912064 rfl
  have hBridge85 : (rup ((q11EdgeS003G023082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G023082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS003G023082Y * q11EdgeS003G023082F03AtanValue.hi))) = N3.frac (5492776015726) 1099511627776 := root129_rup_cert (5492776015726 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G023082F03.g.lo = N3.frac (5492776015721) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (5492776015721 : Int) * 1099511627776 = (5492776015721 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G023082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G023082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS003G023082Y * q11EdgeS003G023082F03AtanValue.lo))) = q11EdgeS003G023082F03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G023082F03.g.hi = N3.frac (2746388007863) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (5492776015726 : Int) * 549755813888 = (2746388007863 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G023082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G023082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS003G023082Y * q11EdgeS003G023082F03AtanValue.hi))) = q11EdgeS003G023082F03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G023082F03.l.lo = N3.frac (3888851337455) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (3888851337455 : Int) * 2199023255552 = (3888851337455 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G023082F03LogValue.lo) = q11EdgeS003G023082F03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G023082F03.l.hi = N3.frac (243053208591) (137438953472) := rfl
  have hInt102 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (243053208591 : Int) * 137438953472 = (243053208591 : Int) * 137438953472 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G023082F03LogValue.hi) = q11EdgeS003G023082F03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G023082F03.a.lo = N3.frac (832680964465) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (832680964465 : Int) * 549755813888 = (832680964465 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS003G023082F03AtanValue.lo = q11EdgeS003G023082F03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G023082F03.a.hi = N3.frac (416340482233) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (416340482233 : Int) * 274877906944 = (416340482233 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS003G023082F03AtanValue.hi = q11EdgeS003G023082F03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G023082F03_exact : edge (q11EdgeS003G023082X + frequencyEdge 3) q11EdgeS003G023082Y = q11EdgeS003G023082F03 := by
  rw [q11EdgeS003G023082F03U_exact]
  exact q11EdgeS003G023082F03AtU_exact

end Li2Lean.P0.Q11Data
end
