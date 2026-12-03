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
def q11EdgeS003G023082F01U : Rat := ((19677380374943027651869 : Rat) / 5107705122938974405000)
def q11EdgeS003G023082F01LogArgument : Rat := ((390023380596214385881244531190201559859193161 : Rat) / 26088651622897043640572477753245104025000000)
def q11EdgeS003G023082F01AtanArgument : Rat := ((19677380374943027651869 : Rat) / 1680500573050000000000)
theorem q11EdgeS003G023082F01U_exact : q11EdgeS003G023082X + frequencyEdge 1 = q11EdgeS003G023082F01U := by
  have hBridge1 : q11EdgeS003G023082X = N3.frac (12015822690534566044369) (5107705122938974405000) := rfl
  have hBridge2 : frequencyEdge 1 = N3.frac (3) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5107705122938974405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5107705122938974405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12015822690534566044369 : Int) * 2 + (3 : Int) * 5107705122938974405000) * (5107705122938974405000 : Int) = (19677380374943027651869 : Int) * 5107705122938974405000 * 2 := rfl
  have hBridge7 : (q11EdgeS003G023082X + frequencyEdge 1) = N3.frac (19677380374943027651869) (5107705122938974405000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G023082F01U = N3.frac (19677380374943027651869) (5107705122938974405000) := rfl
  have hInt9 : (5107705122938974405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5107705122938974405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (19677380374943027651869 : Int) * 5107705122938974405000 = (19677380374943027651869 : Int) * 5107705122938974405000 := rfl
  have hBridge12 : (q11EdgeS003G023082X + frequencyEdge 1) = q11EdgeS003G023082F01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G023082F01LogArgument_exact : q11EdgeS003G023082F01U ^ 2 + q11EdgeS003G023082Y ^ 2 = q11EdgeS003G023082F01LogArgument := by
  have hBridge1 : q11EdgeS003G023082F01U = N3.frac (19677380374943027651869) (5107705122938974405000) := rfl
  have hInt2 : (5107705122938974405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5107705122938974405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (26088651622897043640572477753245104025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (19677380374943027651869 : Int) * (19677380374943027651869 : Int) * (26088651622897043640572477753245104025000000 : Int) = (387199298420193007494942031190201559859193161 : Int) * 5107705122938974405000 * 5107705122938974405000 := rfl
  have hBridge6 : (q11EdgeS003G023082F01U * q11EdgeS003G023082F01U) = N3.frac (387199298420193007494942031190201559859193161) (26088651622897043640572477753245104025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G023082F01U ^ 2) = (q11EdgeS003G023082F01U * q11EdgeS003G023082F01U) := pow_two q11EdgeS003G023082F01U
  have hBridge8 : (q11EdgeS003G023082F01U ^ 2) = N3.frac (387199298420193007494942031190201559859193161) (26088651622897043640572477753245104025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((387199298420193007494942031190201559859193161 : Int) * 1043546064915881745622899110129804161 + (112963287040855135452100000000000000 : Int) * 26088651622897043640572477753245104025000000) * (26088651622897043640572477753245104025000000 : Int) = (390023380596214385881244531190201559859193161 : Int) * 26088651622897043640572477753245104025000000 * 1043546064915881745622899110129804161 := rfl
  have hBridge21 : ((q11EdgeS003G023082F01U ^ 2) + (q11EdgeS003G023082Y ^ 2)) = N3.frac (390023380596214385881244531190201559859193161) (26088651622897043640572477753245104025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G023082F01LogArgument = N3.frac (390023380596214385881244531190201559859193161) (26088651622897043640572477753245104025000000) := rfl
  have hInt23 : (26088651622897043640572477753245104025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (26088651622897043640572477753245104025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (390023380596214385881244531190201559859193161 : Int) * 26088651622897043640572477753245104025000000 = (390023380596214385881244531190201559859193161 : Int) * 26088651622897043640572477753245104025000000 := rfl
  have hBridge26 : ((q11EdgeS003G023082F01U ^ 2) + (q11EdgeS003G023082Y ^ 2)) = q11EdgeS003G023082F01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G023082F01AtanArgument_exact : q11EdgeS003G023082F01U / q11EdgeS003G023082Y = q11EdgeS003G023082F01AtanArgument := by
  have hBridge1 : q11EdgeS003G023082F01U = N3.frac (19677380374943027651869) (5107705122938974405000) := rfl
  have hBridge2 : q11EdgeS003G023082Y = N3.frac (336100114610000000) (1021541024587794881) := rfl
  have hInt3 : (5107705122938974405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1021541024587794881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1680500573050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (336100114610000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (19677380374943027651869 : Int) * 1021541024587794881 * (1680500573050000000000 : Int) = (19677380374943027651869 : Int) * 5107705122938974405000 * (336100114610000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G023082F01U / q11EdgeS003G023082Y) = N3.frac (19677380374943027651869) (1680500573050000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G023082F01AtanArgument = N3.frac (19677380374943027651869) (1680500573050000000000) := rfl
  have hInt10 : (1680500573050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1680500573050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (19677380374943027651869 : Int) * 1680500573050000000000 = (19677380374943027651869 : Int) * 1680500573050000000000 := rfl
  have hBridge13 : (q11EdgeS003G023082F01U / q11EdgeS003G023082Y) = q11EdgeS003G023082F01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G023082F01LogK : Int := 4
def q11EdgeS003G023082F01LogDown : Rat := ((1027351011343 : Rat) / 1099511627776)
def q11EdgeS003G023082F01LogUp : Rat := ((64209438209 : Rat) / 68719476736)
def q11EdgeS003G023082F01LogY : Rat := ((-72160616433 : Rat) / 2126862639119)
theorem q11EdgeS003G023082F01LogK_exact : logRed q11EdgeS003G023082F01LogArgument = q11EdgeS003G023082F01LogK := by
  have hBridge1 : q11EdgeS003G023082F01LogArgument = N3.frac (390023380596214385881244531190201559859193161) (26088651622897043640572477753245104025000000) := rfl
  have hInt2 : (26088651622897043640572477753245104025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-9398911164461555045095881800846080399143559 : Int) * 390023380596214385881244531190201559859193161 + (140513015362950570499483268694499962206818926 : Int) * 26088651622897043640572477753245104025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G023082F01LogArgument.num = (390023380596214385881244531190201559859193161 : Int) ∧ q11EdgeS003G023082F01LogArgument.den = (26088651622897043640572477753245104025000000 : Nat) := N3.canonical hInt2 (-9398911164461555045095881800846080399143559) (140513015362950570499483268694499962206818926) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 148 ≤ 390023380596214385881244531190201559859193161 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (390023380596214385881244531190201559859193161 : Nat) < 2 ^ (148 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 390023380596214385881244531190201559859193161 = 148 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 26088651622897043640572477753245104025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (26088651622897043640572477753245104025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 26088651622897043640572477753245104025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt12 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt13 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge14 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (4 : Int) = (16 : Rat) := hBridge14
  have hBridge16 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge15.trans hBridge11
  have hInt17 : (26088651622897043640572477753245104025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (417418425966352698249159644051921664400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (390023380596214385881244531190201559859193161 : Int) * 1 * (417418425966352698249159644051921664400000000 : Int) = (390023380596214385881244531190201559859193161 : Int) * 26088651622897043640572477753245104025000000 * (16 : Int) := rfl
  have hBridge22 : (q11EdgeS003G023082F01LogArgument / pow2z (4 : Int)) = N3.frac (390023380596214385881244531190201559859193161) (417418425966352698249159644051921664400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (417418425966352698249159644051921664400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 417418425966352698249159644051921664399999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (390023380596214385881244531190201559859193161 : Int) * 3 ≤ (4 : Int) * 417418425966352698249159644051921664400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 499603562076767635352904982637081978022420517 rfl
  have hBridge42 : (q11EdgeS003G023082F01LogArgument / pow2z (4 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (417418425966352698249159644051921664400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 417418425966352698249159644051921664399999999 rfl
  have hInt45 : (2 : Int) * 417418425966352698249159644051921664400000000 ≤ (390023380596214385881244531190201559859193161 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 335233289855937761145414305466761350777579483 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G023082F01LogArgument / pow2z (4 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (148 : Int) - 144 = 4 := rfl
  have he : (Nat.log2 q11EdgeS003G023082F01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G023082F01LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 390023380596214385881244531190201559859193161 : Int) - (Nat.log2 26088651622897043640572477753245104025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G023082F01LogArgument (4) he hBridge42 hBridge46
theorem q11EdgeS003G023082F01LogDown_exact : rdn (q11EdgeS003G023082F01LogArgument / pow2z q11EdgeS003G023082F01LogK) = q11EdgeS003G023082F01LogDown := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G023082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS003G023082F01LogK]
  have hBridge8 : pow2z q11EdgeS003G023082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G023082F01LogArgument = N3.frac (390023380596214385881244531190201559859193161) (26088651622897043640572477753245104025000000) := rfl
  have hInt10 : (26088651622897043640572477753245104025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (417418425966352698249159644051921664400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (390023380596214385881244531190201559859193161 : Int) * 1 * (417418425966352698249159644051921664400000000 : Int) = (390023380596214385881244531190201559859193161 : Int) * 26088651622897043640572477753245104025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS003G023082F01LogArgument / pow2z q11EdgeS003G023082F01LogK) = N3.frac (390023380596214385881244531190201559859193161) (417418425966352698249159644051921664400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (417418425966352698249159644051921664400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1027351011343 : Int) * 417418425966352698249159644051921664400000000 ≤ (390023380596214385881244531190201559859193161 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 306436168444301001032903418363934519916839936 rfl
  have hInt18 : (390023380596214385881244531190201559859193161 : Int) * 1099511627776 < ((1027351011343 : Int)+1) * 417418425966352698249159644051921664400000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 110982257522051697216256225687987144483160063 rfl
  have hBridge19 : (rdn (q11EdgeS003G023082F01LogArgument / pow2z q11EdgeS003G023082F01LogK)) = N3.frac (1027351011343) 1099511627776 := root129_rdn_cert (1027351011343 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G023082F01LogDown = N3.frac (1027351011343) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1027351011343 : Int) * 1099511627776 = (1027351011343 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G023082F01LogArgument / pow2z q11EdgeS003G023082F01LogK)) = q11EdgeS003G023082F01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G023082F01LogUp_exact : rup (q11EdgeS003G023082F01LogArgument / pow2z q11EdgeS003G023082F01LogK) = q11EdgeS003G023082F01LogUp := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G023082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS003G023082F01LogK]
  have hBridge8 : pow2z q11EdgeS003G023082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G023082F01LogArgument = N3.frac (390023380596214385881244531190201559859193161) (26088651622897043640572477753245104025000000) := rfl
  have hInt10 : (26088651622897043640572477753245104025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (417418425966352698249159644051921664400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (390023380596214385881244531190201559859193161 : Int) * 1 * (417418425966352698249159644051921664400000000 : Int) = (390023380596214385881244531190201559859193161 : Int) * 26088651622897043640572477753245104025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS003G023082F01LogArgument / pow2z q11EdgeS003G023082F01LogK) = N3.frac (390023380596214385881244531190201559859193161) (417418425966352698249159644051921664400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (417418425966352698249159644051921664400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1027351011344 : Int)-1) * 417418425966352698249159644051921664400000000 < (390023380596214385881244531190201559859193161 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 306436168444301001032903418363934519916839935 rfl
  have hInt18 : (390023380596214385881244531190201559859193161 : Int) * 1099511627776 ≤ (1027351011344 : Int) * 417418425966352698249159644051921664400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 110982257522051697216256225687987144483160064 rfl
  have hBridge19 : (rup (q11EdgeS003G023082F01LogArgument / pow2z q11EdgeS003G023082F01LogK)) = N3.frac (1027351011344) 1099511627776 := root129_rup_cert (1027351011344 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G023082F01LogUp = N3.frac (64209438209) (68719476736) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1027351011344 : Int) * 68719476736 = (64209438209 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G023082F01LogArgument / pow2z q11EdgeS003G023082F01LogK)) = q11EdgeS003G023082F01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G023082F01LogY_exact : logCoordinate q11EdgeS003G023082F01LogDown = q11EdgeS003G023082F01LogY := by
  have hBridge1 : q11EdgeS003G023082F01LogDown = N3.frac (1027351011343) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1027351011343 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-72160616433 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS003G023082F01LogDown - (1 : Rat)) = N3.frac (-72160616433) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1027351011343 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2126862639119 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS003G023082F01LogDown + (1 : Rat)) = N3.frac (2126862639119) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2126862639119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2126862639119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-72160616433 : Int) * 1099511627776 * (2126862639119 : Int) = (-72160616433 : Int) * 1099511627776 * (2126862639119 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G023082F01LogDown - (1 : Rat)) / (q11EdgeS003G023082F01LogDown + (1 : Rat))) = N3.frac (-72160616433) (2126862639119) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G023082F01LogDown = ((q11EdgeS003G023082F01LogDown - (1 : Rat)) / (q11EdgeS003G023082F01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G023082F01LogDown = N3.frac (-72160616433) (2126862639119) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G023082F01LogY = N3.frac (-72160616433) (2126862639119) := rfl
  have hInt23 : (2126862639119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2126862639119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-72160616433 : Int) * 2126862639119 = (-72160616433 : Int) * 2126862639119 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G023082F01LogDown = q11EdgeS003G023082F01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G023082F01LogH0 : Rat := ((729494259882795774093482389462080157952582692931543653645641573712715987281401503356638003835199362233939505341599950830110092 : Rat) / 729214261461919756382162918876769304800182198477792285668853066659816283500375785159852482292405426921014421911739855974268385)
def q11EdgeS003G023082F01LogH1 : Rat := ((161315599970267681858063748177654379786896435537962013506229009606391358183840811466181671331973331489 : Rat) / 483612506650144397594591936003157854781784963096012718806292456233034222970088775697968398926491588355)
def q11EdgeS003G023082F01LogH2 : Rat := ((7133203973932600115640146187168749542815880628244884044793954412624874889312 : Rat) / 35636692037925573617751373765517732923833486992758178852164008864848902193185)
def q11EdgeS003G023082F01LogH3 : Rat := ((225288735926834584518146047849101767346268005860215 : Rat) / 1575609152297635828352410517466914095276621440219917)
def q11EdgeS003G023082F01LogH4 : Rat := ((49805855933558528866849172 : Rat) / 447830923882343525280519939)
def q11EdgeS003G023082F01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G023082F01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G023082F01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G023082F01LogP1 : Rat := ((5207154563990549643489 : Rat) / 4523544685680237629096161)
def q11EdgeS003G023082F01LogP2 : Rat := ((27114458653287611161924727776830185000093121 : Rat) / 20462456523345919848732604122946936302293784937921)
def q11EdgeS003G023082F01LogP3 : Rat := ((141189177126599636765597352399879139649761565746397279438351339169 : Rat) / 92562836462144347059094477313033072529437628552618646369257165882724421281)
def q11EdgeS003G023082F01LogP4 : Rat := ((735193868060843416325381358586749017155592739285136457712145512284837407314778671520641 : Rat) / 418712126969821989259386957578491649161718582767110579053067061673622703870206732206033245823802241)
def q11EdgeS003G023082F01LogP5 : Rat := ((3828268105490886780850185583881888683187580721161261196594823887717445722991276300379769025710594980054756449 : Rat) / 1894063016784207159434189399679920272208265450591668274464553419895626710390586454960655798162092017976660836134389236296801)
def q11EdgeS003G023082F01LogP6 : Rat := ((19934383737686326062894732226617010112151964476941133650142274065473909493940115223590989505113264051562813765647338853255673610561 : Rat) / 8567878693917679023893486342740768172005005803831677025846163931638069936365800094726011974030385088921604233538706450621471388177860655876365680961)
theorem q11EdgeS003G023082F01LogH6_exact : hsum (q11EdgeS003G023082F01LogY ^ 2) 6 0 = q11EdgeS003G023082F01LogH6 := by
  have hBridge1 : q11EdgeS003G023082F01LogY = N3.frac (-72160616433) (2126862639119) := rfl
  have hInt2 : (2126862639119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2126862639119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4523544685680237629096161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-72160616433 : Int) * (-72160616433 : Int) * (4523544685680237629096161 : Int) = (5207154563990549643489 : Int) * 2126862639119 * 2126862639119 := rfl
  have hBridge6 : (q11EdgeS003G023082F01LogY * q11EdgeS003G023082F01LogY) = N3.frac (5207154563990549643489) (4523544685680237629096161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G023082F01LogY ^ 2) = (q11EdgeS003G023082F01LogY * q11EdgeS003G023082F01LogY) := pow_two q11EdgeS003G023082F01LogY
  have hBridge8 : (q11EdgeS003G023082F01LogY ^ 2) = N3.frac (5207154563990549643489) (4523544685680237629096161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G023082F01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G023082F01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G023082F01LogH5_exact : hsum (q11EdgeS003G023082F01LogY ^ 2) 5 1 = q11EdgeS003G023082F01LogH5 := by
  have hBridge1 : q11EdgeS003G023082F01LogY = N3.frac (-72160616433) (2126862639119) := rfl
  have hInt2 : (2126862639119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2126862639119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4523544685680237629096161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-72160616433 : Int) * (-72160616433 : Int) * (4523544685680237629096161 : Int) = (5207154563990549643489 : Int) * 2126862639119 * 2126862639119 := rfl
  have hBridge6 : (q11EdgeS003G023082F01LogY * q11EdgeS003G023082F01LogY) = N3.frac (5207154563990549643489) (4523544685680237629096161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G023082F01LogY ^ 2) = (q11EdgeS003G023082F01LogY * q11EdgeS003G023082F01LogY) := pow_two q11EdgeS003G023082F01LogY
  have hBridge8 : (q11EdgeS003G023082F01LogY ^ 2) = N3.frac (5207154563990549643489) (4523544685680237629096161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G023082F01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G023082F01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4523544685680237629096161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (5207154563990549643489 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4523544685680237629096161 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G023082F01LogY ^ 2) * q11EdgeS003G023082F01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G023082F01LogY ^ 2) * q11EdgeS003G023082F01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G023082F01LogY ^ 2) * q11EdgeS003G023082F01LogH6)) = q11EdgeS003G023082F01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G023082F01LogY ^ 2) 5 0 q11EdgeS003G023082F01LogH6 q11EdgeS003G023082F01LogH5 q11EdgeS003G023082F01LogH6_exact hBridge32
theorem q11EdgeS003G023082F01LogH4_exact : hsum (q11EdgeS003G023082F01LogY ^ 2) 4 2 = q11EdgeS003G023082F01LogH4 := by
  have hBridge1 : q11EdgeS003G023082F01LogY = N3.frac (-72160616433) (2126862639119) := rfl
  have hInt2 : (2126862639119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2126862639119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4523544685680237629096161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-72160616433 : Int) * (-72160616433 : Int) * (4523544685680237629096161 : Int) = (5207154563990549643489 : Int) * 2126862639119 * 2126862639119 := rfl
  have hBridge6 : (q11EdgeS003G023082F01LogY * q11EdgeS003G023082F01LogY) = N3.frac (5207154563990549643489) (4523544685680237629096161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G023082F01LogY ^ 2) = (q11EdgeS003G023082F01LogY * q11EdgeS003G023082F01LogY) := pow_two q11EdgeS003G023082F01LogY
  have hBridge8 : (q11EdgeS003G023082F01LogY ^ 2) = N3.frac (5207154563990549643489) (4523544685680237629096161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G023082F01LogH4 = N3.frac (49805855933558528866849172) (447830923882343525280519939) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G023082F01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4523544685680237629096161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (49758991542482613920057771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (5207154563990549643489 : Int) * (1 : Int) * (49758991542482613920057771 : Int) = (5207154563990549643489 : Int) * 4523544685680237629096161 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G023082F01LogY ^ 2) * q11EdgeS003G023082F01LogH5) = N3.frac (5207154563990549643489) (49758991542482613920057771) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (49758991542482613920057771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (447830923882343525280519939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 49758991542482613920057771 + (5207154563990549643489 : Int) * 9) * (447830923882343525280519939 : Int) = (49805855933558528866849172 : Int) * 9 * 49758991542482613920057771 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G023082F01LogY ^ 2) * q11EdgeS003G023082F01LogH5)) = N3.frac (49805855933558528866849172) (447830923882343525280519939) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (447830923882343525280519939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (447830923882343525280519939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (49805855933558528866849172 : Int) * 447830923882343525280519939 = (49805855933558528866849172 : Int) * 447830923882343525280519939 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G023082F01LogY ^ 2) * q11EdgeS003G023082F01LogH5)) = q11EdgeS003G023082F01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G023082F01LogY ^ 2) 4 1 q11EdgeS003G023082F01LogH5 q11EdgeS003G023082F01LogH4 q11EdgeS003G023082F01LogH5_exact hBridge32
theorem q11EdgeS003G023082F01LogH3_exact : hsum (q11EdgeS003G023082F01LogY ^ 2) 3 3 = q11EdgeS003G023082F01LogH3 := by
  have hBridge1 : q11EdgeS003G023082F01LogY = N3.frac (-72160616433) (2126862639119) := rfl
  have hInt2 : (2126862639119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2126862639119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4523544685680237629096161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-72160616433 : Int) * (-72160616433 : Int) * (4523544685680237629096161 : Int) = (5207154563990549643489 : Int) * 2126862639119 * 2126862639119 := rfl
  have hBridge6 : (q11EdgeS003G023082F01LogY * q11EdgeS003G023082F01LogY) = N3.frac (5207154563990549643489) (4523544685680237629096161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G023082F01LogY ^ 2) = (q11EdgeS003G023082F01LogY * q11EdgeS003G023082F01LogY) := pow_two q11EdgeS003G023082F01LogY
  have hBridge8 : (q11EdgeS003G023082F01LogY ^ 2) = N3.frac (5207154563990549643489) (4523544685680237629096161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G023082F01LogH3 = N3.frac (225288735926834584518146047849101767346268005860215) (1575609152297635828352410517466914095276621440219917) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G023082F01LogH4 = N3.frac (49805855933558528866849172) (447830923882343525280519939) := rfl
  have hInt19 : (4523544685680237629096161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (447830923882343525280519939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (225087021756805118336058645352416299325231634317131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (5207154563990549643489 : Int) * (49805855933558528866849172 : Int) * (225087021756805118336058645352416299325231634317131 : Int) = (28816310004209454583914642383638288719481649012 : Int) * 4523544685680237629096161 * 447830923882343525280519939 := rfl
  have hBridge23 : ((q11EdgeS003G023082F01LogY ^ 2) * q11EdgeS003G023082F01LogH4) = N3.frac (28816310004209454583914642383638288719481649012) (225087021756805118336058645352416299325231634317131) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (225087021756805118336058645352416299325231634317131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1575609152297635828352410517466914095276621440219917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 225087021756805118336058645352416299325231634317131 + (28816310004209454583914642383638288719481649012 : Int) * 7) * (1575609152297635828352410517466914095276621440219917 : Int) = (225288735926834584518146047849101767346268005860215 : Int) * 7 * 225087021756805118336058645352416299325231634317131 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G023082F01LogY ^ 2) * q11EdgeS003G023082F01LogH4)) = N3.frac (225288735926834584518146047849101767346268005860215) (1575609152297635828352410517466914095276621440219917) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1575609152297635828352410517466914095276621440219917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1575609152297635828352410517466914095276621440219917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (225288735926834584518146047849101767346268005860215 : Int) * 1575609152297635828352410517466914095276621440219917 = (225288735926834584518146047849101767346268005860215 : Int) * 1575609152297635828352410517466914095276621440219917 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G023082F01LogY ^ 2) * q11EdgeS003G023082F01LogH4)) = q11EdgeS003G023082F01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G023082F01LogY ^ 2) 3 2 q11EdgeS003G023082F01LogH4 q11EdgeS003G023082F01LogH3 q11EdgeS003G023082F01LogH4_exact hBridge32
theorem q11EdgeS003G023082F01LogH2_exact : hsum (q11EdgeS003G023082F01LogY ^ 2) 2 4 = q11EdgeS003G023082F01LogH2 := by
  have hBridge1 : q11EdgeS003G023082F01LogY = N3.frac (-72160616433) (2126862639119) := rfl
  have hInt2 : (2126862639119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2126862639119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4523544685680237629096161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-72160616433 : Int) * (-72160616433 : Int) * (4523544685680237629096161 : Int) = (5207154563990549643489 : Int) * 2126862639119 * 2126862639119 := rfl
  have hBridge6 : (q11EdgeS003G023082F01LogY * q11EdgeS003G023082F01LogY) = N3.frac (5207154563990549643489) (4523544685680237629096161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G023082F01LogY ^ 2) = (q11EdgeS003G023082F01LogY * q11EdgeS003G023082F01LogY) := pow_two q11EdgeS003G023082F01LogY
  have hBridge8 : (q11EdgeS003G023082F01LogY ^ 2) = N3.frac (5207154563990549643489) (4523544685680237629096161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G023082F01LogH2 = N3.frac (7133203973932600115640146187168749542815880628244884044793954412624874889312) (35636692037925573617751373765517732923833486992758178852164008864848902193185) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G023082F01LogH3 = N3.frac (225288735926834584518146047849101767346268005860215) (1575609152297635828352410517466914095276621440219917) := rfl
  have hInt19 : (4523544685680237629096161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1575609152297635828352410517466914095276621440219917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (7127338407585114723550274753103546584766697398551635770432801772969780438637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (5207154563990549643489 : Int) * (225288735926834584518146047849101767346268005860215 : Int) * (7127338407585114723550274753103546584766697398551635770432801772969780438637 : Int) = (1173113269497078417974286813040591609836645938649654872230527931018890135 : Int) * 4523544685680237629096161 * 1575609152297635828352410517466914095276621440219917 := rfl
  have hBridge23 : ((q11EdgeS003G023082F01LogY ^ 2) * q11EdgeS003G023082F01LogH3) = N3.frac (1173113269497078417974286813040591609836645938649654872230527931018890135) (7127338407585114723550274753103546584766697398551635770432801772969780438637) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7127338407585114723550274753103546584766697398551635770432801772969780438637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (35636692037925573617751373765517732923833486992758178852164008864848902193185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 7127338407585114723550274753103546584766697398551635770432801772969780438637 + (1173113269497078417974286813040591609836645938649654872230527931018890135 : Int) * 5) * (35636692037925573617751373765517732923833486992758178852164008864848902193185 : Int) = (7133203973932600115640146187168749542815880628244884044793954412624874889312 : Int) * 5 * 7127338407585114723550274753103546584766697398551635770432801772969780438637 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G023082F01LogY ^ 2) * q11EdgeS003G023082F01LogH3)) = N3.frac (7133203973932600115640146187168749542815880628244884044793954412624874889312) (35636692037925573617751373765517732923833486992758178852164008864848902193185) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (35636692037925573617751373765517732923833486992758178852164008864848902193185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (35636692037925573617751373765517732923833486992758178852164008864848902193185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (7133203973932600115640146187168749542815880628244884044793954412624874889312 : Int) * 35636692037925573617751373765517732923833486992758178852164008864848902193185 = (7133203973932600115640146187168749542815880628244884044793954412624874889312 : Int) * 35636692037925573617751373765517732923833486992758178852164008864848902193185 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G023082F01LogY ^ 2) * q11EdgeS003G023082F01LogH3)) = q11EdgeS003G023082F01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G023082F01LogY ^ 2) 2 3 q11EdgeS003G023082F01LogH3 q11EdgeS003G023082F01LogH2 q11EdgeS003G023082F01LogH3_exact hBridge32
theorem q11EdgeS003G023082F01LogH1_exact : hsum (q11EdgeS003G023082F01LogY ^ 2) 1 5 = q11EdgeS003G023082F01LogH1 := by
  have hBridge1 : q11EdgeS003G023082F01LogY = N3.frac (-72160616433) (2126862639119) := rfl
  have hInt2 : (2126862639119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2126862639119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4523544685680237629096161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-72160616433 : Int) * (-72160616433 : Int) * (4523544685680237629096161 : Int) = (5207154563990549643489 : Int) * 2126862639119 * 2126862639119 := rfl
  have hBridge6 : (q11EdgeS003G023082F01LogY * q11EdgeS003G023082F01LogY) = N3.frac (5207154563990549643489) (4523544685680237629096161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G023082F01LogY ^ 2) = (q11EdgeS003G023082F01LogY * q11EdgeS003G023082F01LogY) := pow_two q11EdgeS003G023082F01LogY
  have hBridge8 : (q11EdgeS003G023082F01LogY ^ 2) = N3.frac (5207154563990549643489) (4523544685680237629096161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G023082F01LogH1 = N3.frac (161315599970267681858063748177654379786896435537962013506229009606391358183840811466181671331973331489) (483612506650144397594591936003157854781784963096012718806292456233034222970088775697968398926491588355) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G023082F01LogH2 = N3.frac (7133203973932600115640146187168749542815880628244884044793954412624874889312) (35636692037925573617751373765517732923833486992758178852164008864848902193185) := rfl
  have hInt19 : (4523544685680237629096161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (35636692037925573617751373765517732923833486992758178852164008864848902193185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (161204168883381465864863978667719284927261654365337572935430818744344740990029591899322799642163862785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (5207154563990549643489 : Int) * (7133203973932600115640146187168749542815880628244884044793954412624874889312 : Int) * (161204168883381465864863978667719284927261654365337572935430818744344740990029591899322799642163862785 : Int) = (37143695628738664399923169978364953211593724208146856932730287348872397937073188952957229936489568 : Int) * 4523544685680237629096161 * 35636692037925573617751373765517732923833486992758178852164008864848902193185 := rfl
  have hBridge23 : ((q11EdgeS003G023082F01LogY ^ 2) * q11EdgeS003G023082F01LogH2) = N3.frac (37143695628738664399923169978364953211593724208146856932730287348872397937073188952957229936489568) (161204168883381465864863978667719284927261654365337572935430818744344740990029591899322799642163862785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (161204168883381465864863978667719284927261654365337572935430818744344740990029591899322799642163862785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (483612506650144397594591936003157854781784963096012718806292456233034222970088775697968398926491588355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 161204168883381465864863978667719284927261654365337572935430818744344740990029591899322799642163862785 + (37143695628738664399923169978364953211593724208146856932730287348872397937073188952957229936489568 : Int) * 3) * (483612506650144397594591936003157854781784963096012718806292456233034222970088775697968398926491588355 : Int) = (161315599970267681858063748177654379786896435537962013506229009606391358183840811466181671331973331489 : Int) * 3 * 161204168883381465864863978667719284927261654365337572935430818744344740990029591899322799642163862785 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G023082F01LogY ^ 2) * q11EdgeS003G023082F01LogH2)) = N3.frac (161315599970267681858063748177654379786896435537962013506229009606391358183840811466181671331973331489) (483612506650144397594591936003157854781784963096012718806292456233034222970088775697968398926491588355) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (483612506650144397594591936003157854781784963096012718806292456233034222970088775697968398926491588355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (483612506650144397594591936003157854781784963096012718806292456233034222970088775697968398926491588355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (161315599970267681858063748177654379786896435537962013506229009606391358183840811466181671331973331489 : Int) * 483612506650144397594591936003157854781784963096012718806292456233034222970088775697968398926491588355 = (161315599970267681858063748177654379786896435537962013506229009606391358183840811466181671331973331489 : Int) * 483612506650144397594591936003157854781784963096012718806292456233034222970088775697968398926491588355 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G023082F01LogY ^ 2) * q11EdgeS003G023082F01LogH2)) = q11EdgeS003G023082F01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G023082F01LogY ^ 2) 1 4 q11EdgeS003G023082F01LogH2 q11EdgeS003G023082F01LogH1 q11EdgeS003G023082F01LogH2_exact hBridge32
theorem q11EdgeS003G023082F01LogH0_exact : hsum (q11EdgeS003G023082F01LogY ^ 2) 0 6 = q11EdgeS003G023082F01LogH0 := by
  have hBridge1 : q11EdgeS003G023082F01LogY = N3.frac (-72160616433) (2126862639119) := rfl
  have hInt2 : (2126862639119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2126862639119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4523544685680237629096161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-72160616433 : Int) * (-72160616433 : Int) * (4523544685680237629096161 : Int) = (5207154563990549643489 : Int) * 2126862639119 * 2126862639119 := rfl
  have hBridge6 : (q11EdgeS003G023082F01LogY * q11EdgeS003G023082F01LogY) = N3.frac (5207154563990549643489) (4523544685680237629096161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G023082F01LogY ^ 2) = (q11EdgeS003G023082F01LogY * q11EdgeS003G023082F01LogY) := pow_two q11EdgeS003G023082F01LogY
  have hBridge8 : (q11EdgeS003G023082F01LogY ^ 2) = N3.frac (5207154563990549643489) (4523544685680237629096161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G023082F01LogH0 = N3.frac (729494259882795774093482389462080157952582692931543653645641573712715987281401503356638003835199362233939505341599950830110092) (729214261461919756382162918876769304800182198477792285668853066659816283500375785159852482292405426921014421911739855974268385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G023082F01LogH1 = N3.frac (161315599970267681858063748177654379786896435537962013506229009606391358183840811466181671331973331489) (483612506650144397594591936003157854781784963096012718806292456233034222970088775697968398926491588355) := rfl
  have hInt19 : (4523544685680237629096161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (483612506650144397594591936003157854781784963096012718806292456233034222970088775697968398926491588355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (729214261461919756382162918876769304800182198477792285668853066659816283500375785159852482292405426921014421911739855974268385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (5207154563990549643489 : Int) * (161315599970267681858063748177654379786896435537962013506229009606391358183840811466181671331973331489 : Int) * (729214261461919756382162918876769304800182198477792285668853066659816283500375785159852482292405426921014421911739855974268385 : Int) = (279998420876017711319470585310853152400494453751367976788507052899703781025718196785521542793935312925083429860094855841707 : Int) * 4523544685680237629096161 * 483612506650144397594591936003157854781784963096012718806292456233034222970088775697968398926491588355 := rfl
  have hBridge23 : ((q11EdgeS003G023082F01LogY ^ 2) * q11EdgeS003G023082F01LogH1) = N3.frac (279998420876017711319470585310853152400494453751367976788507052899703781025718196785521542793935312925083429860094855841707) (729214261461919756382162918876769304800182198477792285668853066659816283500375785159852482292405426921014421911739855974268385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (729214261461919756382162918876769304800182198477792285668853066659816283500375785159852482292405426921014421911739855974268385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (729214261461919756382162918876769304800182198477792285668853066659816283500375785159852482292405426921014421911739855974268385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 729214261461919756382162918876769304800182198477792285668853066659816283500375785159852482292405426921014421911739855974268385 + (279998420876017711319470585310853152400494453751367976788507052899703781025718196785521542793935312925083429860094855841707 : Int) * 1) * (729214261461919756382162918876769304800182198477792285668853066659816283500375785159852482292405426921014421911739855974268385 : Int) = (729494259882795774093482389462080157952582692931543653645641573712715987281401503356638003835199362233939505341599950830110092 : Int) * 1 * 729214261461919756382162918876769304800182198477792285668853066659816283500375785159852482292405426921014421911739855974268385 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G023082F01LogY ^ 2) * q11EdgeS003G023082F01LogH1)) = N3.frac (729494259882795774093482389462080157952582692931543653645641573712715987281401503356638003835199362233939505341599950830110092) (729214261461919756382162918876769304800182198477792285668853066659816283500375785159852482292405426921014421911739855974268385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (729214261461919756382162918876769304800182198477792285668853066659816283500375785159852482292405426921014421911739855974268385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (729214261461919756382162918876769304800182198477792285668853066659816283500375785159852482292405426921014421911739855974268385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (729494259882795774093482389462080157952582692931543653645641573712715987281401503356638003835199362233939505341599950830110092 : Int) * 729214261461919756382162918876769304800182198477792285668853066659816283500375785159852482292405426921014421911739855974268385 = (729494259882795774093482389462080157952582692931543653645641573712715987281401503356638003835199362233939505341599950830110092 : Int) * 729214261461919756382162918876769304800182198477792285668853066659816283500375785159852482292405426921014421911739855974268385 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G023082F01LogY ^ 2) * q11EdgeS003G023082F01LogH1)) = q11EdgeS003G023082F01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G023082F01LogY ^ 2) 0 5 q11EdgeS003G023082F01LogH1 q11EdgeS003G023082F01LogH0 q11EdgeS003G023082F01LogH1_exact hBridge32
theorem q11EdgeS003G023082F01LogP0_exact : (q11EdgeS003G023082F01LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G023082F01LogP0 := by
  have hBridge1 : q11EdgeS003G023082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G023082F01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G023082F01LogP1_exact : (q11EdgeS003G023082F01LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G023082F01LogP1 := by
  have hBridge1 : q11EdgeS003G023082F01LogP1 = N3.frac (5207154563990549643489) (4523544685680237629096161) := rfl
  have hBridge2 : q11EdgeS003G023082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G023082F01LogY = N3.frac (-72160616433) (2126862639119) := rfl
  have hInt4 : (2126862639119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2126862639119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4523544685680237629096161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-72160616433 : Int) * (-72160616433 : Int) * (4523544685680237629096161 : Int) = (5207154563990549643489 : Int) * 2126862639119 * 2126862639119 := rfl
  have hBridge8 : (q11EdgeS003G023082F01LogY * q11EdgeS003G023082F01LogY) = N3.frac (5207154563990549643489) (4523544685680237629096161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G023082F01LogY ^ 2) = (q11EdgeS003G023082F01LogY * q11EdgeS003G023082F01LogY) := pow_two q11EdgeS003G023082F01LogY
  have hBridge10 : (q11EdgeS003G023082F01LogY ^ 2) = N3.frac (5207154563990549643489) (4523544685680237629096161) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4523544685680237629096161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4523544685680237629096161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (5207154563990549643489 : Int) * (4523544685680237629096161 : Int) = (5207154563990549643489 : Int) * 1 * 4523544685680237629096161 := rfl
  have hBridge15 : (q11EdgeS003G023082F01LogP0 * (q11EdgeS003G023082F01LogY ^ 2)) = N3.frac (5207154563990549643489) (4523544685680237629096161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4523544685680237629096161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4523544685680237629096161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5207154563990549643489 : Int) * 4523544685680237629096161 = (5207154563990549643489 : Int) * 4523544685680237629096161 := rfl
  have hBridge19 : (q11EdgeS003G023082F01LogP0 * (q11EdgeS003G023082F01LogY ^ 2)) = q11EdgeS003G023082F01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G023082F01LogY ^ 2) 0 q11EdgeS003G023082F01LogP0 q11EdgeS003G023082F01LogP1 q11EdgeS003G023082F01LogP0_exact hBridge19
theorem q11EdgeS003G023082F01LogP2_exact : (q11EdgeS003G023082F01LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G023082F01LogP2 := by
  have hBridge1 : q11EdgeS003G023082F01LogP2 = N3.frac (27114458653287611161924727776830185000093121) (20462456523345919848732604122946936302293784937921) := rfl
  have hBridge2 : q11EdgeS003G023082F01LogP1 = N3.frac (5207154563990549643489) (4523544685680237629096161) := rfl
  have hBridge3 : q11EdgeS003G023082F01LogY = N3.frac (-72160616433) (2126862639119) := rfl
  have hInt4 : (2126862639119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2126862639119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4523544685680237629096161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-72160616433 : Int) * (-72160616433 : Int) * (4523544685680237629096161 : Int) = (5207154563990549643489 : Int) * 2126862639119 * 2126862639119 := rfl
  have hBridge8 : (q11EdgeS003G023082F01LogY * q11EdgeS003G023082F01LogY) = N3.frac (5207154563990549643489) (4523544685680237629096161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G023082F01LogY ^ 2) = (q11EdgeS003G023082F01LogY * q11EdgeS003G023082F01LogY) := pow_two q11EdgeS003G023082F01LogY
  have hBridge10 : (q11EdgeS003G023082F01LogY ^ 2) = N3.frac (5207154563990549643489) (4523544685680237629096161) := hBridge9.trans hBridge8
  have hInt11 : (4523544685680237629096161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4523544685680237629096161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (20462456523345919848732604122946936302293784937921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5207154563990549643489 : Int) * (5207154563990549643489 : Int) * (20462456523345919848732604122946936302293784937921 : Int) = (27114458653287611161924727776830185000093121 : Int) * 4523544685680237629096161 * 4523544685680237629096161 := rfl
  have hBridge15 : (q11EdgeS003G023082F01LogP1 * (q11EdgeS003G023082F01LogY ^ 2)) = N3.frac (27114458653287611161924727776830185000093121) (20462456523345919848732604122946936302293784937921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (20462456523345919848732604122946936302293784937921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (20462456523345919848732604122946936302293784937921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (27114458653287611161924727776830185000093121 : Int) * 20462456523345919848732604122946936302293784937921 = (27114458653287611161924727776830185000093121 : Int) * 20462456523345919848732604122946936302293784937921 := rfl
  have hBridge19 : (q11EdgeS003G023082F01LogP1 * (q11EdgeS003G023082F01LogY ^ 2)) = q11EdgeS003G023082F01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G023082F01LogY ^ 2) 1 q11EdgeS003G023082F01LogP1 q11EdgeS003G023082F01LogP2 q11EdgeS003G023082F01LogP1_exact hBridge19
theorem q11EdgeS003G023082F01LogP3_exact : (q11EdgeS003G023082F01LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G023082F01LogP3 := by
  have hBridge1 : q11EdgeS003G023082F01LogP3 = N3.frac (141189177126599636765597352399879139649761565746397279438351339169) (92562836462144347059094477313033072529437628552618646369257165882724421281) := rfl
  have hBridge2 : q11EdgeS003G023082F01LogP2 = N3.frac (27114458653287611161924727776830185000093121) (20462456523345919848732604122946936302293784937921) := rfl
  have hBridge3 : q11EdgeS003G023082F01LogY = N3.frac (-72160616433) (2126862639119) := rfl
  have hInt4 : (2126862639119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2126862639119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4523544685680237629096161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-72160616433 : Int) * (-72160616433 : Int) * (4523544685680237629096161 : Int) = (5207154563990549643489 : Int) * 2126862639119 * 2126862639119 := rfl
  have hBridge8 : (q11EdgeS003G023082F01LogY * q11EdgeS003G023082F01LogY) = N3.frac (5207154563990549643489) (4523544685680237629096161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G023082F01LogY ^ 2) = (q11EdgeS003G023082F01LogY * q11EdgeS003G023082F01LogY) := pow_two q11EdgeS003G023082F01LogY
  have hBridge10 : (q11EdgeS003G023082F01LogY ^ 2) = N3.frac (5207154563990549643489) (4523544685680237629096161) := hBridge9.trans hBridge8
  have hInt11 : (20462456523345919848732604122946936302293784937921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4523544685680237629096161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (92562836462144347059094477313033072529437628552618646369257165882724421281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (27114458653287611161924727776830185000093121 : Int) * (5207154563990549643489 : Int) * (92562836462144347059094477313033072529437628552618646369257165882724421281 : Int) = (141189177126599636765597352399879139649761565746397279438351339169 : Int) * 20462456523345919848732604122946936302293784937921 * 4523544685680237629096161 := rfl
  have hBridge15 : (q11EdgeS003G023082F01LogP2 * (q11EdgeS003G023082F01LogY ^ 2)) = N3.frac (141189177126599636765597352399879139649761565746397279438351339169) (92562836462144347059094477313033072529437628552618646369257165882724421281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (92562836462144347059094477313033072529437628552618646369257165882724421281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (92562836462144347059094477313033072529437628552618646369257165882724421281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (141189177126599636765597352399879139649761565746397279438351339169 : Int) * 92562836462144347059094477313033072529437628552618646369257165882724421281 = (141189177126599636765597352399879139649761565746397279438351339169 : Int) * 92562836462144347059094477313033072529437628552618646369257165882724421281 := rfl
  have hBridge19 : (q11EdgeS003G023082F01LogP2 * (q11EdgeS003G023082F01LogY ^ 2)) = q11EdgeS003G023082F01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G023082F01LogY ^ 2) 2 q11EdgeS003G023082F01LogP2 q11EdgeS003G023082F01LogP3 q11EdgeS003G023082F01LogP2_exact hBridge19
theorem q11EdgeS003G023082F01LogP4_exact : (q11EdgeS003G023082F01LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G023082F01LogP4 := by
  have hBridge1 : q11EdgeS003G023082F01LogP4 = N3.frac (735193868060843416325381358586749017155592739285136457712145512284837407314778671520641) (418712126969821989259386957578491649161718582767110579053067061673622703870206732206033245823802241) := rfl
  have hBridge2 : q11EdgeS003G023082F01LogP3 = N3.frac (141189177126599636765597352399879139649761565746397279438351339169) (92562836462144347059094477313033072529437628552618646369257165882724421281) := rfl
  have hBridge3 : q11EdgeS003G023082F01LogY = N3.frac (-72160616433) (2126862639119) := rfl
  have hInt4 : (2126862639119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2126862639119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4523544685680237629096161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-72160616433 : Int) * (-72160616433 : Int) * (4523544685680237629096161 : Int) = (5207154563990549643489 : Int) * 2126862639119 * 2126862639119 := rfl
  have hBridge8 : (q11EdgeS003G023082F01LogY * q11EdgeS003G023082F01LogY) = N3.frac (5207154563990549643489) (4523544685680237629096161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G023082F01LogY ^ 2) = (q11EdgeS003G023082F01LogY * q11EdgeS003G023082F01LogY) := pow_two q11EdgeS003G023082F01LogY
  have hBridge10 : (q11EdgeS003G023082F01LogY ^ 2) = N3.frac (5207154563990549643489) (4523544685680237629096161) := hBridge9.trans hBridge8
  have hInt11 : (92562836462144347059094477313033072529437628552618646369257165882724421281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4523544685680237629096161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (418712126969821989259386957578491649161718582767110579053067061673622703870206732206033245823802241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (141189177126599636765597352399879139649761565746397279438351339169 : Int) * (5207154563990549643489 : Int) * (418712126969821989259386957578491649161718582767110579053067061673622703870206732206033245823802241 : Int) = (735193868060843416325381358586749017155592739285136457712145512284837407314778671520641 : Int) * 92562836462144347059094477313033072529437628552618646369257165882724421281 * 4523544685680237629096161 := rfl
  have hBridge15 : (q11EdgeS003G023082F01LogP3 * (q11EdgeS003G023082F01LogY ^ 2)) = N3.frac (735193868060843416325381358586749017155592739285136457712145512284837407314778671520641) (418712126969821989259386957578491649161718582767110579053067061673622703870206732206033245823802241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (418712126969821989259386957578491649161718582767110579053067061673622703870206732206033245823802241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (418712126969821989259386957578491649161718582767110579053067061673622703870206732206033245823802241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (735193868060843416325381358586749017155592739285136457712145512284837407314778671520641 : Int) * 418712126969821989259386957578491649161718582767110579053067061673622703870206732206033245823802241 = (735193868060843416325381358586749017155592739285136457712145512284837407314778671520641 : Int) * 418712126969821989259386957578491649161718582767110579053067061673622703870206732206033245823802241 := rfl
  have hBridge19 : (q11EdgeS003G023082F01LogP3 * (q11EdgeS003G023082F01LogY ^ 2)) = q11EdgeS003G023082F01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G023082F01LogY ^ 2) 3 q11EdgeS003G023082F01LogP3 q11EdgeS003G023082F01LogP4 q11EdgeS003G023082F01LogP3_exact hBridge19
theorem q11EdgeS003G023082F01LogP5_exact : (q11EdgeS003G023082F01LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G023082F01LogP5 := by
  have hBridge1 : q11EdgeS003G023082F01LogP5 = N3.frac (3828268105490886780850185583881888683187580721161261196594823887717445722991276300379769025710594980054756449) (1894063016784207159434189399679920272208265450591668274464553419895626710390586454960655798162092017976660836134389236296801) := rfl
  have hBridge2 : q11EdgeS003G023082F01LogP4 = N3.frac (735193868060843416325381358586749017155592739285136457712145512284837407314778671520641) (418712126969821989259386957578491649161718582767110579053067061673622703870206732206033245823802241) := rfl
  have hBridge3 : q11EdgeS003G023082F01LogY = N3.frac (-72160616433) (2126862639119) := rfl
  have hInt4 : (2126862639119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2126862639119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4523544685680237629096161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-72160616433 : Int) * (-72160616433 : Int) * (4523544685680237629096161 : Int) = (5207154563990549643489 : Int) * 2126862639119 * 2126862639119 := rfl
  have hBridge8 : (q11EdgeS003G023082F01LogY * q11EdgeS003G023082F01LogY) = N3.frac (5207154563990549643489) (4523544685680237629096161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G023082F01LogY ^ 2) = (q11EdgeS003G023082F01LogY * q11EdgeS003G023082F01LogY) := pow_two q11EdgeS003G023082F01LogY
  have hBridge10 : (q11EdgeS003G023082F01LogY ^ 2) = N3.frac (5207154563990549643489) (4523544685680237629096161) := hBridge9.trans hBridge8
  have hInt11 : (418712126969821989259386957578491649161718582767110579053067061673622703870206732206033245823802241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4523544685680237629096161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1894063016784207159434189399679920272208265450591668274464553419895626710390586454960655798162092017976660836134389236296801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (735193868060843416325381358586749017155592739285136457712145512284837407314778671520641 : Int) * (5207154563990549643489 : Int) * (1894063016784207159434189399679920272208265450591668274464553419895626710390586454960655798162092017976660836134389236296801 : Int) = (3828268105490886780850185583881888683187580721161261196594823887717445722991276300379769025710594980054756449 : Int) * 418712126969821989259386957578491649161718582767110579053067061673622703870206732206033245823802241 * 4523544685680237629096161 := rfl
  have hBridge15 : (q11EdgeS003G023082F01LogP4 * (q11EdgeS003G023082F01LogY ^ 2)) = N3.frac (3828268105490886780850185583881888683187580721161261196594823887717445722991276300379769025710594980054756449) (1894063016784207159434189399679920272208265450591668274464553419895626710390586454960655798162092017976660836134389236296801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1894063016784207159434189399679920272208265450591668274464553419895626710390586454960655798162092017976660836134389236296801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1894063016784207159434189399679920272208265450591668274464553419895626710390586454960655798162092017976660836134389236296801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3828268105490886780850185583881888683187580721161261196594823887717445722991276300379769025710594980054756449 : Int) * 1894063016784207159434189399679920272208265450591668274464553419895626710390586454960655798162092017976660836134389236296801 = (3828268105490886780850185583881888683187580721161261196594823887717445722991276300379769025710594980054756449 : Int) * 1894063016784207159434189399679920272208265450591668274464553419895626710390586454960655798162092017976660836134389236296801 := rfl
  have hBridge19 : (q11EdgeS003G023082F01LogP4 * (q11EdgeS003G023082F01LogY ^ 2)) = q11EdgeS003G023082F01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G023082F01LogY ^ 2) 4 q11EdgeS003G023082F01LogP4 q11EdgeS003G023082F01LogP5 q11EdgeS003G023082F01LogP4_exact hBridge19
theorem q11EdgeS003G023082F01LogP6_exact : (q11EdgeS003G023082F01LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G023082F01LogP6 := by
  have hBridge1 : q11EdgeS003G023082F01LogP6 = N3.frac (19934383737686326062894732226617010112151964476941133650142274065473909493940115223590989505113264051562813765647338853255673610561) (8567878693917679023893486342740768172005005803831677025846163931638069936365800094726011974030385088921604233538706450621471388177860655876365680961) := rfl
  have hBridge2 : q11EdgeS003G023082F01LogP5 = N3.frac (3828268105490886780850185583881888683187580721161261196594823887717445722991276300379769025710594980054756449) (1894063016784207159434189399679920272208265450591668274464553419895626710390586454960655798162092017976660836134389236296801) := rfl
  have hBridge3 : q11EdgeS003G023082F01LogY = N3.frac (-72160616433) (2126862639119) := rfl
  have hInt4 : (2126862639119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2126862639119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4523544685680237629096161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-72160616433 : Int) * (-72160616433 : Int) * (4523544685680237629096161 : Int) = (5207154563990549643489 : Int) * 2126862639119 * 2126862639119 := rfl
  have hBridge8 : (q11EdgeS003G023082F01LogY * q11EdgeS003G023082F01LogY) = N3.frac (5207154563990549643489) (4523544685680237629096161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G023082F01LogY ^ 2) = (q11EdgeS003G023082F01LogY * q11EdgeS003G023082F01LogY) := pow_two q11EdgeS003G023082F01LogY
  have hBridge10 : (q11EdgeS003G023082F01LogY ^ 2) = N3.frac (5207154563990549643489) (4523544685680237629096161) := hBridge9.trans hBridge8
  have hInt11 : (1894063016784207159434189399679920272208265450591668274464553419895626710390586454960655798162092017976660836134389236296801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4523544685680237629096161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8567878693917679023893486342740768172005005803831677025846163931638069936365800094726011974030385088921604233538706450621471388177860655876365680961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3828268105490886780850185583881888683187580721161261196594823887717445722991276300379769025710594980054756449 : Int) * (5207154563990549643489 : Int) * (8567878693917679023893486342740768172005005803831677025846163931638069936365800094726011974030385088921604233538706450621471388177860655876365680961 : Int) = (19934383737686326062894732226617010112151964476941133650142274065473909493940115223590989505113264051562813765647338853255673610561 : Int) * 1894063016784207159434189399679920272208265450591668274464553419895626710390586454960655798162092017976660836134389236296801 * 4523544685680237629096161 := rfl
  have hBridge15 : (q11EdgeS003G023082F01LogP5 * (q11EdgeS003G023082F01LogY ^ 2)) = N3.frac (19934383737686326062894732226617010112151964476941133650142274065473909493940115223590989505113264051562813765647338853255673610561) (8567878693917679023893486342740768172005005803831677025846163931638069936365800094726011974030385088921604233538706450621471388177860655876365680961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (8567878693917679023893486342740768172005005803831677025846163931638069936365800094726011974030385088921604233538706450621471388177860655876365680961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (8567878693917679023893486342740768172005005803831677025846163931638069936365800094726011974030385088921604233538706450621471388177860655876365680961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (19934383737686326062894732226617010112151964476941133650142274065473909493940115223590989505113264051562813765647338853255673610561 : Int) * 8567878693917679023893486342740768172005005803831677025846163931638069936365800094726011974030385088921604233538706450621471388177860655876365680961 = (19934383737686326062894732226617010112151964476941133650142274065473909493940115223590989505113264051562813765647338853255673610561 : Int) * 8567878693917679023893486342740768172005005803831677025846163931638069936365800094726011974030385088921604233538706450621471388177860655876365680961 := rfl
  have hBridge19 : (q11EdgeS003G023082F01LogP5 * (q11EdgeS003G023082F01LogY ^ 2)) = q11EdgeS003G023082F01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G023082F01LogY ^ 2) 5 q11EdgeS003G023082F01LogP5 q11EdgeS003G023082F01LogP6 q11EdgeS003G023082F01LogP5_exact hBridge19
def q11EdgeS003G023082F01LogPositive : QI := ⟨((2973855995253 : Rat) / 1099511627776), ((2973855995255 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G023082F01LogPositive_exact : logPos q11EdgeS003G023082F01LogArgument q11EdgeS003G023082F01LogK = q11EdgeS003G023082F01LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G023082F01LogArgument q11EdgeS003G023082F01LogK q11EdgeS003G023082F01LogDown q11EdgeS003G023082F01LogUp q11EdgeS003G023082F01LogY q11EdgeS003G023082F01LogH0 q11EdgeS003G023082F01LogP6 q11EdgeS003G023082F01LogPositive
    q11EdgeS003G023082F01LogDown_exact q11EdgeS003G023082F01LogUp_exact q11EdgeS003G023082F01LogY_exact q11EdgeS003G023082F01LogH0_exact q11EdgeS003G023082F01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G023082F01LogDown = N3.frac (1027351011343) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G023082F01LogUp = N3.frac (64209438209) (68719476736) := rfl
  have hBridge6 : q11EdgeS003G023082F01LogY = N3.frac (-72160616433) (2126862639119) := rfl
  have hBridge7 : q11EdgeS003G023082F01LogH0 = N3.frac (729494259882795774093482389462080157952582692931543653645641573712715987281401503356638003835199362233939505341599950830110092) (729214261461919756382162918876769304800182198477792285668853066659816283500375785159852482292405426921014421911739855974268385) := rfl
  have hBridge8 : q11EdgeS003G023082F01LogP6 = N3.frac (19934383737686326062894732226617010112151964476941133650142274065473909493940115223590989505113264051562813765647338853255673610561) (8567878693917679023893486342740768172005005803831677025846163931638069936365800094726011974030385088921604233538706450621471388177860655876365680961) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1027351011343 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1027351011342 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G023082F01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2126862639119 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2126862639118 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-72160616433 : Int) * 1 < (0 : Int) * 2126862639119 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 72160616432 rfl
  have hBridge16 : q11EdgeS003G023082F01LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G023082F01LogY) = N3.frac (72160616433) (2126862639119) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-72160616433) (2126862639119))
  have hInt18 : (2126862639119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (729214261461919756382162918876769304800182198477792285668853066659816283500375785159852482292405426921014421911739855974268385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1550938568616111148179172569179665866747846425606520765210355995453933290913299537653325605773148621351946623747863171366409416276305952815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-72160616433 : Int) * (729494259882795774093482389462080157952582692931543653645641573712715987281401503356638003835199362233939505341599950830110092 : Int) * (1550938568616111148179172569179665866747846425606520765210355995453933290913299537653325605773148621351946623747863171366409416276305952815 : Int) = (-52640755477477645390033100991213487476316374306347341917318543702881794092880120318387916999182604122249534659480948690383234295974341836 : Int) * 2126862639119 * 729214261461919756382162918876769304800182198477792285668853066659816283500375785159852482292405426921014421911739855974268385 := rfl
  have hBridge22 : (q11EdgeS003G023082F01LogY * q11EdgeS003G023082F01LogH0) = N3.frac (-52640755477477645390033100991213487476316374306347341917318543702881794092880120318387916999182604122249534659480948690383234295974341836) (1550938568616111148179172569179665866747846425606520765210355995453933290913299537653325605773148621351946623747863171366409416276305952815) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1550938568616111148179172569179665866747846425606520765210355995453933290913299537653325605773148621351946623747863171366409416276305952815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1550938568616111148179172569179665866747846425606520765210355995453933290913299537653325605773148621351946623747863171366409416276305952815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-52640755477477645390033100991213487476316374306347341917318543702881794092880120318387916999182604122249534659480948690383234295974341836 : Int) * (1550938568616111148179172569179665866747846425606520765210355995453933290913299537653325605773148621351946623747863171366409416276305952815 : Int) = (-105281510954955290780066201982426974952632748612694683834637087405763588185760240636775833998365208244499069318961897380766468591948683672 : Int) * 1 * 1550938568616111148179172569179665866747846425606520765210355995453933290913299537653325605773148621351946623747863171366409416276305952815 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G023082F01LogY * q11EdgeS003G023082F01LogH0)) = N3.frac (-105281510954955290780066201982426974952632748612694683834637087405763588185760240636775833998365208244499069318961897380766468591948683672) (1550938568616111148179172569179665866747846425606520765210355995453933290913299537653325605773148621351946623747863171366409416276305952815) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2126862639119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (8567878693917679023893486342740768172005005803831677025846163931638069936365800094726011974030385088921604233538706450621471388177860655876365680961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (18222701090597205622089248221675413561983923977616352601642812993746054525590457981242946020304259721319668669839376414006211894346913211124643387987032032113359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (72160616433 : Int) * (19934383737686326062894732226617010112151964476941133650142274065473909493940115223590989505113264051562813765647338853255673610561 : Int) * (18222701090597205622089248221675413561983923977616352601642812993746054525590457981242946020304259721319668669839376414006211894346913211124643387987032032113359 : Int) = (1438477418723415861893517805861154099896280220827990618448105854717026311361169792521373426553406739445471738349089970936960736692732538948913 : Int) * 2126862639119 * 8567878693917679023893486342740768172005005803831677025846163931638069936365800094726011974030385088921604233538706450621471388177860655876365680961 := rfl
  have hBridge32 : ((-q11EdgeS003G023082F01LogY) * q11EdgeS003G023082F01LogP6) = N3.frac (1438477418723415861893517805861154099896280220827990618448105854717026311361169792521373426553406739445471738349089970936960736692732538948913) (18222701090597205622089248221675413561983923977616352601642812993746054525590457981242946020304259721319668669839376414006211894346913211124643387987032032113359) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2126862639119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2126862639119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4523544685680237629096161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-72160616433 : Int) * (-72160616433 : Int) * (4523544685680237629096161 : Int) = (5207154563990549643489 : Int) * 2126862639119 * 2126862639119 := rfl
  have hBridge37 : (q11EdgeS003G023082F01LogY * q11EdgeS003G023082F01LogY) = N3.frac (5207154563990549643489) (4523544685680237629096161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G023082F01LogY ^ 2) = (q11EdgeS003G023082F01LogY * q11EdgeS003G023082F01LogY) := pow_two q11EdgeS003G023082F01LogY
  have hBridge39 : (q11EdgeS003G023082F01LogY ^ 2) = N3.frac (5207154563990549643489) (4523544685680237629096161) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4523544685680237629096161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4523544685680237629096161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4523544685680237629096161 - (5207154563990549643489 : Int) * 1) * (4523544685680237629096161 : Int) = (4518337531116247079452672 : Int) * 1 * 4523544685680237629096161 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G023082F01LogY ^ 2)) = N3.frac (4518337531116247079452672) (4523544685680237629096161) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (18222701090597205622089248221675413561983923977616352601642812993746054525590457981242946020304259721319668669839376414006211894346913211124643387987032032113359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4523544685680237629096161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (18201724527360742366487242049085546527893671186190338429949663853535261929233407432019792092718655668859866655766985992043536951951297931199274044090087131578368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4518337531116247079452672 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1438477418723415861893517805861154099896280220827990618448105854717026311361169792521373426553406739445471738349089970936960736692732538948913 : Int) * 4523544685680237629096161 * (18201724527360742366487242049085546527893671186190338429949663853535261929233407432019792092718655668859866655766985992043536951951297931199274044090087131578368 : Int) = (1438477418723415861893517805861154099896280220827990618448105854717026311361169792521373426553406739445471738349089970936960736692732538948913 : Int) * 18222701090597205622089248221675413561983923977616352601642812993746054525590457981242946020304259721319668669839376414006211894346913211124643387987032032113359 * (4518337531116247079452672 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G023082F01LogY) * q11EdgeS003G023082F01LogP6) / ((1 : Rat) - (q11EdgeS003G023082F01LogY ^ 2))) = N3.frac (1438477418723415861893517805861154099896280220827990618448105854717026311361169792521373426553406739445471738349089970936960736692732538948913) (18201724527360742366487242049085546527893671186190338429949663853535261929233407432019792092718655668859866655766985992043536951951297931199274044090087131578368) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (18201724527360742366487242049085546527893671186190338429949663853535261929233407432019792092718655668859866655766985992043536951951297931199274044090087131578368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (9100862263680371183243621024542773263946835593095169214974831926767630964616703716009896046359327834429933327883492996021768475975648965599637022045043565789184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (1438477418723415861893517805861154099896280220827990618448105854717026311361169792521373426553406739445471738349089970936960736692732538948913 : Int) * (9100862263680371183243621024542773263946835593095169214974831926767630964616703716009896046359327834429933327883492996021768475975648965599637022045043565789184 : Int) = (1438477418723415861893517805861154099896280220827990618448105854717026311361169792521373426553406739445471738349089970936960736692732538948913 : Int) * 1 * 18201724527360742366487242049085546527893671186190338429949663853535261929233407432019792092718655668859866655766985992043536951951297931199274044090087131578368 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G023082F01LogY) * q11EdgeS003G023082F01LogP6) / ((1 : Rat) - (q11EdgeS003G023082F01LogY ^ 2)))) = N3.frac (1438477418723415861893517805861154099896280220827990618448105854717026311361169792521373426553406739445471738349089970936960736692732538948913) (9100862263680371183243621024542773263946835593095169214974831926767630964616703716009896046359327834429933327883492996021768475975648965599637022045043565789184) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge61 : (q11EdgeS003G023082F01LogK : Rat) = (4 : Rat) := by simp only [q11EdgeS003G023082F01LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS003G023082F01LogK : Rat) = N3.frac (4) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (4 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G023082F01LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((64209438209 : Int) * 1099511627776 - (1027351011343 : Int) * 68719476736) * (1099511627776 : Int) = (1 : Int) * 68719476736 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS003G023082F01LogUp - q11EdgeS003G023082F01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1027351011343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1027351011343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (1027351011343 : Int) = (1 : Int) * 1099511627776 * (1027351011343 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G023082F01LogUp - q11EdgeS003G023082F01LogDown) / q11EdgeS003G023082F01LogDown) = N3.frac (1) (1027351011343) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (1550938568616111148179172569179665866747846425606520765210355995453933290913299537653325605773148621351946623747863171366409416276305952815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (9100862263680371183243621024542773263946835593095169214974831926767630964616703716009896046359327834429933327883492996021768475975648965599637022045043565789184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (3503831971516942905548794094448967706619531703341640147765310291805537921377430930663809977848341216255524331235144803468380863250624851755860253487341772828835840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-105281510954955290780066201982426974952632748612694683834637087405763588185760240636775833998365208244499069318961897380766468591948683672 : Int) * 9100862263680371183243621024542773263946835593095169214974831926767630964616703716009896046359327834429933327883492996021768475975648965599637022045043565789184 - (1438477418723415861893517805861154099896280220827990618448105854717026311361169792521373426553406739445471738349089970936960736692732538948913 : Int) * 1550938568616111148179172569179665866747846425606520765210355995453933290913299537653325605773148621351946623747863171366409416276305952815) * (3503831971516942905548794094448967706619531703341640147765310291805537921377430930663809977848341216255524331235144803468380863250624851755860253487341772828835840 : Int) = (-237848701140200405017548522377318232924180739391177066963040375361076315387385373845070600848163401813418872102958525220251346851849356124404928675311821806917297 : Int) * 1550938568616111148179172569179665866747846425606520765210355995453933290913299537653325605773148621351946623747863171366409416276305952815 * 9100862263680371183243621024542773263946835593095169214974831926767630964616703716009896046359327834429933327883492996021768475975648965599637022045043565789184 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G023082F01LogY * q11EdgeS003G023082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS003G023082F01LogY) * q11EdgeS003G023082F01LogP6) / ((1 : Rat) - (q11EdgeS003G023082F01LogY ^ 2))))) = N3.frac (-237848701140200405017548522377318232924180739391177066963040375361076315387385373845070600848163401813418872102958525220251346851849356124404928675311821806917297) (3503831971516942905548794094448967706619531703341640147765310291805537921377430930663809977848341216255524331235144803468380863250624851755860253487341772828835840) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (4 : Int) * (693147180559945309417 : Int) * (250000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G023082F01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (3503831971516942905548794094448967706619531703341640147765310291805537921377430930663809977848341216255524331235144803468380863250624851755860253487341772828835840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (334151456023878374628905686802765627538636370023883833672076253109506408822768300119763372216066476464798386691584091517294012379705891776643777226194550784000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-237848701140200405017548522377318232924180739391177066963040375361076315387385373845070600848163401813418872102958525220251346851849356124404928675311821806917297 : Int) * 250000000000000000000 + (693147180559945309417 : Int) * 3503831971516942905548794094448967706619531703341640147765310291805537921377430930663809977848341216255524331235144803468380863250624851755860253487341772828835840) * (334151456023878374628905686802765627538636370023883833672076253109506408822768300119763372216066476464798386691584091517294012379705891776643777226194550784000000000000000000000 : Int) = (903781538745007886270140676299693518421478306901311774055795204982922711251467938519645822639653275498319042140075907859701054602842745761972064226163133797744942935334399341087 : Int) * 3503831971516942905548794094448967706619531703341640147765310291805537921377430930663809977848341216255524331235144803468380863250624851755860253487341772828835840 * 250000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G023082F01LogY * q11EdgeS003G023082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS003G023082F01LogY) * q11EdgeS003G023082F01LogP6) / ((1 : Rat) - (q11EdgeS003G023082F01LogY ^ 2))))) + ((q11EdgeS003G023082F01LogK : Rat) * L2.lo)) = N3.frac (903781538745007886270140676299693518421478306901311774055795204982922711251467938519645822639653275498319042140075907859701054602842745761972064226163133797744942935334399341087) (334151456023878374628905686802765627538636370023883833672076253109506408822768300119763372216066476464798386691584091517294012379705891776643777226194550784000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (1550938568616111148179172569179665866747846425606520765210355995453933290913299537653325605773148621351946623747863171366409416276305952815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (9100862263680371183243621024542773263946835593095169214974831926767630964616703716009896046359327834429933327883492996021768475975648965599637022045043565789184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (3503831971516942905548794094448967706619531703341640147765310291805537921377430930663809977848341216255524331235144803468380863250624851755860253487341772828835840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-105281510954955290780066201982426974952632748612694683834637087405763588185760240636775833998365208244499069318961897380766468591948683672 : Int) * 9100862263680371183243621024542773263946835593095169214974831926767630964616703716009896046359327834429933327883492996021768475975648965599637022045043565789184 + (1438477418723415861893517805861154099896280220827990618448105854717026311361169792521373426553406739445471738349089970936960736692732538948913 : Int) * 1550938568616111148179172569179665866747846425606520765210355995453933290913299537653325605773148621351946623747863171366409416276305952815) * (3503831971516942905548794094448967706619531703341640147765310291805537921377430930663809977848341216255524331235144803468380863250624851755860253487341772828835840 : Int) = (-237848701140200403909920909960288019266172028878088410042904605323523539182343865712960341100062661571961333656835335847238108323050078502945161421907766816254287 : Int) * 1550938568616111148179172569179665866747846425606520765210355995453933290913299537653325605773148621351946623747863171366409416276305952815 * 9100862263680371183243621024542773263946835593095169214974831926767630964616703716009896046359327834429933327883492996021768475975648965599637022045043565789184 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G023082F01LogY * q11EdgeS003G023082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS003G023082F01LogY) * q11EdgeS003G023082F01LogP6) / ((1 : Rat) - (q11EdgeS003G023082F01LogY ^ 2))))) = N3.frac (-237848701140200403909920909960288019266172028878088410042904605323523539182343865712960341100062661571961333656835335847238108323050078502945161421907766816254287) (3503831971516942905548794094448967706619531703341640147765310291805537921377430930663809977848341216255524331235144803468380863250624851755860253487341772828835840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (3503831971516942905548794094448967706619531703341640147765310291805537921377430930663809977848341216255524331235144803468380863250624851755860253487341772828835840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1027351011343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (3503831971516942905548794094448967706619531703341640147765310291805537921377430930663809977848341216255524331235144803468380863250624851755860253487341772828835840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-237848701140200403909920909960288019266172028878088410042904605323523539182343865712960341100062661571961333656835335847238108323050078502945161421907766816254287 : Int) * 1027351011343 + (1 : Int) * 3503831971516942905548794094448967706619531703341640147765310291805537921377430930663809977848341216255524331235144803468380863250624851755860253487341772828835840) * (3503831971516942905548794094448967706619531703341640147765310291805537921377430930663809977848341216255524331235144803468380863250624851755860253487341772828835840 : Int) = (-237848701136789853929601550287901174526092944105792988973382427454250771919115875615532744051398109091994581849524437643111547416348473600108331128388128217475407 : Int) * 3503831971516942905548794094448967706619531703341640147765310291805537921377430930663809977848341216255524331235144803468380863250624851755860253487341772828835840 * 1027351011343 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G023082F01LogY * q11EdgeS003G023082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS003G023082F01LogY) * q11EdgeS003G023082F01LogP6) / ((1 : Rat) - (q11EdgeS003G023082F01LogY ^ 2))))) + ((q11EdgeS003G023082F01LogUp - q11EdgeS003G023082F01LogDown) / q11EdgeS003G023082F01LogDown)) = N3.frac (-237848701136789853929601550287901174526092944105792988973382427454250771919115875615532744051398109091994581849524437643111547416348473600108331128388128217475407) (3503831971516942905548794094448967706619531703341640147765310291805537921377430930663809977848341216255524331235144803468380863250624851755860253487341772828835840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (4 : Int) * (693147180559945309418 : Int) * (125000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G023082F01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (125000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (3503831971516942905548794094448967706619531703341640147765310291805537921377430930663809977848341216255524331235144803468380863250624851755860253487341772828835840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (334151456023878374628905686802765627538636370023883833672076253109506408822768300119763372216066476464798386691584091517294012379705891776643777226194550784000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-237848701136789853929601550287901174526092944105792988973382427454250771919115875615532744051398109091994581849524437643111547416348473600108331128388128217475407 : Int) * 125000000000000000000 + (346573590279972654709 : Int) * 3503831971516942905548794094448967706619531703341640147765310291805537921377430930663809977848341216255524331235144803468380863250624851755860253487341772828835840) * (334151456023878374628905686802765627538636370023883833672076253109506408822768300119763372216066476464798386691584091517294012379705891776643777226194550784000000000000000000000 : Int) = (903781538745333141769213924206901468061779341033618821786826248485748648909714049378254069298195433286031094501070957569227297503733235505983954732900479779005751023059978325473 : Int) * 3503831971516942905548794094448967706619531703341640147765310291805537921377430930663809977848341216255524331235144803468380863250624851755860253487341772828835840 * 125000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G023082F01LogY * q11EdgeS003G023082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS003G023082F01LogY) * q11EdgeS003G023082F01LogP6) / ((1 : Rat) - (q11EdgeS003G023082F01LogY ^ 2))))) + ((q11EdgeS003G023082F01LogUp - q11EdgeS003G023082F01LogDown) / q11EdgeS003G023082F01LogDown)) + ((q11EdgeS003G023082F01LogK : Rat) * L2.hi)) = N3.frac (903781538745333141769213924206901468061779341033618821786826248485748648909714049378254069298195433286031094501070957569227297503733235505983954732900479779005751023059978325473) (334151456023878374628905686802765627538636370023883833672076253109506408822768300119763372216066476464798386691584091517294012379705891776643777226194550784000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (334151456023878374628905686802765627538636370023883833672076253109506408822768300119763372216066476464798386691584091517294012379705891776643777226194550784000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (2973855995253 : Int) * 334151456023878374628905686802765627538636370023883833672076253109506408822768300119763372216066476464798386691584091517294012379705891776643777226194550784000000000000000000000 ≤ (903781538745007886270140676299693518421478306901311774055795204982922711251467938519645822639653275498319042140075907859701054602842745761972064226163133797744942935334399341087 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 291747311771150493675442052705688373493569716432271950990619124885219911932967829057906503375040300522441616716678732247516860840341274093433525322251536549756926405789207232512 rfl
  have hInt115 : (903781538745007886270140676299693518421478306901311774055795204982922711251467938519645822639653275498319042140075907859701054602842745761972064226163133797744942935334399341087 : Int) * 1099511627776 < ((2973855995253 : Int)+1) * 334151456023878374628905686802765627538636370023883833672076253109506408822768300119763372216066476464798386691584091517294012379705891776643777226194550784000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 42404144252727880953463634097077254045066653591611882681457128224286496889800471061856868841026175942356769974905359269777151539364617683210251903943014234243073594210792767487 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G023082F01LogY * q11EdgeS003G023082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS003G023082F01LogY) * q11EdgeS003G023082F01LogP6) / ((1 : Rat) - (q11EdgeS003G023082F01LogY ^ 2))))) + ((q11EdgeS003G023082F01LogK : Rat) * L2.lo))) = N3.frac (2973855995253) 1099511627776 := root129_rdn_cert (2973855995253 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (334151456023878374628905686802765627538636370023883833672076253109506408822768300119763372216066476464798386691584091517294012379705891776643777226194550784000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((2973855995255 : Int)-1) * 334151456023878374628905686802765627538636370023883833672076253109506408822768300119763372216066476464798386691584091517294012379705891776643777226194550784000000000000000000000 < (903781538745333141769213924206901468061779341033618821786826248485748648909714049378254069298195433286031094501070957569227297503733235505983954732900479779005751023059978325473 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 315218058976394184955934478237746475423991147391258185898558442387392442479901794369143895445687566269054307224329946477889466816982662078650522842220079094054081120096955138047 rfl
  have hInt119 : (903781538745333141769213924206901468061779341033618821786826248485748648909714049378254069298195433286031094501070957569227297503733235505983954732900479779005751023059978325473 : Int) * 1099511627776 ≤ (2973855995255 : Int) * 334151456023878374628905686802765627538636370023883833672076253109506408822768300119763372216066476464798386691584091517294012379705891776643777226194550784000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 18933397047484189672971208565019152114645222632625647773517810722113966342866505750619476770378910195744079467254145039404545562723229697993254383974471689945918879903044861952 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G023082F01LogY * q11EdgeS003G023082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS003G023082F01LogY) * q11EdgeS003G023082F01LogP6) / ((1 : Rat) - (q11EdgeS003G023082F01LogY ^ 2))))) + ((q11EdgeS003G023082F01LogUp - q11EdgeS003G023082F01LogDown) / q11EdgeS003G023082F01LogDown)) + ((q11EdgeS003G023082F01LogK : Rat) * L2.hi))) = N3.frac (2973855995255) 1099511627776 := root129_rup_cert (2973855995255 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G023082F01LogPositive.lo = N3.frac (2973855995253) (1099511627776) := rfl
  have hBridge122 : q11EdgeS003G023082F01LogPositive.hi = N3.frac (2973855995255) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (2973855995253 : Int) * 1099511627776 = (2973855995253 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G023082F01LogY * q11EdgeS003G023082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS003G023082F01LogY) * q11EdgeS003G023082F01LogP6) / ((1 : Rat) - (q11EdgeS003G023082F01LogY ^ 2))))) + ((q11EdgeS003G023082F01LogK : Rat) * L2.lo))) = q11EdgeS003G023082F01LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (2973855995255 : Int) * 1099511627776 = (2973855995255 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G023082F01LogY * q11EdgeS003G023082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS003G023082F01LogY) * q11EdgeS003G023082F01LogP6) / ((1 : Rat) - (q11EdgeS003G023082F01LogY ^ 2))))) + ((q11EdgeS003G023082F01LogUp - q11EdgeS003G023082F01LogDown) / q11EdgeS003G023082F01LogDown)) + ((q11EdgeS003G023082F01LogK : Rat) * L2.hi))) = q11EdgeS003G023082F01LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G023082F01LogValue : QI := ⟨((2973855995253 : Rat) / 1099511627776), ((2973855995255 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G023082F01LogValue_exact : logI q11EdgeS003G023082F01LogArgument = q11EdgeS003G023082F01LogValue := by
  refine q11LogI082_exact q11EdgeS003G023082F01LogArgument q11EdgeS003G023082F01LogK q11EdgeS003G023082F01LogPositive q11EdgeS003G023082F01LogValue q11EdgeS003G023082F01LogK_exact q11EdgeS003G023082F01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G023082F01LogArgument = N3.frac (390023380596214385881244531190201559859193161) (26088651622897043640572477753245104025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (26088651622897043640572477753245104025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26088651622897043640572477753245104024999999 rfl
  have hInt7 : (0 : Int) * 26088651622897043640572477753245104025000000 < (390023380596214385881244531190201559859193161 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 390023380596214385881244531190201559859193160 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G023082F01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G023082F01LogPositive.lo = N3.frac (2973855995253) (1099511627776) := rfl
  have hBridge10 : q11EdgeS003G023082F01LogPositive.hi = N3.frac (2973855995255) (1099511627776) := rfl
  have hBridge11 : q11EdgeS003G023082F01LogValue.lo = N3.frac (2973855995253) (1099511627776) := rfl
  have hBridge12 : q11EdgeS003G023082F01LogValue.hi = N3.frac (2973855995255) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2973855995253 : Int) * 1099511627776 = (2973855995253 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS003G023082F01LogPositive.lo = q11EdgeS003G023082F01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2973855995255 : Int) * 1099511627776 = (2973855995255 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS003G023082F01LogPositive.hi = q11EdgeS003G023082F01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G023082F01AtanMagnitude : Rat := ((19677380374943027651869 : Rat) / 1680500573050000000000)
def q11EdgeS003G023082F01AtanReduced : Rat := ((1680500573050000000000 : Rat) / 19677380374943027651869)
def q11EdgeS003G023082F01AtanRatio : Rat := ((1680500573050000000000 : Rat) / 19677380374943027651869)
def q11EdgeS003G023082F01AtanDown : Rat := ((46950607381 : Rat) / 549755813888)
def q11EdgeS003G023082F01AtanUp : Rat := ((93901214763 : Rat) / 1099511627776)
def q11EdgeS003G023082F01AtanIndex : Nat := 0
theorem q11EdgeS003G023082F01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G023082F01AtanArgument = q11EdgeS003G023082F01AtanMagnitude := by
  have hBridge1 : q11EdgeS003G023082F01AtanArgument = N3.frac (19677380374943027651869) (1680500573050000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1680500573050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1680500573049999999999 rfl
  have hInt5 : (0 : Int) * 1680500573050000000000 ≤ (19677380374943027651869 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19677380374943027651869 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G023082F01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G023082F01AtanMagnitude = N3.frac (19677380374943027651869) (1680500573050000000000) := rfl
  have hInt8 : (1680500573050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1680500573050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (19677380374943027651869 : Int) * 1680500573050000000000 = (19677380374943027651869 : Int) * 1680500573050000000000 := rfl
  have hBridge11 : q11EdgeS003G023082F01AtanArgument = q11EdgeS003G023082F01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G023082F01AtanReduced_exact : q11AtanPArg082 q11EdgeS003G023082F01AtanMagnitude = q11EdgeS003G023082F01AtanReduced := by
  have hBridge1 : q11EdgeS003G023082F01AtanMagnitude = N3.frac (19677380374943027651869) (1680500573050000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1680500573050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1680500573049999999999 rfl
  have hInt5 : (1 : Int) * 1680500573050000000000 < (19677380374943027651869 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17996879801893027651868 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G023082F01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1680500573050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (19677380374943027651869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (19677380374943027651869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 1680500573050000000000 * (19677380374943027651869 : Int) = (1680500573050000000000 : Int) * 1 * (19677380374943027651869 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G023082F01AtanMagnitude) = N3.frac (1680500573050000000000) (19677380374943027651869) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G023082F01AtanReduced = N3.frac (1680500573050000000000) (19677380374943027651869) := rfl
  have hInt14 : (19677380374943027651869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (19677380374943027651869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1680500573050000000000 : Int) * 19677380374943027651869 = (1680500573050000000000 : Int) * 19677380374943027651869 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G023082F01AtanMagnitude) = q11EdgeS003G023082F01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G023082F01AtanIndex_exact : atIdx q11EdgeS003G023082F01AtanReduced = q11EdgeS003G023082F01AtanIndex := by
  have hBridge1 : q11EdgeS003G023082F01AtanReduced = N3.frac (1680500573050000000000) (19677380374943027651869) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (19677380374943027651869 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19677380374943027651868 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (1680500573050000000000 : Int) * 8 < (1 : Int) * 19677380374943027651869 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6233375790543027651868 rfl
  have hBridge13 : q11EdgeS003G023082F01AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS003G023082F01AtanIndex]
theorem q11EdgeS003G023082F01AtanRatio_exact : (q11EdgeS003G023082F01AtanReduced - (q11EdgeS003G023082F01AtanIndex : Rat) / 4) / (1 + q11EdgeS003G023082F01AtanReduced * ((q11EdgeS003G023082F01AtanIndex : Rat) / 4)) = q11EdgeS003G023082F01AtanRatio := by
  have hBridge1 : q11EdgeS003G023082F01AtanReduced = N3.frac (1680500573050000000000) (19677380374943027651869) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS003G023082F01AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS003G023082F01AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS003G023082F01AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G023082F01AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (19677380374943027651869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (19677380374943027651869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1680500573050000000000 : Int) * 1 - (0 : Int) * 19677380374943027651869) * (19677380374943027651869 : Int) = (1680500573050000000000 : Int) * 19677380374943027651869 * 1 := rfl
  have hBridge16 : (q11EdgeS003G023082F01AtanReduced - ((q11EdgeS003G023082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (1680500573050000000000) (19677380374943027651869) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (19677380374943027651869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1680500573050000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 19677380374943027651869 * 1 := rfl
  have hBridge22 : (q11EdgeS003G023082F01AtanReduced * ((q11EdgeS003G023082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G023082F01AtanReduced * ((q11EdgeS003G023082F01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (19677380374943027651869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (19677380374943027651869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1680500573050000000000 : Int) * 1 * (19677380374943027651869 : Int) = (1680500573050000000000 : Int) * 19677380374943027651869 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G023082F01AtanReduced - ((q11EdgeS003G023082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G023082F01AtanReduced * ((q11EdgeS003G023082F01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (1680500573050000000000) (19677380374943027651869) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G023082F01AtanRatio = N3.frac (1680500573050000000000) (19677380374943027651869) := rfl
  have hInt35 : (19677380374943027651869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (19677380374943027651869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (1680500573050000000000 : Int) * 19677380374943027651869 = (1680500573050000000000 : Int) * 19677380374943027651869 := rfl
  have hBridge38 : ((q11EdgeS003G023082F01AtanReduced - ((q11EdgeS003G023082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G023082F01AtanReduced * ((q11EdgeS003G023082F01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G023082F01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G023082F01AtanDown_exact : rdn q11EdgeS003G023082F01AtanRatio = q11EdgeS003G023082F01AtanDown := by
  have hBridge1 : q11EdgeS003G023082F01AtanRatio = N3.frac (1680500573050000000000) (19677380374943027651869) := rfl
  have hInt2 : 0 < (19677380374943027651869 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (93901214762 : Int) * 19677380374943027651869 ≤ (1680500573050000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11616973984144460309822 rfl
  have hInt4 : (1680500573050000000000 : Int) * 1099511627776 < ((93901214762 : Int)+1) * 19677380374943027651869 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8060406390798567342046 rfl
  have hBridge5 : (rdn q11EdgeS003G023082F01AtanRatio) = N3.frac (93901214762) 1099511627776 := root129_rdn_cert (93901214762 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G023082F01AtanDown = N3.frac (46950607381) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (93901214762 : Int) * 549755813888 = (46950607381 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G023082F01AtanRatio) = q11EdgeS003G023082F01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G023082F01AtanUp_exact : rup q11EdgeS003G023082F01AtanRatio = q11EdgeS003G023082F01AtanUp := by
  have hBridge1 : q11EdgeS003G023082F01AtanRatio = N3.frac (1680500573050000000000) (19677380374943027651869) := rfl
  have hInt2 : 0 < (19677380374943027651869 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((93901214763 : Int)-1) * 19677380374943027651869 < (1680500573050000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11616973984144460309821 rfl
  have hInt4 : (1680500573050000000000 : Int) * 1099511627776 ≤ (93901214763 : Int) * 19677380374943027651869 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8060406390798567342047 rfl
  have hBridge5 : (rup q11EdgeS003G023082F01AtanRatio) = N3.frac (93901214763) 1099511627776 := root129_rup_cert (93901214763 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G023082F01AtanUp = N3.frac (93901214763) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (93901214763 : Int) * 1099511627776 = (93901214763 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G023082F01AtanRatio) = q11EdgeS003G023082F01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G023082F01AtanH0 : Rat := ((8716638024235274386698031927454229082999069005549508520272360926938772317010921400010001084740140743735196270821593419837 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS003G023082F01AtanH1 : Rat := ((9595018215613989522869890446926788704566714359656667063568838175893045210409947888678857572548443 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS003G023082F01AtanH2 : Rat := ((19032532339105555639561958056736283836844738361841182470068354483123824717 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS003G023082F01AtanH3 : Rat := ((8992048047897850722409901707757433323734761368719 : Rat) / (693 * 2 ^ 156))
def q11EdgeS003G023082F01AtanH4 : Rat := ((3304706768139226925329535 : Rat) / (99 * 2 ^ 78))
def q11EdgeS003G023082F01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G023082F01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G023082F01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G023082F01AtanP1 : Rat := ((2204359533444811679161 : Rat) / (1 * 2 ^ 78))
def q11EdgeS003G023082F01AtanP2 : Rat := ((4859200952689027819894433013544028401663921 : Rat) / (1 * 2 ^ 156))
def q11EdgeS003G023082F01AtanP3 : Rat := ((10711425944984169794432837849863582952941170047457296666401250281 : Rat) / (1 * 2 ^ 234))
def q11EdgeS003G023082F01AtanP4 : Rat := ((23611833898613955581245786214415218625488415730368131009448235048664946561481433094241 : Rat) / (1 * 2 ^ 312))
def q11EdgeS003G023082F01AtanP5 : Rat := ((52048971156525047956870799470428375123664204976780571784848824574543197263841635075084725127827015168811801 : Rat) / (1 * 2 ^ 390))
def q11EdgeS003G023082F01AtanP6 : Rat := ((114734645774880014875746682405421892917118999234170173105954190566199270486388505469529243065542355360756762801626728080002578961 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS003G023082F01AtanH6_exact : hsum (-q11EdgeS003G023082F01AtanDown ^ 2) 6 0 = q11EdgeS003G023082F01AtanH6 := by
  have hBridge1 : q11EdgeS003G023082F01AtanDown = N3.frac (46950607381) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (46950607381 : Int) * (46950607381 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2204359533444811679161 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G023082F01AtanDown * q11EdgeS003G023082F01AtanDown) = N3.frac (2204359533444811679161) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G023082F01AtanDown ^ 2) = (q11EdgeS003G023082F01AtanDown * q11EdgeS003G023082F01AtanDown) := pow_two q11EdgeS003G023082F01AtanDown
  have hBridge8 : (q11EdgeS003G023082F01AtanDown ^ 2) = N3.frac (2204359533444811679161) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G023082F01AtanDown ^ 2)) = N3.frac (-2204359533444811679161) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2204359533444811679161) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G023082F01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G023082F01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G023082F01AtanH5_exact : hsum (-q11EdgeS003G023082F01AtanDown ^ 2) 5 1 = q11EdgeS003G023082F01AtanH5 := by
  have hBridge1 : q11EdgeS003G023082F01AtanDown = N3.frac (46950607381) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (46950607381 : Int) * (46950607381 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2204359533444811679161 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G023082F01AtanDown * q11EdgeS003G023082F01AtanDown) = N3.frac (2204359533444811679161) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G023082F01AtanDown ^ 2) = (q11EdgeS003G023082F01AtanDown * q11EdgeS003G023082F01AtanDown) := pow_two q11EdgeS003G023082F01AtanDown
  have hBridge8 : (q11EdgeS003G023082F01AtanDown ^ 2) = N3.frac (2204359533444811679161) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G023082F01AtanDown ^ 2)) = N3.frac (-2204359533444811679161) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2204359533444811679161) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G023082F01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G023082F01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-2204359533444811679161 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G023082F01AtanDown ^ 2)) * q11EdgeS003G023082F01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G023082F01AtanDown ^ 2)) * q11EdgeS003G023082F01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G023082F01AtanDown ^ 2)) * q11EdgeS003G023082F01AtanH6)) = q11EdgeS003G023082F01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G023082F01AtanDown ^ 2) 5 0 q11EdgeS003G023082F01AtanH6 q11EdgeS003G023082F01AtanH5 q11EdgeS003G023082F01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_da05f7d80683f47b : q11EdgeS003G023082F01AtanH4 = N3.frac (3304706768139226925329535) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS003G023082F01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G023082F01AtanH4_exact : hsum (-q11EdgeS003G023082F01AtanDown ^ 2) 4 2 = q11EdgeS003G023082F01AtanH4 := by
  have hBridge1 : q11EdgeS003G023082F01AtanDown = N3.frac (46950607381) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (46950607381 : Int) * (46950607381 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2204359533444811679161 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G023082F01AtanDown * q11EdgeS003G023082F01AtanDown) = N3.frac (2204359533444811679161) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G023082F01AtanDown ^ 2) = (q11EdgeS003G023082F01AtanDown * q11EdgeS003G023082F01AtanDown) := pow_two q11EdgeS003G023082F01AtanDown
  have hBridge8 : (q11EdgeS003G023082F01AtanDown ^ 2) = N3.frac (2204359533444811679161) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G023082F01AtanDown ^ 2)) = N3.frac (-2204359533444811679161) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2204359533444811679161) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G023082F01AtanH4 = N3.frac (3304706768139226925329535) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_da05f7d80683f47b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G023082F01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-2204359533444811679161 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-2204359533444811679161 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G023082F01AtanDown ^ 2)) * q11EdgeS003G023082F01AtanH5) = N3.frac (-2204359533444811679161) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-2204359533444811679161 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3304706768139226925329535 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G023082F01AtanDown ^ 2)) * q11EdgeS003G023082F01AtanH5)) = N3.frac (3304706768139226925329535) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3304706768139226925329535 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3304706768139226925329535 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G023082F01AtanDown ^ 2)) * q11EdgeS003G023082F01AtanH5)) = q11EdgeS003G023082F01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G023082F01AtanDown ^ 2) 4 1 q11EdgeS003G023082F01AtanH5 q11EdgeS003G023082F01AtanH4 q11EdgeS003G023082F01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_284b10b2c9d127f3 : q11EdgeS003G023082F01AtanH3 = N3.frac (8992048047897850722409901707757433323734761368719) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS003G023082F01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G023082F01AtanH3_exact : hsum (-q11EdgeS003G023082F01AtanDown ^ 2) 3 3 = q11EdgeS003G023082F01AtanH3 := by
  have hBridge1 : q11EdgeS003G023082F01AtanDown = N3.frac (46950607381) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (46950607381 : Int) * (46950607381 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2204359533444811679161 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G023082F01AtanDown * q11EdgeS003G023082F01AtanDown) = N3.frac (2204359533444811679161) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G023082F01AtanDown ^ 2) = (q11EdgeS003G023082F01AtanDown * q11EdgeS003G023082F01AtanDown) := pow_two q11EdgeS003G023082F01AtanDown
  have hBridge8 : (q11EdgeS003G023082F01AtanDown ^ 2) = N3.frac (2204359533444811679161) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G023082F01AtanDown ^ 2)) = N3.frac (-2204359533444811679161) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2204359533444811679161) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G023082F01AtanH3 = N3.frac (8992048047897850722409901707757433323734761368719) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_284b10b2c9d127f3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G023082F01AtanH4 = N3.frac (3304706768139226925329535) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_da05f7d80683f47b
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-2204359533444811679161 : Int) * (3304706768139226925329535 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-7284761869587297710771170667795408626617320135 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G023082F01AtanDown ^ 2)) * q11EdgeS003G023082F01AtanH4) = N3.frac (-7284761869587297710771170667795408626617320135) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-7284761869587297710771170667795408626617320135 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (8992048047897850722409901707757433323734761368719 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G023082F01AtanDown ^ 2)) * q11EdgeS003G023082F01AtanH4)) = N3.frac (8992048047897850722409901707757433323734761368719) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (8992048047897850722409901707757433323734761368719 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (8992048047897850722409901707757433323734761368719 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G023082F01AtanDown ^ 2)) * q11EdgeS003G023082F01AtanH4)) = q11EdgeS003G023082F01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G023082F01AtanDown ^ 2) 3 2 q11EdgeS003G023082F01AtanH4 q11EdgeS003G023082F01AtanH3 q11EdgeS003G023082F01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_c79da31501582c0e : q11EdgeS003G023082F01AtanH2 = N3.frac (19032532339105555639561958056736283836844738361841182470068354483123824717) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS003G023082F01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G023082F01AtanH2_exact : hsum (-q11EdgeS003G023082F01AtanDown ^ 2) 2 4 = q11EdgeS003G023082F01AtanH2 := by
  have hBridge1 : q11EdgeS003G023082F01AtanDown = N3.frac (46950607381) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (46950607381 : Int) * (46950607381 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2204359533444811679161 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G023082F01AtanDown * q11EdgeS003G023082F01AtanDown) = N3.frac (2204359533444811679161) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G023082F01AtanDown ^ 2) = (q11EdgeS003G023082F01AtanDown * q11EdgeS003G023082F01AtanDown) := pow_two q11EdgeS003G023082F01AtanDown
  have hBridge8 : (q11EdgeS003G023082F01AtanDown ^ 2) = N3.frac (2204359533444811679161) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G023082F01AtanDown ^ 2)) = N3.frac (-2204359533444811679161) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2204359533444811679161) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G023082F01AtanH2 = N3.frac (19032532339105555639561958056736283836844738361841182470068354483123824717) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_c79da31501582c0e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G023082F01AtanH3 = N3.frac (8992048047897850722409901707757433323734761368719) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_284b10b2c9d127f3
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-2204359533444811679161 : Int) * (8992048047897850722409901707757433323734761368719 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-19821706839577435841437038699126143469947141803025812168432533049564759 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G023082F01AtanDown ^ 2)) * q11EdgeS003G023082F01AtanH3) = N3.frac (-19821706839577435841437038699126143469947141803025812168432533049564759) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-19821706839577435841437038699126143469947141803025812168432533049564759 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19032532339105555639561958056736283836844738361841182470068354483123824717 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G023082F01AtanDown ^ 2)) * q11EdgeS003G023082F01AtanH3)) = N3.frac (19032532339105555639561958056736283836844738361841182470068354483123824717) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19032532339105555639561958056736283836844738361841182470068354483123824717 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19032532339105555639561958056736283836844738361841182470068354483123824717 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G023082F01AtanDown ^ 2)) * q11EdgeS003G023082F01AtanH3)) = q11EdgeS003G023082F01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G023082F01AtanDown ^ 2) 2 3 q11EdgeS003G023082F01AtanH3 q11EdgeS003G023082F01AtanH2 q11EdgeS003G023082F01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_a198c9641ada829b : q11EdgeS003G023082F01AtanH1 = N3.frac (9595018215613989522869890446926788704566714359656667063568838175893045210409947888678857572548443) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS003G023082F01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G023082F01AtanH1_exact : hsum (-q11EdgeS003G023082F01AtanDown ^ 2) 1 5 = q11EdgeS003G023082F01AtanH1 := by
  have hBridge1 : q11EdgeS003G023082F01AtanDown = N3.frac (46950607381) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (46950607381 : Int) * (46950607381 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2204359533444811679161 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G023082F01AtanDown * q11EdgeS003G023082F01AtanDown) = N3.frac (2204359533444811679161) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G023082F01AtanDown ^ 2) = (q11EdgeS003G023082F01AtanDown * q11EdgeS003G023082F01AtanDown) := pow_two q11EdgeS003G023082F01AtanDown
  have hBridge8 : (q11EdgeS003G023082F01AtanDown ^ 2) = N3.frac (2204359533444811679161) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G023082F01AtanDown ^ 2)) = N3.frac (-2204359533444811679161) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2204359533444811679161) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G023082F01AtanH1 = N3.frac (9595018215613989522869890446926788704566714359656667063568838175893045210409947888678857572548443) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_a198c9641ada829b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G023082F01AtanH2 = N3.frac (19032532339105555639561958056736283836844738361841182470068354483123824717) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_c79da31501582c0e
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-2204359533444811679161 : Int) * (19032532339105555639561958056736283836844738361841182470068354483123824717 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-41954544107304012935773891455370249988456434569637425840665953148610193014426467870053405622437 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G023082F01AtanDown ^ 2)) * q11EdgeS003G023082F01AtanH2) = N3.frac (-41954544107304012935773891455370249988456434569637425840665953148610193014426467870053405622437) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-41954544107304012935773891455370249988456434569637425840665953148610193014426467870053405622437 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9595018215613989522869890446926788704566714359656667063568838175893045210409947888678857572548443 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G023082F01AtanDown ^ 2)) * q11EdgeS003G023082F01AtanH2)) = N3.frac (9595018215613989522869890446926788704566714359656667063568838175893045210409947888678857572548443) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9595018215613989522869890446926788704566714359656667063568838175893045210409947888678857572548443 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9595018215613989522869890446926788704566714359656667063568838175893045210409947888678857572548443 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G023082F01AtanDown ^ 2)) * q11EdgeS003G023082F01AtanH2)) = q11EdgeS003G023082F01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G023082F01AtanDown ^ 2) 1 4 q11EdgeS003G023082F01AtanH2 q11EdgeS003G023082F01AtanH1 q11EdgeS003G023082F01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_ade43fe534be29bc : q11EdgeS003G023082F01AtanH0 = N3.frac (8716638024235274386698031927454229082999069005549508520272360926938772317010921400010001084740140743735196270821593419837) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS003G023082F01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G023082F01AtanH0_exact : hsum (-q11EdgeS003G023082F01AtanDown ^ 2) 0 6 = q11EdgeS003G023082F01AtanH0 := by
  have hBridge1 : q11EdgeS003G023082F01AtanDown = N3.frac (46950607381) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (46950607381 : Int) * (46950607381 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2204359533444811679161 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G023082F01AtanDown * q11EdgeS003G023082F01AtanDown) = N3.frac (2204359533444811679161) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G023082F01AtanDown ^ 2) = (q11EdgeS003G023082F01AtanDown * q11EdgeS003G023082F01AtanDown) := pow_two q11EdgeS003G023082F01AtanDown
  have hBridge8 : (q11EdgeS003G023082F01AtanDown ^ 2) = N3.frac (2204359533444811679161) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G023082F01AtanDown ^ 2)) = N3.frac (-2204359533444811679161) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2204359533444811679161) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G023082F01AtanH0 = N3.frac (8716638024235274386698031927454229082999069005549508520272360926938772317010921400010001084740140743735196270821593419837) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_ade43fe534be29bc
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G023082F01AtanH1 = N3.frac (9595018215613989522869890446926788704566714359656667063568838175893045210409947888678857572548443) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_a198c9641ada829b
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-2204359533444811679161 : Int) * (9595018215613989522869890446926788704566714359656667063568838175893045210409947888678857572548443 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-21150869877165323416968005153618714415413975068908932811852618386758943036300025177226599943138148770081552308846096323 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G023082F01AtanDown ^ 2)) * q11EdgeS003G023082F01AtanH1) = N3.frac (-21150869877165323416968005153618714415413975068908932811852618386758943036300025177226599943138148770081552308846096323) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-21150869877165323416968005153618714415413975068908932811852618386758943036300025177226599943138148770081552308846096323 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8716638024235274386698031927454229082999069005549508520272360926938772317010921400010001084740140743735196270821593419837 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G023082F01AtanDown ^ 2)) * q11EdgeS003G023082F01AtanH1)) = N3.frac (8716638024235274386698031927454229082999069005549508520272360926938772317010921400010001084740140743735196270821593419837) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8716638024235274386698031927454229082999069005549508520272360926938772317010921400010001084740140743735196270821593419837 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8716638024235274386698031927454229082999069005549508520272360926938772317010921400010001084740140743735196270821593419837 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G023082F01AtanDown ^ 2)) * q11EdgeS003G023082F01AtanH1)) = q11EdgeS003G023082F01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G023082F01AtanDown ^ 2) 0 5 q11EdgeS003G023082F01AtanH1 q11EdgeS003G023082F01AtanH0 q11EdgeS003G023082F01AtanH1_exact hBridge33
theorem q11EdgeS003G023082F01AtanP0_exact : (q11EdgeS003G023082F01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G023082F01AtanP0 := by
  have hBridge1 : q11EdgeS003G023082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G023082F01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_8bc0c8df91e7d832 : q11EdgeS003G023082F01AtanP1 = N3.frac (2204359533444811679161) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS003G023082F01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G023082F01AtanP1_exact : (q11EdgeS003G023082F01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G023082F01AtanP1 := by
  have hBridge1 : q11EdgeS003G023082F01AtanP1 = N3.frac (2204359533444811679161) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_8bc0c8df91e7d832
  have hBridge2 : q11EdgeS003G023082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G023082F01AtanDown = N3.frac (46950607381) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (46950607381 : Int) * (46950607381 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2204359533444811679161 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G023082F01AtanDown * q11EdgeS003G023082F01AtanDown) = N3.frac (2204359533444811679161) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G023082F01AtanDown ^ 2) = (q11EdgeS003G023082F01AtanDown * q11EdgeS003G023082F01AtanDown) := pow_two q11EdgeS003G023082F01AtanDown
  have hBridge10 : (q11EdgeS003G023082F01AtanDown ^ 2) = N3.frac (2204359533444811679161) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (2204359533444811679161 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2204359533444811679161 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G023082F01AtanP0 * (q11EdgeS003G023082F01AtanDown ^ 2)) = N3.frac (2204359533444811679161) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2204359533444811679161 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (2204359533444811679161 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G023082F01AtanP0 * (q11EdgeS003G023082F01AtanDown ^ 2)) = q11EdgeS003G023082F01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G023082F01AtanDown ^ 2) 0 q11EdgeS003G023082F01AtanP0 q11EdgeS003G023082F01AtanP1 q11EdgeS003G023082F01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_9b6099ebef72de89 : q11EdgeS003G023082F01AtanP2 = N3.frac (4859200952689027819894433013544028401663921) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS003G023082F01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G023082F01AtanP2_exact : (q11EdgeS003G023082F01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G023082F01AtanP2 := by
  have hBridge1 : q11EdgeS003G023082F01AtanP2 = N3.frac (4859200952689027819894433013544028401663921) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_9b6099ebef72de89
  have hBridge2 : q11EdgeS003G023082F01AtanP1 = N3.frac (2204359533444811679161) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_8bc0c8df91e7d832
  have hBridge3 : q11EdgeS003G023082F01AtanDown = N3.frac (46950607381) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (46950607381 : Int) * (46950607381 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2204359533444811679161 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G023082F01AtanDown * q11EdgeS003G023082F01AtanDown) = N3.frac (2204359533444811679161) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G023082F01AtanDown ^ 2) = (q11EdgeS003G023082F01AtanDown * q11EdgeS003G023082F01AtanDown) := pow_two q11EdgeS003G023082F01AtanDown
  have hBridge10 : (q11EdgeS003G023082F01AtanDown ^ 2) = N3.frac (2204359533444811679161) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2204359533444811679161 : Int) * (2204359533444811679161 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (4859200952689027819894433013544028401663921 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G023082F01AtanP1 * (q11EdgeS003G023082F01AtanDown ^ 2)) = N3.frac (4859200952689027819894433013544028401663921) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4859200952689027819894433013544028401663921 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (4859200952689027819894433013544028401663921 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G023082F01AtanP1 * (q11EdgeS003G023082F01AtanDown ^ 2)) = q11EdgeS003G023082F01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G023082F01AtanDown ^ 2) 1 q11EdgeS003G023082F01AtanP1 q11EdgeS003G023082F01AtanP2 q11EdgeS003G023082F01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_06b510cd3ade3542 : q11EdgeS003G023082F01AtanP3 = N3.frac (10711425944984169794432837849863582952941170047457296666401250281) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS003G023082F01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G023082F01AtanP3_exact : (q11EdgeS003G023082F01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G023082F01AtanP3 := by
  have hBridge1 : q11EdgeS003G023082F01AtanP3 = N3.frac (10711425944984169794432837849863582952941170047457296666401250281) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_06b510cd3ade3542
  have hBridge2 : q11EdgeS003G023082F01AtanP2 = N3.frac (4859200952689027819894433013544028401663921) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_9b6099ebef72de89
  have hBridge3 : q11EdgeS003G023082F01AtanDown = N3.frac (46950607381) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (46950607381 : Int) * (46950607381 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2204359533444811679161 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G023082F01AtanDown * q11EdgeS003G023082F01AtanDown) = N3.frac (2204359533444811679161) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G023082F01AtanDown ^ 2) = (q11EdgeS003G023082F01AtanDown * q11EdgeS003G023082F01AtanDown) := pow_two q11EdgeS003G023082F01AtanDown
  have hBridge10 : (q11EdgeS003G023082F01AtanDown ^ 2) = N3.frac (2204359533444811679161) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4859200952689027819894433013544028401663921 : Int) * (2204359533444811679161 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (10711425944984169794432837849863582952941170047457296666401250281 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G023082F01AtanP2 * (q11EdgeS003G023082F01AtanDown ^ 2)) = N3.frac (10711425944984169794432837849863582952941170047457296666401250281) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10711425944984169794432837849863582952941170047457296666401250281 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (10711425944984169794432837849863582952941170047457296666401250281 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G023082F01AtanP2 * (q11EdgeS003G023082F01AtanDown ^ 2)) = q11EdgeS003G023082F01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G023082F01AtanDown ^ 2) 2 q11EdgeS003G023082F01AtanP2 q11EdgeS003G023082F01AtanP3 q11EdgeS003G023082F01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_7befb52802e3af61 : q11EdgeS003G023082F01AtanP4 = N3.frac (23611833898613955581245786214415218625488415730368131009448235048664946561481433094241) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS003G023082F01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G023082F01AtanP4_exact : (q11EdgeS003G023082F01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G023082F01AtanP4 := by
  have hBridge1 : q11EdgeS003G023082F01AtanP4 = N3.frac (23611833898613955581245786214415218625488415730368131009448235048664946561481433094241) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_7befb52802e3af61
  have hBridge2 : q11EdgeS003G023082F01AtanP3 = N3.frac (10711425944984169794432837849863582952941170047457296666401250281) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_06b510cd3ade3542
  have hBridge3 : q11EdgeS003G023082F01AtanDown = N3.frac (46950607381) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (46950607381 : Int) * (46950607381 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2204359533444811679161 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G023082F01AtanDown * q11EdgeS003G023082F01AtanDown) = N3.frac (2204359533444811679161) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G023082F01AtanDown ^ 2) = (q11EdgeS003G023082F01AtanDown * q11EdgeS003G023082F01AtanDown) := pow_two q11EdgeS003G023082F01AtanDown
  have hBridge10 : (q11EdgeS003G023082F01AtanDown ^ 2) = N3.frac (2204359533444811679161) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (10711425944984169794432837849863582952941170047457296666401250281 : Int) * (2204359533444811679161 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (23611833898613955581245786214415218625488415730368131009448235048664946561481433094241 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G023082F01AtanP3 * (q11EdgeS003G023082F01AtanDown ^ 2)) = N3.frac (23611833898613955581245786214415218625488415730368131009448235048664946561481433094241) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (23611833898613955581245786214415218625488415730368131009448235048664946561481433094241 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (23611833898613955581245786214415218625488415730368131009448235048664946561481433094241 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G023082F01AtanP3 * (q11EdgeS003G023082F01AtanDown ^ 2)) = q11EdgeS003G023082F01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G023082F01AtanDown ^ 2) 3 q11EdgeS003G023082F01AtanP3 q11EdgeS003G023082F01AtanP4 q11EdgeS003G023082F01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_9a56c1547b70834e : q11EdgeS003G023082F01AtanP5 = N3.frac (52048971156525047956870799470428375123664204976780571784848824574543197263841635075084725127827015168811801) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS003G023082F01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G023082F01AtanP5_exact : (q11EdgeS003G023082F01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G023082F01AtanP5 := by
  have hBridge1 : q11EdgeS003G023082F01AtanP5 = N3.frac (52048971156525047956870799470428375123664204976780571784848824574543197263841635075084725127827015168811801) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_9a56c1547b70834e
  have hBridge2 : q11EdgeS003G023082F01AtanP4 = N3.frac (23611833898613955581245786214415218625488415730368131009448235048664946561481433094241) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_7befb52802e3af61
  have hBridge3 : q11EdgeS003G023082F01AtanDown = N3.frac (46950607381) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (46950607381 : Int) * (46950607381 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2204359533444811679161 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G023082F01AtanDown * q11EdgeS003G023082F01AtanDown) = N3.frac (2204359533444811679161) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G023082F01AtanDown ^ 2) = (q11EdgeS003G023082F01AtanDown * q11EdgeS003G023082F01AtanDown) := pow_two q11EdgeS003G023082F01AtanDown
  have hBridge10 : (q11EdgeS003G023082F01AtanDown ^ 2) = N3.frac (2204359533444811679161) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (23611833898613955581245786214415218625488415730368131009448235048664946561481433094241 : Int) * (2204359533444811679161 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (52048971156525047956870799470428375123664204976780571784848824574543197263841635075084725127827015168811801 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G023082F01AtanP4 * (q11EdgeS003G023082F01AtanDown ^ 2)) = N3.frac (52048971156525047956870799470428375123664204976780571784848824574543197263841635075084725127827015168811801) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (52048971156525047956870799470428375123664204976780571784848824574543197263841635075084725127827015168811801 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (52048971156525047956870799470428375123664204976780571784848824574543197263841635075084725127827015168811801 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G023082F01AtanP4 * (q11EdgeS003G023082F01AtanDown ^ 2)) = q11EdgeS003G023082F01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G023082F01AtanDown ^ 2) 4 q11EdgeS003G023082F01AtanP4 q11EdgeS003G023082F01AtanP5 q11EdgeS003G023082F01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_66c1aba45fec73e4 : q11EdgeS003G023082F01AtanP6 = N3.frac (114734645774880014875746682405421892917118999234170173105954190566199270486388505469529243065542355360756762801626728080002578961) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS003G023082F01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G023082F01AtanP6_exact : (q11EdgeS003G023082F01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G023082F01AtanP6 := by
  have hBridge1 : q11EdgeS003G023082F01AtanP6 = N3.frac (114734645774880014875746682405421892917118999234170173105954190566199270486388505469529243065542355360756762801626728080002578961) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_66c1aba45fec73e4
  have hBridge2 : q11EdgeS003G023082F01AtanP5 = N3.frac (52048971156525047956870799470428375123664204976780571784848824574543197263841635075084725127827015168811801) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_9a56c1547b70834e
  have hBridge3 : q11EdgeS003G023082F01AtanDown = N3.frac (46950607381) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (46950607381 : Int) * (46950607381 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2204359533444811679161 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G023082F01AtanDown * q11EdgeS003G023082F01AtanDown) = N3.frac (2204359533444811679161) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G023082F01AtanDown ^ 2) = (q11EdgeS003G023082F01AtanDown * q11EdgeS003G023082F01AtanDown) := pow_two q11EdgeS003G023082F01AtanDown
  have hBridge10 : (q11EdgeS003G023082F01AtanDown ^ 2) = N3.frac (2204359533444811679161) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (52048971156525047956870799470428375123664204976780571784848824574543197263841635075084725127827015168811801 : Int) * (2204359533444811679161 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (114734645774880014875746682405421892917118999234170173105954190566199270486388505469529243065542355360756762801626728080002578961 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G023082F01AtanP5 * (q11EdgeS003G023082F01AtanDown ^ 2)) = N3.frac (114734645774880014875746682405421892917118999234170173105954190566199270486388505469529243065542355360756762801626728080002578961) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (114734645774880014875746682405421892917118999234170173105954190566199270486388505469529243065542355360756762801626728080002578961 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (114734645774880014875746682405421892917118999234170173105954190566199270486388505469529243065542355360756762801626728080002578961 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G023082F01AtanP5 * (q11EdgeS003G023082F01AtanDown ^ 2)) = q11EdgeS003G023082F01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G023082F01AtanDown ^ 2) 5 q11EdgeS003G023082F01AtanP5 q11EdgeS003G023082F01AtanP6 q11EdgeS003G023082F01AtanP5_exact hBridge19
def q11EdgeS003G023082F01AtanSeries : QI := ⟨((1607952593278118987687951087288072601712057555149649612341341931941344866844100215750464219433173033881626428738958220681824818638113109198276123853309228019 : Rat) / (45045 * 2 ^ 507)), ((1607952593295321743862513073413560976243588353713175416313683866115241643172137223867794424255000817669038045770058637150022752371277737431493703086209616909 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS003G023082F01AtanShifted : QI := ⟨((1607952593278118987687951087288072601712057555149649612341341931941344866844100215750464219433173033881626428738958220681824818638113109198276123853309228019 : Rat) / (45045 * 2 ^ 507)), ((1607952593295321743862513073413560976243588353713175416313683866115241643172137223867794424255000817669038045770058637150022752371277737431493703086209616909 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS003G023082F01AtanPositive : QI := ⟨((534793945677454268007333503155787449810525620424646197848943281403078237804113023595261024261490917057684102850097528909589207523673617261688215733459806663411344475882471 : Rat) / (859165191650390625 * 2 ^ 507)), ((534793945677782384543835004416209291799542478367140195316208697822886875089938617892858909904717900425513052470701957052782822784227763685186905416962202478483514684931097 : Rat) / (859165191650390625 * 2 ^ 507))⟩
def q11EdgeS003G023082F01AtanValue : QI := ⟨((816717455305 : Rat) / 549755813888), ((408358727653 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_af763c9131476ee2 : q11EdgeS003G023082F01AtanSeries.lo = N3.frac (1607952593278118987687951087288072601712057555149649612341341931941344866844100215750464219433173033881626428738958220681824818638113109198276123853309228019) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G023082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_3c9a7baae83f9fbe : q11EdgeS003G023082F01AtanSeries.hi = N3.frac (1607952593295321743862513073413560976243588353713175416313683866115241643172137223867794424255000817669038045770058637150022752371277737431493703086209616909) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G023082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G023082F01AtanSeries_exact : atser q11EdgeS003G023082F01AtanRatio = q11EdgeS003G023082F01AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G023082F01AtanRatio q11EdgeS003G023082F01AtanDown q11EdgeS003G023082F01AtanUp q11EdgeS003G023082F01AtanH0 q11EdgeS003G023082F01AtanP6 q11EdgeS003G023082F01AtanSeries
    q11EdgeS003G023082F01AtanDown_exact q11EdgeS003G023082F01AtanUp_exact q11EdgeS003G023082F01AtanH0_exact q11EdgeS003G023082F01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G023082F01AtanDown = N3.frac (46950607381) (549755813888) := rfl
  have hBridge5 : q11EdgeS003G023082F01AtanUp = N3.frac (93901214763) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G023082F01AtanH0 = N3.frac (8716638024235274386698031927454229082999069005549508520272360926938772317010921400010001084740140743735196270821593419837) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_ade43fe534be29bc
  have hBridge7 : q11EdgeS003G023082F01AtanP6 = N3.frac (114734645774880014875746682405421892917118999234170173105954190566199270486388505469529243065542355360756762801626728080002578961) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_66c1aba45fec73e4
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (46950607381 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 46950607381 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS003G023082F01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (46950607381 : Int) * (8716638024235274386698031927454229082999069005549508520272360926938772317010921400010001084740140743735196270821593419837 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (409251449558165930500664866031306184523920950868081084692821897066627525282131438140920410403018458469792535542319978951580084016897 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G023082F01AtanDown * q11EdgeS003G023082F01AtanH0) = N3.frac (409251449558165930500664866031306184523920950868081084692821897066627525282131438140920410403018458469792535542319978951580084016897) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (46950607381 : Int) * (114734645774880014875746682405421892917118999234170173105954190566199270486388505469529243065542355360756762801626728080002578961 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (5386861306774502090814621984830263960013478906699163476838460514645276038015047624931238550068395976368871385339722098199849042265361911141 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS003G023082F01AtanDown * q11EdgeS003G023082F01AtanP6) = N3.frac (5386861306774502090814621984830263960013478906699163476838460514645276038015047624931238550068395976368871385339722098199849042265361911141) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (5386861306774502090814621984830263960013478906699163476838460514645276038015047624931238550068395976368871385339722098199849042265361911141 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (5386861306774502090814621984830263960013478906699163476838460514645276038015047624931238550068395976368871385339722098199849042265361911141 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS003G023082F01AtanDown * q11EdgeS003G023082F01AtanP6) / (13 : Rat)) = N3.frac (5386861306774502090814621984830263960013478906699163476838460514645276038015047624931238550068395976368871385339722098199849042265361911141) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((409251449558165930500664866031306184523920950868081084692821897066627525282131438140920410403018458469792535542319978951580084016897 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (5386861306774502090814621984830263960013478906699163476838460514645276038015047624931238550068395976368871385339722098199849042265361911141 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1607952593278118987687951087288072601712057555149649612341341931941344866844100215750464219433173033881626428738958220681824818638113109198276123853309228019 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS003G023082F01AtanDown * q11EdgeS003G023082F01AtanH0) - ((q11EdgeS003G023082F01AtanDown * q11EdgeS003G023082F01AtanP6) / (13 : Rat))) = N3.frac (1607952593278118987687951087288072601712057555149649612341341931941344866844100215750464219433173033881626428738958220681824818638113109198276123853309228019) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((409251449558165930500664866031306184523920950868081084692821897066627525282131438140920410403018458469792535542319978951580084016897 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (5386861306774502090814621984830263960013478906699163476838460514645276038015047624931238550068395976368871385339722098199849042265361911141 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1607952593278156318636807034587561947042412428878892505750165357144239357375466707513407663713213807364778402723074456960525222912253634152139022811353435149 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS003G023082F01AtanDown * q11EdgeS003G023082F01AtanH0) + ((q11EdgeS003G023082F01AtanDown * q11EdgeS003G023082F01AtanP6) / (13 : Rat))) = N3.frac (1607952593278156318636807034587561947042412428878892505750165357144239357375466707513407663713213807364778402723074456960525222912253634152139022811353435149) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((93901214763 : Int) * 549755813888 - (46950607381 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS003G023082F01AtanUp - q11EdgeS003G023082F01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((1607952593278156318636807034587561947042412428878892505750165357144239357375466707513407663713213807364778402723074456960525222912253634152139022811353435149 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 507 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1607952593295321743862513073413560976243588353713175416313683866115241643172137223867794424255000817669038045770058637150022752371277737431493703086209616909 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS003G023082F01AtanDown * q11EdgeS003G023082F01AtanH0) + ((q11EdgeS003G023082F01AtanDown * q11EdgeS003G023082F01AtanP6) / (13 : Rat))) + (q11EdgeS003G023082F01AtanUp - q11EdgeS003G023082F01AtanDown)) = N3.frac (1607952593295321743862513073413560976243588353713175416313683866115241643172137223867794424255000817669038045770058637150022752371277737431493703086209616909) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS003G023082F01AtanSeries.lo = N3.frac (1607952593278118987687951087288072601712057555149649612341341931941344866844100215750464219433173033881626428738958220681824818638113109198276123853309228019) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_af763c9131476ee2
  have hBridge52 : q11EdgeS003G023082F01AtanSeries.hi = N3.frac (1607952593295321743862513073413560976243588353713175416313683866115241643172137223867794424255000817669038045770058637150022752371277737431493703086209616909) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_3c9a7baae83f9fbe
  have hInt53 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (1607952593278118987687951087288072601712057555149649612341341931941344866844100215750464219433173033881626428738958220681824818638113109198276123853309228019 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (1607952593278118987687951087288072601712057555149649612341341931941344866844100215750464219433173033881626428738958220681824818638113109198276123853309228019 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS003G023082F01AtanDown * q11EdgeS003G023082F01AtanH0) - ((q11EdgeS003G023082F01AtanDown * q11EdgeS003G023082F01AtanP6) / (13 : Rat))) = q11EdgeS003G023082F01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (1607952593295321743862513073413560976243588353713175416313683866115241643172137223867794424255000817669038045770058637150022752371277737431493703086209616909 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (1607952593295321743862513073413560976243588353713175416313683866115241643172137223867794424255000817669038045770058637150022752371277737431493703086209616909 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS003G023082F01AtanDown * q11EdgeS003G023082F01AtanH0) + ((q11EdgeS003G023082F01AtanDown * q11EdgeS003G023082F01AtanP6) / (13 : Rat))) + (q11EdgeS003G023082F01AtanUp - q11EdgeS003G023082F01AtanDown)) = q11EdgeS003G023082F01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_3a55fdb985fdd664 : q11EdgeS003G023082F01AtanShifted.lo = N3.frac (1607952593278118987687951087288072601712057555149649612341341931941344866844100215750464219433173033881626428738958220681824818638113109198276123853309228019) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G023082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a614579cb6e3dd6c : q11EdgeS003G023082F01AtanShifted.hi = N3.frac (1607952593295321743862513073413560976243588353713175416313683866115241643172137223867794424255000817669038045770058637150022752371277737431493703086209616909) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G023082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G023082F01AtanShifted_exact : atanS q11EdgeS003G023082F01AtanReduced = q11EdgeS003G023082F01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G023082F01AtanReduced q11EdgeS003G023082F01AtanRatio q11EdgeS003G023082F01AtanIndex q11EdgeS003G023082F01AtanSeries q11EdgeS003G023082F01AtanShifted
    q11EdgeS003G023082F01AtanIndex_exact q11EdgeS003G023082F01AtanRatio_exact q11EdgeS003G023082F01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G023082F01AtanSeries.lo = N3.frac (1607952593278118987687951087288072601712057555149649612341341931941344866844100215750464219433173033881626428738958220681824818638113109198276123853309228019) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_af763c9131476ee2
  have hBridge5 : q11EdgeS003G023082F01AtanSeries.hi = N3.frac (1607952593295321743862513073413560976243588353713175416313683866115241643172137223867794424255000817669038045770058637150022752371277737431493703086209616909) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_3c9a7baae83f9fbe
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (1607952593278118987687951087288072601712057555149649612341341931941344866844100215750464219433173033881626428738958220681824818638113109198276123853309228019 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1607952593278118987687951087288072601712057555149649612341341931941344866844100215750464219433173033881626428738958220681824818638113109198276123853309228019 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS003G023082F01AtanSeries.lo) = N3.frac (1607952593278118987687951087288072601712057555149649612341341931941344866844100215750464219433173033881626428738958220681824818638113109198276123853309228019) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (1607952593295321743862513073413560976243588353713175416313683866115241643172137223867794424255000817669038045770058637150022752371277737431493703086209616909 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1607952593295321743862513073413560976243588353713175416313683866115241643172137223867794424255000817669038045770058637150022752371277737431493703086209616909 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS003G023082F01AtanSeries.hi) = N3.frac (1607952593295321743862513073413560976243588353713175416313683866115241643172137223867794424255000817669038045770058637150022752371277737431493703086209616909) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS003G023082F01AtanShifted.lo = N3.frac (1607952593278118987687951087288072601712057555149649612341341931941344866844100215750464219433173033881626428738958220681824818638113109198276123853309228019) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_3a55fdb985fdd664
  have hBridge17 : q11EdgeS003G023082F01AtanShifted.hi = N3.frac (1607952593295321743862513073413560976243588353713175416313683866115241643172137223867794424255000817669038045770058637150022752371277737431493703086209616909) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a614579cb6e3dd6c
  have hInt18 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (1607952593278118987687951087288072601712057555149649612341341931941344866844100215750464219433173033881626428738958220681824818638113109198276123853309228019 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (1607952593278118987687951087288072601712057555149649612341341931941344866844100215750464219433173033881626428738958220681824818638113109198276123853309228019 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS003G023082F01AtanSeries.lo) = q11EdgeS003G023082F01AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (1607952593295321743862513073413560976243588353713175416313683866115241643172137223867794424255000817669038045770058637150022752371277737431493703086209616909 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (1607952593295321743862513073413560976243588353713175416313683866115241643172137223867794424255000817669038045770058637150022752371277737431493703086209616909 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS003G023082F01AtanSeries.hi) = q11EdgeS003G023082F01AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS003G023082F01AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_32ecc2a5881ad9dd : q11EdgeS003G023082F01AtanPositive.lo = N3.frac (534793945677454268007333503155787449810525620424646197848943281403078237804113023595261024261490917057684102850097528909589207523673617261688215733459806663411344475882471) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G023082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_eb42efd0295dc310 : q11EdgeS003G023082F01AtanPositive.hi = N3.frac (534793945677782384543835004416209291799542478367140195316208697822886875089938617892858909904717900425513052470701957052782822784227763685186905416962202478483514684931097) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G023082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G023082F01AtanPositive_exact : atanP q11EdgeS003G023082F01AtanMagnitude = q11EdgeS003G023082F01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G023082F01AtanMagnitude q11EdgeS003G023082F01AtanReduced q11EdgeS003G023082F01AtanShifted q11EdgeS003G023082F01AtanPositive
    q11EdgeS003G023082F01AtanReduced_exact q11EdgeS003G023082F01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G023082F01AtanMagnitude = N3.frac (19677380374943027651869) (1680500573050000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1680500573050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1680500573049999999999 rfl
  have hInt7 : (1 : Int) * 1680500573050000000000 < (19677380374943027651869 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17996879801893027651868 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G023082F01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G023082F01AtanShifted.lo = N3.frac (1607952593278118987687951087288072601712057555149649612341341931941344866844100215750464219433173033881626428738958220681824818638113109198276123853309228019) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_3a55fdb985fdd664
  have hBridge24 : q11EdgeS003G023082F01AtanShifted.hi = N3.frac (1607952593295321743862513073413560976243588353713175416313683866115241643172137223867794424255000817669038045770058637150022752371277737431493703086209616909) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a614579cb6e3dd6c
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (1607952593295321743862513073413560976243588353713175416313683866115241643172137223867794424255000817669038045770058637150022752371277737431493703086209616909 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (534793945677454268007333503155787449810525620424646197848943281403078237804113023595261024261490917057684102850097528909589207523673617261688215733459806663411344475882471 : Int) * 100000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G023082F01AtanShifted.hi) = N3.frac (534793945677454268007333503155787449810525620424646197848943281403078237804113023595261024261490917057684102850097528909589207523673617261688215733459806663411344475882471) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (1607952593278118987687951087288072601712057555149649612341341931941344866844100215750464219433173033881626428738958220681824818638113109198276123853309228019 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (534793945677782384543835004416209291799542478367140195316208697822886875089938617892858909904717900425513052470701957052782822784227763685186905416962202478483514684931097 : Int) * 200000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G023082F01AtanShifted.lo) = N3.frac (534793945677782384543835004416209291799542478367140195316208697822886875089938617892858909904717900425513052470701957052782822784227763685186905416962202478483514684931097) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G023082F01AtanPositive.lo = N3.frac (534793945677454268007333503155787449810525620424646197848943281403078237804113023595261024261490917057684102850097528909589207523673617261688215733459806663411344475882471) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_32ecc2a5881ad9dd
  have hBridge46 : q11EdgeS003G023082F01AtanPositive.hi = N3.frac (534793945677782384543835004416209291799542478367140195316208697822886875089938617892858909904717900425513052470701957052782822784227763685186905416962202478483514684931097) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_eb42efd0295dc310
  have hInt47 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (534793945677454268007333503155787449810525620424646197848943281403078237804113023595261024261490917057684102850097528909589207523673617261688215733459806663411344475882471 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (534793945677454268007333503155787449810525620424646197848943281403078237804113023595261024261490917057684102850097528909589207523673617261688215733459806663411344475882471 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G023082F01AtanShifted.hi) = q11EdgeS003G023082F01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (534793945677782384543835004416209291799542478367140195316208697822886875089938617892858909904717900425513052470701957052782822784227763685186905416962202478483514684931097 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (534793945677782384543835004416209291799542478367140195316208697822886875089938617892858909904717900425513052470701957052782822784227763685186905416962202478483514684931097 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G023082F01AtanShifted.lo) = q11EdgeS003G023082F01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G023082F01AtanValue_exact : atanI q11EdgeS003G023082F01AtanArgument = q11EdgeS003G023082F01AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G023082F01AtanArgument q11EdgeS003G023082F01AtanMagnitude q11EdgeS003G023082F01AtanPositive q11EdgeS003G023082F01AtanValue
    q11EdgeS003G023082F01AtanMagnitude_exact q11EdgeS003G023082F01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G023082F01AtanArgument = N3.frac (19677380374943027651869) (1680500573050000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1680500573050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1680500573049999999999 rfl
  have hInt7 : (0 : Int) * 1680500573050000000000 ≤ (19677380374943027651869 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19677380374943027651869 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G023082F01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G023082F01AtanPositive.lo = N3.frac (534793945677454268007333503155787449810525620424646197848943281403078237804113023595261024261490917057684102850097528909589207523673617261688215733459806663411344475882471) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_32ecc2a5881ad9dd
  have hBridge10 : q11EdgeS003G023082F01AtanPositive.hi = N3.frac (534793945677782384543835004416209291799542478367140195316208697822886875089938617892858909904717900425513052470701957052782822784227763685186905416962202478483514684931097) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_eb42efd0295dc310
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1633434910610 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) ≤ (534793945677454268007333503155787449810525620424646197848943281403078237804113023595261024261490917057684102850097528909589207523673617261688215733459806663411344475882471 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 6956727559219589091375134646742671125856117652470725566126824808767386390486692467437460317450138364955716027790822611286731150047655648926902405786705742201263275114496 rfl
  have hInt13 : (534793945677454268007333503155787449810525620424646197848943281403078237804113023595261024261490917057684102850097528909589207523673617261688215733459806663411344475882471 : Int) * 1099511627776 < ((1633434910610 : Int)+1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 353028330870179118268840026226302260054804626888568955689427031821824280745862343969859662018537050987733958499860406389226431255004608828825010497688494257798736724885503 rfl
  have hBridge14 : (rdn q11EdgeS003G023082F01AtanPositive.lo) = N3.frac (1633434910610) 1099511627776 := root129_rdn_cert (1633434910610 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1633434910612 : Int)-1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) < (534793945677782384543835004416209291799542478367140195316208697822886875089938617892858909904717900425513052470701957052782822784227763685186905416962202478483514684931097 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 7739616278809852845295143541888730201724729453650327484845920740641477448572266310541610189149897499338458216576723872937466632288342081992464928163647210190240871350271 rfl
  have hInt17 : (534793945677782384543835004416209291799542478367140195316208697822886875089938617892858909904717900425513052470701957052782822784227763685186905416962202478483514684931097 : Int) * 1099511627776 ≤ (1633434910612 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 352245442150588854514920017331156200978936015087389353770707935889950189687776770126755512146837291853351216311074505127575695772763922395759447975311552789809759128649728 rfl
  have hBridge18 : (rup q11EdgeS003G023082F01AtanPositive.hi) = N3.frac (1633434910612) 1099511627776 := root129_rup_cert (1633434910612 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G023082F01AtanValue.lo = N3.frac (816717455305) (549755813888) := rfl
  have hBridge20 : q11EdgeS003G023082F01AtanValue.hi = N3.frac (408358727653) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1633434910610 : Int) * 549755813888 = (816717455305 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G023082F01AtanPositive.lo) = q11EdgeS003G023082F01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1633434910612 : Int) * 274877906944 = (408358727653 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G023082F01AtanPositive.hi) = q11EdgeS003G023082F01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G023082F01 : EV := ⟨⟨((2029938558861 : Rat) / 1099511627776), ((1014969279433 : Rat) / 549755813888)⟩, ⟨((2973855995253 : Rat) / 2199023255552), ((2973855995255 : Rat) / 2199023255552)⟩, ⟨((816717455305 : Rat) / 549755813888), ((408358727653 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS003G023082F01AtU_exact : edge q11EdgeS003G023082F01U q11EdgeS003G023082Y = q11EdgeS003G023082F01 := by
  refine q11Edge082_exact q11EdgeS003G023082F01U q11EdgeS003G023082Y q11EdgeS003G023082F01LogArgument q11EdgeS003G023082F01AtanArgument q11EdgeS003G023082F01LogValue q11EdgeS003G023082F01AtanValue q11EdgeS003G023082F01
    q11EdgeS003G023082F01LogArgument_exact q11EdgeS003G023082F01AtanArgument_exact q11EdgeS003G023082F01LogValue_exact q11EdgeS003G023082F01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G023082F01U = N3.frac (19677380374943027651869) (5107705122938974405000) := rfl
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
  have hInt18 : (0 : Int) * 5107705122938974405000 ≤ (19677380374943027651869 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19677380374943027651869 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G023082F01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1021541024587794881 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1021541024587794880 rfl
  have hInt22 : (0 : Int) * 1021541024587794881 ≤ (336100114610000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 336100114610000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G023082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G023082F01LogValue.lo = N3.frac (2973855995253) (1099511627776) := rfl
  have hBridge25 : q11EdgeS003G023082F01LogValue.hi = N3.frac (2973855995255) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (2973855995253 : Int) * (2199023255552 : Int) = (2973855995253 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G023082F01LogValue.lo) = N3.frac (2973855995253) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (2973855995255 : Int) * (2199023255552 : Int) = (2973855995255 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G023082F01LogValue.hi) = N3.frac (2973855995255) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G023082F01AtanValue.lo = N3.frac (816717455305) (549755813888) := rfl
  have hBridge37 : q11EdgeS003G023082F01AtanValue.hi = N3.frac (408358727653) (274877906944) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((2973855995253 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (774832739701 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G023082F01LogValue.lo) - (1 : Rat)) = N3.frac (774832739701) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5107705122938974405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (11231962347844891890307102146560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (19677380374943027651869 : Int) * (774832739701 : Int) * (11231962347844891890307102146560000 : Int) = (15246678546055796727285458123151169 : Int) * 5107705122938974405000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS003G023082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G023082F01LogValue.lo) - (1 : Rat))) = N3.frac (15246678546055796727285458123151169) (11231962347844891890307102146560000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1021541024587794881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4387485292126910894651211776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (336100114610000000 : Int) * (816717455305 : Int) * (4387485292126910894651211776 : Int) = (2144522111968734785203515625 : Int) * 1021541024587794881 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS003G023082Y * q11EdgeS003G023082F01AtanValue.lo) = N3.frac (2144522111968734785203515625) (4387485292126910894651211776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (11231962347844891890307102146560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4387485292126910894651211776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (11231962347844891890307102146560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((15246678546055796727285458123151169 : Int) * 4387485292126910894651211776 + (2144522111968734785203515625 : Int) * 11231962347844891890307102146560000) * (11231962347844891890307102146560000 : Int) = (20736655152695757777406458123151169 : Int) * 11231962347844891890307102146560000 * 4387485292126910894651211776 := rfl
  have hBridge57 : ((q11EdgeS003G023082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G023082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS003G023082Y * q11EdgeS003G023082F01AtanValue.lo)) = N3.frac (20736655152695757777406458123151169) (11231962347844891890307102146560000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((2973855995255 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (774832739703 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G023082F01LogValue.hi) - (1 : Rat)) = N3.frac (774832739703) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5107705122938974405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (11231962347844891890307102146560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (19677380374943027651869 : Int) * (774832739703 : Int) * (11231962347844891890307102146560000 : Int) = (15246678546095151488035344178454907 : Int) * 5107705122938974405000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS003G023082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G023082F01LogValue.hi) - (1 : Rat))) = N3.frac (15246678546095151488035344178454907) (11231962347844891890307102146560000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1021541024587794881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (59290341785498795873665024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (336100114610000000 : Int) * (408358727653 : Int) * (59290341785498795873665024 : Int) = (28980028540153521180390625 : Int) * 1021541024587794881 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS003G023082Y * q11EdgeS003G023082F01AtanValue.hi) = N3.frac (28980028540153521180390625) (59290341785498795873665024) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (11231962347844891890307102146560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (59290341785498795873665024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (11231962347844891890307102146560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((15246678546095151488035344178454907 : Int) * 59290341785498795873665024 + (28980028540153521180390625 : Int) * 11231962347844891890307102146560000) * (11231962347844891890307102146560000 : Int) = (20736655152741834540448544178454907 : Int) * 11231962347844891890307102146560000 * 59290341785498795873665024 := rfl
  have hBridge77 : ((q11EdgeS003G023082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G023082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS003G023082Y * q11EdgeS003G023082F01AtanValue.hi)) = N3.frac (20736655152741834540448544178454907) (11231962347844891890307102146560000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (11231962347844891890307102146560000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (2029938558861 : Int) * 11231962347844891890307102146560000 ≤ (20736655152695757777406458123151169 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4816635355641620459593689039110144 rfl
  have hInt80 : (20736655152695757777406458123151169 : Int) * 1099511627776 < ((2029938558861 : Int)+1) * 11231962347844891890307102146560000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6415326992203271430713413107449855 rfl
  have hBridge81 : (rdn ((q11EdgeS003G023082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G023082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS003G023082Y * q11EdgeS003G023082F01AtanValue.lo))) = N3.frac (2029938558861) 1099511627776 := root129_rdn_cert (2029938558861 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (11231962347844891890307102146560000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((2029938558866 : Int)-1) * 11231962347844891890307102146560000 < (20736655152741834540448544178454907 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10550722699315129160049006930296831 rfl
  have hInt84 : (20736655152741834540448544178454907 : Int) * 1099511627776 ≤ (2029938558866 : Int) * 11231962347844891890307102146560000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 681239648529762730258095216263168 rfl
  have hBridge85 : (rup ((q11EdgeS003G023082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G023082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS003G023082Y * q11EdgeS003G023082F01AtanValue.hi))) = N3.frac (2029938558866) 1099511627776 := root129_rup_cert (2029938558866 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G023082F01.g.lo = N3.frac (2029938558861) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (2029938558861 : Int) * 1099511627776 = (2029938558861 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G023082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G023082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS003G023082Y * q11EdgeS003G023082F01AtanValue.lo))) = q11EdgeS003G023082F01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G023082F01.g.hi = N3.frac (1014969279433) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2029938558866 : Int) * 549755813888 = (1014969279433 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G023082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G023082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS003G023082Y * q11EdgeS003G023082F01AtanValue.hi))) = q11EdgeS003G023082F01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G023082F01.l.lo = N3.frac (2973855995253) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (2973855995253 : Int) * 2199023255552 = (2973855995253 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G023082F01LogValue.lo) = q11EdgeS003G023082F01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G023082F01.l.hi = N3.frac (2973855995255) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (2973855995255 : Int) * 2199023255552 = (2973855995255 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G023082F01LogValue.hi) = q11EdgeS003G023082F01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G023082F01.a.lo = N3.frac (816717455305) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (816717455305 : Int) * 549755813888 = (816717455305 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS003G023082F01AtanValue.lo = q11EdgeS003G023082F01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G023082F01.a.hi = N3.frac (408358727653) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (408358727653 : Int) * 274877906944 = (408358727653 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS003G023082F01AtanValue.hi = q11EdgeS003G023082F01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G023082F01_exact : edge (q11EdgeS003G023082X + frequencyEdge 1) q11EdgeS003G023082Y = q11EdgeS003G023082F01 := by
  rw [q11EdgeS003G023082F01U_exact]
  exact q11EdgeS003G023082F01AtU_exact

end Li2Lean.P0.Q11Data
end
