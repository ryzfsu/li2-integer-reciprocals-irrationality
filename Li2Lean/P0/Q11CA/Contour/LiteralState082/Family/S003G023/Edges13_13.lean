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
def q11EdgeS003G023082F04U : Rat := ((35000495743759950866869 : Rat) / 5107705122938974405000)
def q11EdgeS003G023082F04LogArgument : Rat := ((1227858784484979814597355213797388944561863161 : Rat) / 26088651622897043640572477753245104025000000)
def q11EdgeS003G023082F04AtanArgument : Rat := ((35000495743759950866869 : Rat) / 1680500573050000000000)
theorem q11EdgeS003G023082F04U_exact : q11EdgeS003G023082X + frequencyEdge 4 = q11EdgeS003G023082F04U := by
  have hBridge1 : q11EdgeS003G023082X = N3.frac (12015822690534566044369) (5107705122938974405000) := rfl
  have hBridge2 : frequencyEdge 4 = N3.frac (9) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5107705122938974405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5107705122938974405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12015822690534566044369 : Int) * 2 + (9 : Int) * 5107705122938974405000) * (5107705122938974405000 : Int) = (35000495743759950866869 : Int) * 5107705122938974405000 * 2 := rfl
  have hBridge7 : (q11EdgeS003G023082X + frequencyEdge 4) = N3.frac (35000495743759950866869) (5107705122938974405000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G023082F04U = N3.frac (35000495743759950866869) (5107705122938974405000) := rfl
  have hInt9 : (5107705122938974405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5107705122938974405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (35000495743759950866869 : Int) * 5107705122938974405000 = (35000495743759950866869 : Int) * 5107705122938974405000 := rfl
  have hBridge12 : (q11EdgeS003G023082X + frequencyEdge 4) = q11EdgeS003G023082F04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G023082F04LogArgument_exact : q11EdgeS003G023082F04U ^ 2 + q11EdgeS003G023082Y ^ 2 = q11EdgeS003G023082F04LogArgument := by
  have hBridge1 : q11EdgeS003G023082F04U = N3.frac (35000495743759950866869) (5107705122938974405000) := rfl
  have hInt2 : (5107705122938974405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5107705122938974405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (26088651622897043640572477753245104025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (35000495743759950866869 : Int) * (35000495743759950866869 : Int) * (26088651622897043640572477753245104025000000 : Int) = (1225034702308958436211052713797388944561863161 : Int) * 5107705122938974405000 * 5107705122938974405000 := rfl
  have hBridge6 : (q11EdgeS003G023082F04U * q11EdgeS003G023082F04U) = N3.frac (1225034702308958436211052713797388944561863161) (26088651622897043640572477753245104025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G023082F04U ^ 2) = (q11EdgeS003G023082F04U * q11EdgeS003G023082F04U) := pow_two q11EdgeS003G023082F04U
  have hBridge8 : (q11EdgeS003G023082F04U ^ 2) = N3.frac (1225034702308958436211052713797388944561863161) (26088651622897043640572477753245104025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((1225034702308958436211052713797388944561863161 : Int) * 1043546064915881745622899110129804161 + (112963287040855135452100000000000000 : Int) * 26088651622897043640572477753245104025000000) * (26088651622897043640572477753245104025000000 : Int) = (1227858784484979814597355213797388944561863161 : Int) * 26088651622897043640572477753245104025000000 * 1043546064915881745622899110129804161 := rfl
  have hBridge21 : ((q11EdgeS003G023082F04U ^ 2) + (q11EdgeS003G023082Y ^ 2)) = N3.frac (1227858784484979814597355213797388944561863161) (26088651622897043640572477753245104025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G023082F04LogArgument = N3.frac (1227858784484979814597355213797388944561863161) (26088651622897043640572477753245104025000000) := rfl
  have hInt23 : (26088651622897043640572477753245104025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (26088651622897043640572477753245104025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1227858784484979814597355213797388944561863161 : Int) * 26088651622897043640572477753245104025000000 = (1227858784484979814597355213797388944561863161 : Int) * 26088651622897043640572477753245104025000000 := rfl
  have hBridge26 : ((q11EdgeS003G023082F04U ^ 2) + (q11EdgeS003G023082Y ^ 2)) = q11EdgeS003G023082F04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G023082F04AtanArgument_exact : q11EdgeS003G023082F04U / q11EdgeS003G023082Y = q11EdgeS003G023082F04AtanArgument := by
  have hBridge1 : q11EdgeS003G023082F04U = N3.frac (35000495743759950866869) (5107705122938974405000) := rfl
  have hBridge2 : q11EdgeS003G023082Y = N3.frac (336100114610000000) (1021541024587794881) := rfl
  have hInt3 : (5107705122938974405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1021541024587794881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1680500573050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (336100114610000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (35000495743759950866869 : Int) * 1021541024587794881 * (1680500573050000000000 : Int) = (35000495743759950866869 : Int) * 5107705122938974405000 * (336100114610000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G023082F04U / q11EdgeS003G023082Y) = N3.frac (35000495743759950866869) (1680500573050000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G023082F04AtanArgument = N3.frac (35000495743759950866869) (1680500573050000000000) := rfl
  have hInt10 : (1680500573050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1680500573050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (35000495743759950866869 : Int) * 1680500573050000000000 = (35000495743759950866869 : Int) * 1680500573050000000000 := rfl
  have hBridge13 : (q11EdgeS003G023082F04U / q11EdgeS003G023082Y) = q11EdgeS003G023082F04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G023082F04LogK : Int := 6
def q11EdgeS003G023082F04LogDown : Rat := ((404284084873 : Rat) / 549755813888)
def q11EdgeS003G023082F04LogUp : Rat := ((808568169747 : Rat) / 1099511627776)
def q11EdgeS003G023082F04LogY : Rat := ((-145471729015 : Rat) / 954039898761)
theorem q11EdgeS003G023082F04LogK_exact : logRed q11EdgeS003G023082F04LogArgument = q11EdgeS003G023082F04LogK := by
  have hBridge1 : q11EdgeS003G023082F04LogArgument = N3.frac (1227858784484979814597355213797388944561863161) (26088651622897043640572477753245104025000000) := rfl
  have hInt2 : (26088651622897043640572477753245104025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-12059046148749738580720306748436352628413559 : Int) * 1227858784484979814597355213797388944561863161 + (567557341033936222802002000062752038823988347 : Int) * 26088651622897043640572477753245104025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G023082F04LogArgument.num = (1227858784484979814597355213797388944561863161 : Int) ∧ q11EdgeS003G023082F04LogArgument.den = (26088651622897043640572477753245104025000000 : Nat) := N3.canonical hInt2 (-12059046148749738580720306748436352628413559) (567557341033936222802002000062752038823988347) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 149 ≤ 1227858784484979814597355213797388944561863161 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (1227858784484979814597355213797388944561863161 : Nat) < 2 ^ (149 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 1227858784484979814597355213797388944561863161 = 149 := N3.log2 hInt5 hInt6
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
  have hInt21 : (1227858784484979814597355213797388944561863161 : Int) * 1 * (834836851932705396498319288103843328800000000 : Int) = (1227858784484979814597355213797388944561863161 : Int) * 26088651622897043640572477753245104025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS003G023082F04LogArgument / pow2z (5 : Int)) = N3.frac (1227858784484979814597355213797388944561863161) (834836851932705396498319288103843328800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt40 : 0 < (834836851932705396498319288103843328800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 834836851932705396498319288103843328799999999 rfl
  have hInt41 : (4 : Int) * 834836851932705396498319288103843328800000000 < (1227858784484979814597355213797388944561863161 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 344228945724117857798788488976793518485589482 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS003G023082F04LogArgument / pow2z (5 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (149 : Int) - 144 = 5 := rfl
  have he : (Nat.log2 q11EdgeS003G023082F04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G023082F04LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1227858784484979814597355213797388944561863161 : Int) - (Nat.log2 26088651622897043640572477753245104025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS003G023082F04LogArgument (5) he hBridge42
theorem q11EdgeS003G023082F04LogDown_exact : rdn (q11EdgeS003G023082F04LogArgument / pow2z q11EdgeS003G023082F04LogK) = q11EdgeS003G023082F04LogDown := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G023082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS003G023082F04LogK]
  have hBridge8 : pow2z q11EdgeS003G023082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G023082F04LogArgument = N3.frac (1227858784484979814597355213797388944561863161) (26088651622897043640572477753245104025000000) := rfl
  have hInt10 : (26088651622897043640572477753245104025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1669673703865410792996638576207686657600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1227858784484979814597355213797388944561863161 : Int) * 1 * (1669673703865410792996638576207686657600000000 : Int) = (1227858784484979814597355213797388944561863161 : Int) * 26088651622897043640572477753245104025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS003G023082F04LogArgument / pow2z q11EdgeS003G023082F04LogK) = N3.frac (1227858784484979814597355213797388944561863161) (1669673703865410792996638576207686657600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1669673703865410792996638576207686657600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (808568169746 : Int) * 1669673703865410792996638576207686657600000000 ≤ (1227858784484979814597355213797388944561863161 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 660919360714188852339070381504606312878759936 rfl
  have hInt18 : (1227858784484979814597355213797388944561863161 : Int) * 1099511627776 < ((808568169746 : Int)+1) * 1669673703865410792996638576207686657600000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1008754343151221940657568194703080344721240063 rfl
  have hBridge19 : (rdn (q11EdgeS003G023082F04LogArgument / pow2z q11EdgeS003G023082F04LogK)) = N3.frac (808568169746) 1099511627776 := root129_rdn_cert (808568169746 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G023082F04LogDown = N3.frac (404284084873) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (808568169746 : Int) * 549755813888 = (404284084873 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G023082F04LogArgument / pow2z q11EdgeS003G023082F04LogK)) = q11EdgeS003G023082F04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G023082F04LogUp_exact : rup (q11EdgeS003G023082F04LogArgument / pow2z q11EdgeS003G023082F04LogK) = q11EdgeS003G023082F04LogUp := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G023082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS003G023082F04LogK]
  have hBridge8 : pow2z q11EdgeS003G023082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G023082F04LogArgument = N3.frac (1227858784484979814597355213797388944561863161) (26088651622897043640572477753245104025000000) := rfl
  have hInt10 : (26088651622897043640572477753245104025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1669673703865410792996638576207686657600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1227858784484979814597355213797388944561863161 : Int) * 1 * (1669673703865410792996638576207686657600000000 : Int) = (1227858784484979814597355213797388944561863161 : Int) * 26088651622897043640572477753245104025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS003G023082F04LogArgument / pow2z q11EdgeS003G023082F04LogK) = N3.frac (1227858784484979814597355213797388944561863161) (1669673703865410792996638576207686657600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1669673703865410792996638576207686657600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((808568169747 : Int)-1) * 1669673703865410792996638576207686657600000000 < (1227858784484979814597355213797388944561863161 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 660919360714188852339070381504606312878759935 rfl
  have hInt18 : (1227858784484979814597355213797388944561863161 : Int) * 1099511627776 ≤ (808568169747 : Int) * 1669673703865410792996638576207686657600000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1008754343151221940657568194703080344721240064 rfl
  have hBridge19 : (rup (q11EdgeS003G023082F04LogArgument / pow2z q11EdgeS003G023082F04LogK)) = N3.frac (808568169747) 1099511627776 := root129_rup_cert (808568169747 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G023082F04LogUp = N3.frac (808568169747) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (808568169747 : Int) * 1099511627776 = (808568169747 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G023082F04LogArgument / pow2z q11EdgeS003G023082F04LogK)) = q11EdgeS003G023082F04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G023082F04LogY_exact : logCoordinate q11EdgeS003G023082F04LogDown = q11EdgeS003G023082F04LogY := by
  have hBridge1 : q11EdgeS003G023082F04LogDown = N3.frac (404284084873) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((404284084873 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-145471729015 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS003G023082F04LogDown - (1 : Rat)) = N3.frac (-145471729015) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((404284084873 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (954039898761 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS003G023082F04LogDown + (1 : Rat)) = N3.frac (954039898761) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (954039898761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (954039898761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-145471729015 : Int) * 549755813888 * (954039898761 : Int) = (-145471729015 : Int) * 549755813888 * (954039898761 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G023082F04LogDown - (1 : Rat)) / (q11EdgeS003G023082F04LogDown + (1 : Rat))) = N3.frac (-145471729015) (954039898761) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G023082F04LogDown = ((q11EdgeS003G023082F04LogDown - (1 : Rat)) / (q11EdgeS003G023082F04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G023082F04LogDown = N3.frac (-145471729015) (954039898761) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G023082F04LogY = N3.frac (-145471729015) (954039898761) := rfl
  have hInt23 : (954039898761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (954039898761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-145471729015 : Int) * 954039898761 = (-145471729015 : Int) * 954039898761 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G023082F04LogDown = q11EdgeS003G023082F04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G023082F04LogH0 : Rat := ((5386588323031120486989962104351539072570449847484798526686194636174487546852437665737534093828839415075037447027465071228 : Rat) / 5344580123783890368985685318977127722956634352733618385461224614312890936629234404933252361561838817855052496611885963253)
def q11EdgeS003G023082F04LogH1 : Rat := ((1985074743377402152590225525093086567286408469561615301876306741257681133659897066718455381986391 : Rat) / 5871925230791820993653919714190842910260973497584208063182997206099976371348788265950697307957093)
def q11EdgeS003G023082F04LogH2 : Rat := ((6560415295993793881793379279773081893989941277818498407528288119350535008 : Rat) / 32256515121339931246321520673220755763424596595170192994100121030702330665)
def q11EdgeS003G023082F04LogH3 : Rat := ((1031208281605713366057810184937937937446365467039 : Rat) / 7087847524468045569258466160870695211458594946373)
def q11EdgeS003G023082F04LogH4 : Rat := ((125957674422103861216276 : Rat) / 1112457045856321158076259)
def q11EdgeS003G023082F04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G023082F04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G023082F04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G023082F04LogP1 : Rat := ((21162023942613592870225 : Rat) / 910192128427899129335121)
def q11EdgeS003G023082F04LogP2 : Rat := ((447831257347750953385060394064290953691550625 : Rat) / 828449710652109222380859681140730609131524084641)
def q11EdgeS003G023082F04LogP3 : Rat := ((9477015790243855161960451132740499236103485448810164857324642640625 : Rat) / 754048405433920470693230353399965719144990569757225290771171660457976561)
def q11EdgeS003G023082F04LogP4 : Rat := ((200552835057667542275690728169671960355928765253749481705333052993461606936233516937890625 : Rat) / 686328923079563492764743862697630989511022876341011332060350322790906329118689537578652932098881)
def q11EdgeS003G023082F04LogP5 : Rat := ((4244103897249395270009259584772774465480288650897840980786037451454270731118187088300848225436110211650869140625 : Rat) / 624691183299415757413911271049274668917009210059773577521441838036571667917702722654535990312422718970071071032558099601)
def q11EdgeS003G023082F04LogP6 : Rat := ((89813828288531362540803870821024952319207939348081631127968785797640073726515089672498835884796230671253820816141503875361972900390625 : Rat) / 568588997737438102834446159444295537163642974276559910314106307433818830639094367057042094504104391687463831390957816326368069784665050425386721)
theorem q11EdgeS003G023082F04LogH6_exact : hsum (q11EdgeS003G023082F04LogY ^ 2) 6 0 = q11EdgeS003G023082F04LogH6 := by
  have hBridge1 : q11EdgeS003G023082F04LogY = N3.frac (-145471729015) (954039898761) := rfl
  have hInt2 : (954039898761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (954039898761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (910192128427899129335121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-145471729015 : Int) * (-145471729015 : Int) * (910192128427899129335121 : Int) = (21162023942613592870225 : Int) * 954039898761 * 954039898761 := rfl
  have hBridge6 : (q11EdgeS003G023082F04LogY * q11EdgeS003G023082F04LogY) = N3.frac (21162023942613592870225) (910192128427899129335121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G023082F04LogY ^ 2) = (q11EdgeS003G023082F04LogY * q11EdgeS003G023082F04LogY) := pow_two q11EdgeS003G023082F04LogY
  have hBridge8 : (q11EdgeS003G023082F04LogY ^ 2) = N3.frac (21162023942613592870225) (910192128427899129335121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G023082F04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G023082F04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G023082F04LogH5_exact : hsum (q11EdgeS003G023082F04LogY ^ 2) 5 1 = q11EdgeS003G023082F04LogH5 := by
  have hBridge1 : q11EdgeS003G023082F04LogY = N3.frac (-145471729015) (954039898761) := rfl
  have hInt2 : (954039898761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (954039898761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (910192128427899129335121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-145471729015 : Int) * (-145471729015 : Int) * (910192128427899129335121 : Int) = (21162023942613592870225 : Int) * 954039898761 * 954039898761 := rfl
  have hBridge6 : (q11EdgeS003G023082F04LogY * q11EdgeS003G023082F04LogY) = N3.frac (21162023942613592870225) (910192128427899129335121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G023082F04LogY ^ 2) = (q11EdgeS003G023082F04LogY * q11EdgeS003G023082F04LogY) := pow_two q11EdgeS003G023082F04LogY
  have hBridge8 : (q11EdgeS003G023082F04LogY ^ 2) = N3.frac (21162023942613592870225) (910192128427899129335121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G023082F04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G023082F04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (910192128427899129335121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (21162023942613592870225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 910192128427899129335121 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G023082F04LogY ^ 2) * q11EdgeS003G023082F04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G023082F04LogY ^ 2) * q11EdgeS003G023082F04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G023082F04LogY ^ 2) * q11EdgeS003G023082F04LogH6)) = q11EdgeS003G023082F04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G023082F04LogY ^ 2) 5 0 q11EdgeS003G023082F04LogH6 q11EdgeS003G023082F04LogH5 q11EdgeS003G023082F04LogH6_exact hBridge32
theorem q11EdgeS003G023082F04LogH4_exact : hsum (q11EdgeS003G023082F04LogY ^ 2) 4 2 = q11EdgeS003G023082F04LogH4 := by
  have hBridge1 : q11EdgeS003G023082F04LogY = N3.frac (-145471729015) (954039898761) := rfl
  have hInt2 : (954039898761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (954039898761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (910192128427899129335121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-145471729015 : Int) * (-145471729015 : Int) * (910192128427899129335121 : Int) = (21162023942613592870225 : Int) * 954039898761 * 954039898761 := rfl
  have hBridge6 : (q11EdgeS003G023082F04LogY * q11EdgeS003G023082F04LogY) = N3.frac (21162023942613592870225) (910192128427899129335121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G023082F04LogY ^ 2) = (q11EdgeS003G023082F04LogY * q11EdgeS003G023082F04LogY) := pow_two q11EdgeS003G023082F04LogY
  have hBridge8 : (q11EdgeS003G023082F04LogY ^ 2) = N3.frac (21162023942613592870225) (910192128427899129335121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G023082F04LogH4 = N3.frac (125957674422103861216276) (1112457045856321158076259) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G023082F04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (910192128427899129335121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10012113412706890422686331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (21162023942613592870225 : Int) * (1 : Int) * (10012113412706890422686331 : Int) = (21162023942613592870225 : Int) * 910192128427899129335121 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G023082F04LogY ^ 2) * q11EdgeS003G023082F04LogH5) = N3.frac (21162023942613592870225) (10012113412706890422686331) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10012113412706890422686331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1112457045856321158076259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10012113412706890422686331 + (21162023942613592870225 : Int) * 9) * (1112457045856321158076259 : Int) = (125957674422103861216276 : Int) * 9 * 10012113412706890422686331 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G023082F04LogY ^ 2) * q11EdgeS003G023082F04LogH5)) = N3.frac (125957674422103861216276) (1112457045856321158076259) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1112457045856321158076259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1112457045856321158076259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (125957674422103861216276 : Int) * 1112457045856321158076259 = (125957674422103861216276 : Int) * 1112457045856321158076259 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G023082F04LogY ^ 2) * q11EdgeS003G023082F04LogH5)) = q11EdgeS003G023082F04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G023082F04LogY ^ 2) 4 1 q11EdgeS003G023082F04LogH5 q11EdgeS003G023082F04LogH4 q11EdgeS003G023082F04LogH5_exact hBridge32
theorem q11EdgeS003G023082F04LogH3_exact : hsum (q11EdgeS003G023082F04LogY ^ 2) 3 3 = q11EdgeS003G023082F04LogH3 := by
  have hBridge1 : q11EdgeS003G023082F04LogY = N3.frac (-145471729015) (954039898761) := rfl
  have hInt2 : (954039898761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (954039898761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (910192128427899129335121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-145471729015 : Int) * (-145471729015 : Int) * (910192128427899129335121 : Int) = (21162023942613592870225 : Int) * 954039898761 * 954039898761 := rfl
  have hBridge6 : (q11EdgeS003G023082F04LogY * q11EdgeS003G023082F04LogY) = N3.frac (21162023942613592870225) (910192128427899129335121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G023082F04LogY ^ 2) = (q11EdgeS003G023082F04LogY * q11EdgeS003G023082F04LogY) := pow_two q11EdgeS003G023082F04LogY
  have hBridge8 : (q11EdgeS003G023082F04LogY ^ 2) = N3.frac (21162023942613592870225) (910192128427899129335121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G023082F04LogH3 = N3.frac (1031208281605713366057810184937937937446365467039) (7087847524468045569258466160870695211458594946373) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G023082F04LogH4 = N3.frac (125957674422103861216276) (1112457045856321158076259) := rfl
  have hInt19 : (910192128427899129335121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1112457045856321158076259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1012549646352577938465495165838670744494084992339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (21162023942613592870225 : Int) * (125957674422103861216276 : Int) * (1012549646352577938465495165838670744494084992339 : Int) = (2665519321876489656045002728466741850325782100 : Int) * 910192128427899129335121 * 1112457045856321158076259 := rfl
  have hBridge23 : ((q11EdgeS003G023082F04LogY ^ 2) * q11EdgeS003G023082F04LogH4) = N3.frac (2665519321876489656045002728466741850325782100) (1012549646352577938465495165838670744494084992339) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1012549646352577938465495165838670744494084992339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (7087847524468045569258466160870695211458594946373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1012549646352577938465495165838670744494084992339 + (2665519321876489656045002728466741850325782100 : Int) * 7) * (7087847524468045569258466160870695211458594946373 : Int) = (1031208281605713366057810184937937937446365467039 : Int) * 7 * 1012549646352577938465495165838670744494084992339 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G023082F04LogY ^ 2) * q11EdgeS003G023082F04LogH4)) = N3.frac (1031208281605713366057810184937937937446365467039) (7087847524468045569258466160870695211458594946373) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (7087847524468045569258466160870695211458594946373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7087847524468045569258466160870695211458594946373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1031208281605713366057810184937937937446365467039 : Int) * 7087847524468045569258466160870695211458594946373 = (1031208281605713366057810184937937937446365467039 : Int) * 7087847524468045569258466160870695211458594946373 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G023082F04LogY ^ 2) * q11EdgeS003G023082F04LogH4)) = q11EdgeS003G023082F04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G023082F04LogY ^ 2) 3 2 q11EdgeS003G023082F04LogH4 q11EdgeS003G023082F04LogH3 q11EdgeS003G023082F04LogH4_exact hBridge32
theorem q11EdgeS003G023082F04LogH2_exact : hsum (q11EdgeS003G023082F04LogY ^ 2) 2 4 = q11EdgeS003G023082F04LogH2 := by
  have hBridge1 : q11EdgeS003G023082F04LogY = N3.frac (-145471729015) (954039898761) := rfl
  have hInt2 : (954039898761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (954039898761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (910192128427899129335121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-145471729015 : Int) * (-145471729015 : Int) * (910192128427899129335121 : Int) = (21162023942613592870225 : Int) * 954039898761 * 954039898761 := rfl
  have hBridge6 : (q11EdgeS003G023082F04LogY * q11EdgeS003G023082F04LogY) = N3.frac (21162023942613592870225) (910192128427899129335121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G023082F04LogY ^ 2) = (q11EdgeS003G023082F04LogY * q11EdgeS003G023082F04LogY) := pow_two q11EdgeS003G023082F04LogY
  have hBridge8 : (q11EdgeS003G023082F04LogY ^ 2) = N3.frac (21162023942613592870225) (910192128427899129335121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G023082F04LogH2 = N3.frac (6560415295993793881793379279773081893989941277818498407528288119350535008) (32256515121339931246321520673220755763424596595170192994100121030702330665) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G023082F04LogH3 = N3.frac (1031208281605713366057810184937937937446365467039) (7087847524468045569258466160870695211458594946373) := rfl
  have hInt19 : (910192128427899129335121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (7087847524468045569258466160870695211458594946373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (6451303024267986249264304134644151152684919319034038598820024206140466133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (21162023942613592870225 : Int) * (1031208281605713366057810184937937937446365467039 : Int) * (6451303024267986249264304134644151152684919319034038598820024206140466133 : Int) = (21822454345161526505815029025786148261004391756891961741652782642013775 : Int) * 910192128427899129335121 * 7087847524468045569258466160870695211458594946373 := rfl
  have hBridge23 : ((q11EdgeS003G023082F04LogY ^ 2) * q11EdgeS003G023082F04LogH3) = N3.frac (21822454345161526505815029025786148261004391756891961741652782642013775) (6451303024267986249264304134644151152684919319034038598820024206140466133) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6451303024267986249264304134644151152684919319034038598820024206140466133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (32256515121339931246321520673220755763424596595170192994100121030702330665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 6451303024267986249264304134644151152684919319034038598820024206140466133 + (21822454345161526505815029025786148261004391756891961741652782642013775 : Int) * 5) * (32256515121339931246321520673220755763424596595170192994100121030702330665 : Int) = (6560415295993793881793379279773081893989941277818498407528288119350535008 : Int) * 5 * 6451303024267986249264304134644151152684919319034038598820024206140466133 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G023082F04LogY ^ 2) * q11EdgeS003G023082F04LogH3)) = N3.frac (6560415295993793881793379279773081893989941277818498407528288119350535008) (32256515121339931246321520673220755763424596595170192994100121030702330665) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (32256515121339931246321520673220755763424596595170192994100121030702330665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (32256515121339931246321520673220755763424596595170192994100121030702330665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (6560415295993793881793379279773081893989941277818498407528288119350535008 : Int) * 32256515121339931246321520673220755763424596595170192994100121030702330665 = (6560415295993793881793379279773081893989941277818498407528288119350535008 : Int) * 32256515121339931246321520673220755763424596595170192994100121030702330665 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G023082F04LogY ^ 2) * q11EdgeS003G023082F04LogH3)) = q11EdgeS003G023082F04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G023082F04LogY ^ 2) 2 3 q11EdgeS003G023082F04LogH3 q11EdgeS003G023082F04LogH2 q11EdgeS003G023082F04LogH3_exact hBridge32
theorem q11EdgeS003G023082F04LogH1_exact : hsum (q11EdgeS003G023082F04LogY ^ 2) 1 5 = q11EdgeS003G023082F04LogH1 := by
  have hBridge1 : q11EdgeS003G023082F04LogY = N3.frac (-145471729015) (954039898761) := rfl
  have hInt2 : (954039898761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (954039898761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (910192128427899129335121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-145471729015 : Int) * (-145471729015 : Int) * (910192128427899129335121 : Int) = (21162023942613592870225 : Int) * 954039898761 * 954039898761 := rfl
  have hBridge6 : (q11EdgeS003G023082F04LogY * q11EdgeS003G023082F04LogY) = N3.frac (21162023942613592870225) (910192128427899129335121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G023082F04LogY ^ 2) = (q11EdgeS003G023082F04LogY * q11EdgeS003G023082F04LogY) := pow_two q11EdgeS003G023082F04LogY
  have hBridge8 : (q11EdgeS003G023082F04LogY ^ 2) = N3.frac (21162023942613592870225) (910192128427899129335121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G023082F04LogH1 = N3.frac (1985074743377402152590225525093086567286408469561615301876306741257681133659897066718455381986391) (5871925230791820993653919714190842910260973497584208063182997206099976371348788265950697307957093) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G023082F04LogH2 = N3.frac (6560415295993793881793379279773081893989941277818498407528288119350535008) (32256515121339931246321520673220755763424596595170192994100121030702330665) := rfl
  have hInt19 : (910192128427899129335121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32256515121339931246321520673220755763424596595170192994100121030702330665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5871925230791820993653919714190842910260973497584208063182997206099976371348788265950697307957093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (21162023942613592870225 : Int) * (6560415295993793881793379279773081893989941277818498407528288119350535008 : Int) * (5871925230791820993653919714190842910260973497584208063182997206099976371348788265950697307957093 : Int) = (27766333113461821372252287029472263866083970366879280815307672557689009876967644734889612667360 : Int) * 910192128427899129335121 * 32256515121339931246321520673220755763424596595170192994100121030702330665 := rfl
  have hBridge23 : ((q11EdgeS003G023082F04LogY ^ 2) * q11EdgeS003G023082F04LogH2) = N3.frac (27766333113461821372252287029472263866083970366879280815307672557689009876967644734889612667360) (5871925230791820993653919714190842910260973497584208063182997206099976371348788265950697307957093) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5871925230791820993653919714190842910260973497584208063182997206099976371348788265950697307957093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5871925230791820993653919714190842910260973497584208063182997206099976371348788265950697307957093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 5871925230791820993653919714190842910260973497584208063182997206099976371348788265950697307957093 + (27766333113461821372252287029472263866083970366879280815307672557689009876967644734889612667360 : Int) * 3) * (5871925230791820993653919714190842910260973497584208063182997206099976371348788265950697307957093 : Int) = (1985074743377402152590225525093086567286408469561615301876306741257681133659897066718455381986391 : Int) * 3 * 5871925230791820993653919714190842910260973497584208063182997206099976371348788265950697307957093 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G023082F04LogY ^ 2) * q11EdgeS003G023082F04LogH2)) = N3.frac (1985074743377402152590225525093086567286408469561615301876306741257681133659897066718455381986391) (5871925230791820993653919714190842910260973497584208063182997206099976371348788265950697307957093) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5871925230791820993653919714190842910260973497584208063182997206099976371348788265950697307957093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5871925230791820993653919714190842910260973497584208063182997206099976371348788265950697307957093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1985074743377402152590225525093086567286408469561615301876306741257681133659897066718455381986391 : Int) * 5871925230791820993653919714190842910260973497584208063182997206099976371348788265950697307957093 = (1985074743377402152590225525093086567286408469561615301876306741257681133659897066718455381986391 : Int) * 5871925230791820993653919714190842910260973497584208063182997206099976371348788265950697307957093 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G023082F04LogY ^ 2) * q11EdgeS003G023082F04LogH2)) = q11EdgeS003G023082F04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G023082F04LogY ^ 2) 1 4 q11EdgeS003G023082F04LogH2 q11EdgeS003G023082F04LogH1 q11EdgeS003G023082F04LogH2_exact hBridge32
theorem q11EdgeS003G023082F04LogH0_exact : hsum (q11EdgeS003G023082F04LogY ^ 2) 0 6 = q11EdgeS003G023082F04LogH0 := by
  have hBridge1 : q11EdgeS003G023082F04LogY = N3.frac (-145471729015) (954039898761) := rfl
  have hInt2 : (954039898761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (954039898761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (910192128427899129335121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-145471729015 : Int) * (-145471729015 : Int) * (910192128427899129335121 : Int) = (21162023942613592870225 : Int) * 954039898761 * 954039898761 := rfl
  have hBridge6 : (q11EdgeS003G023082F04LogY * q11EdgeS003G023082F04LogY) = N3.frac (21162023942613592870225) (910192128427899129335121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G023082F04LogY ^ 2) = (q11EdgeS003G023082F04LogY * q11EdgeS003G023082F04LogY) := pow_two q11EdgeS003G023082F04LogY
  have hBridge8 : (q11EdgeS003G023082F04LogY ^ 2) = N3.frac (21162023942613592870225) (910192128427899129335121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G023082F04LogH0 = N3.frac (5386588323031120486989962104351539072570449847484798526686194636174487546852437665737534093828839415075037447027465071228) (5344580123783890368985685318977127722956634352733618385461224614312890936629234404933252361561838817855052496611885963253) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G023082F04LogH1 = N3.frac (1985074743377402152590225525093086567286408469561615301876306741257681133659897066718455381986391) (5871925230791820993653919714190842910260973497584208063182997206099976371348788265950697307957093) := rfl
  have hInt19 : (910192128427899129335121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5871925230791820993653919714190842910260973497584208063182997206099976371348788265950697307957093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5344580123783890368985685318977127722956634352733618385461224614312890936629234404933252361561838817855052496611885963253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (21162023942613592870225 : Int) * (1985074743377402152590225525093086567286408469561615301876306741257681133659897066718455381986391 : Int) * (5344580123783890368985685318977127722956634352733618385461224614312890936629234404933252361561838817855052496611885963253 : Int) = (42008199247230118004276785374411349613815494751180141224970021861596610223203260804281732267000597219984950415579107975 : Int) * 910192128427899129335121 * 5871925230791820993653919714190842910260973497584208063182997206099976371348788265950697307957093 := rfl
  have hBridge23 : ((q11EdgeS003G023082F04LogY ^ 2) * q11EdgeS003G023082F04LogH1) = N3.frac (42008199247230118004276785374411349613815494751180141224970021861596610223203260804281732267000597219984950415579107975) (5344580123783890368985685318977127722956634352733618385461224614312890936629234404933252361561838817855052496611885963253) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5344580123783890368985685318977127722956634352733618385461224614312890936629234404933252361561838817855052496611885963253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5344580123783890368985685318977127722956634352733618385461224614312890936629234404933252361561838817855052496611885963253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 5344580123783890368985685318977127722956634352733618385461224614312890936629234404933252361561838817855052496611885963253 + (42008199247230118004276785374411349613815494751180141224970021861596610223203260804281732267000597219984950415579107975 : Int) * 1) * (5344580123783890368985685318977127722956634352733618385461224614312890936629234404933252361561838817855052496611885963253 : Int) = (5386588323031120486989962104351539072570449847484798526686194636174487546852437665737534093828839415075037447027465071228 : Int) * 1 * 5344580123783890368985685318977127722956634352733618385461224614312890936629234404933252361561838817855052496611885963253 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G023082F04LogY ^ 2) * q11EdgeS003G023082F04LogH1)) = N3.frac (5386588323031120486989962104351539072570449847484798526686194636174487546852437665737534093828839415075037447027465071228) (5344580123783890368985685318977127722956634352733618385461224614312890936629234404933252361561838817855052496611885963253) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5344580123783890368985685318977127722956634352733618385461224614312890936629234404933252361561838817855052496611885963253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5344580123783890368985685318977127722956634352733618385461224614312890936629234404933252361561838817855052496611885963253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5386588323031120486989962104351539072570449847484798526686194636174487546852437665737534093828839415075037447027465071228 : Int) * 5344580123783890368985685318977127722956634352733618385461224614312890936629234404933252361561838817855052496611885963253 = (5386588323031120486989962104351539072570449847484798526686194636174487546852437665737534093828839415075037447027465071228 : Int) * 5344580123783890368985685318977127722956634352733618385461224614312890936629234404933252361561838817855052496611885963253 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G023082F04LogY ^ 2) * q11EdgeS003G023082F04LogH1)) = q11EdgeS003G023082F04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G023082F04LogY ^ 2) 0 5 q11EdgeS003G023082F04LogH1 q11EdgeS003G023082F04LogH0 q11EdgeS003G023082F04LogH1_exact hBridge32
theorem q11EdgeS003G023082F04LogP0_exact : (q11EdgeS003G023082F04LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G023082F04LogP0 := by
  have hBridge1 : q11EdgeS003G023082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G023082F04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G023082F04LogP1_exact : (q11EdgeS003G023082F04LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G023082F04LogP1 := by
  have hBridge1 : q11EdgeS003G023082F04LogP1 = N3.frac (21162023942613592870225) (910192128427899129335121) := rfl
  have hBridge2 : q11EdgeS003G023082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G023082F04LogY = N3.frac (-145471729015) (954039898761) := rfl
  have hInt4 : (954039898761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (954039898761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (910192128427899129335121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-145471729015 : Int) * (-145471729015 : Int) * (910192128427899129335121 : Int) = (21162023942613592870225 : Int) * 954039898761 * 954039898761 := rfl
  have hBridge8 : (q11EdgeS003G023082F04LogY * q11EdgeS003G023082F04LogY) = N3.frac (21162023942613592870225) (910192128427899129335121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G023082F04LogY ^ 2) = (q11EdgeS003G023082F04LogY * q11EdgeS003G023082F04LogY) := pow_two q11EdgeS003G023082F04LogY
  have hBridge10 : (q11EdgeS003G023082F04LogY ^ 2) = N3.frac (21162023942613592870225) (910192128427899129335121) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (910192128427899129335121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (910192128427899129335121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (21162023942613592870225 : Int) * (910192128427899129335121 : Int) = (21162023942613592870225 : Int) * 1 * 910192128427899129335121 := rfl
  have hBridge15 : (q11EdgeS003G023082F04LogP0 * (q11EdgeS003G023082F04LogY ^ 2)) = N3.frac (21162023942613592870225) (910192128427899129335121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (910192128427899129335121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (910192128427899129335121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (21162023942613592870225 : Int) * 910192128427899129335121 = (21162023942613592870225 : Int) * 910192128427899129335121 := rfl
  have hBridge19 : (q11EdgeS003G023082F04LogP0 * (q11EdgeS003G023082F04LogY ^ 2)) = q11EdgeS003G023082F04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G023082F04LogY ^ 2) 0 q11EdgeS003G023082F04LogP0 q11EdgeS003G023082F04LogP1 q11EdgeS003G023082F04LogP0_exact hBridge19
theorem q11EdgeS003G023082F04LogP2_exact : (q11EdgeS003G023082F04LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G023082F04LogP2 := by
  have hBridge1 : q11EdgeS003G023082F04LogP2 = N3.frac (447831257347750953385060394064290953691550625) (828449710652109222380859681140730609131524084641) := rfl
  have hBridge2 : q11EdgeS003G023082F04LogP1 = N3.frac (21162023942613592870225) (910192128427899129335121) := rfl
  have hBridge3 : q11EdgeS003G023082F04LogY = N3.frac (-145471729015) (954039898761) := rfl
  have hInt4 : (954039898761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (954039898761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (910192128427899129335121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-145471729015 : Int) * (-145471729015 : Int) * (910192128427899129335121 : Int) = (21162023942613592870225 : Int) * 954039898761 * 954039898761 := rfl
  have hBridge8 : (q11EdgeS003G023082F04LogY * q11EdgeS003G023082F04LogY) = N3.frac (21162023942613592870225) (910192128427899129335121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G023082F04LogY ^ 2) = (q11EdgeS003G023082F04LogY * q11EdgeS003G023082F04LogY) := pow_two q11EdgeS003G023082F04LogY
  have hBridge10 : (q11EdgeS003G023082F04LogY ^ 2) = N3.frac (21162023942613592870225) (910192128427899129335121) := hBridge9.trans hBridge8
  have hInt11 : (910192128427899129335121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (910192128427899129335121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (828449710652109222380859681140730609131524084641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (21162023942613592870225 : Int) * (21162023942613592870225 : Int) * (828449710652109222380859681140730609131524084641 : Int) = (447831257347750953385060394064290953691550625 : Int) * 910192128427899129335121 * 910192128427899129335121 := rfl
  have hBridge15 : (q11EdgeS003G023082F04LogP1 * (q11EdgeS003G023082F04LogY ^ 2)) = N3.frac (447831257347750953385060394064290953691550625) (828449710652109222380859681140730609131524084641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (828449710652109222380859681140730609131524084641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (828449710652109222380859681140730609131524084641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (447831257347750953385060394064290953691550625 : Int) * 828449710652109222380859681140730609131524084641 = (447831257347750953385060394064290953691550625 : Int) * 828449710652109222380859681140730609131524084641 := rfl
  have hBridge19 : (q11EdgeS003G023082F04LogP1 * (q11EdgeS003G023082F04LogY ^ 2)) = q11EdgeS003G023082F04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G023082F04LogY ^ 2) 1 q11EdgeS003G023082F04LogP1 q11EdgeS003G023082F04LogP2 q11EdgeS003G023082F04LogP1_exact hBridge19
theorem q11EdgeS003G023082F04LogP3_exact : (q11EdgeS003G023082F04LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G023082F04LogP3 := by
  have hBridge1 : q11EdgeS003G023082F04LogP3 = N3.frac (9477015790243855161960451132740499236103485448810164857324642640625) (754048405433920470693230353399965719144990569757225290771171660457976561) := rfl
  have hBridge2 : q11EdgeS003G023082F04LogP2 = N3.frac (447831257347750953385060394064290953691550625) (828449710652109222380859681140730609131524084641) := rfl
  have hBridge3 : q11EdgeS003G023082F04LogY = N3.frac (-145471729015) (954039898761) := rfl
  have hInt4 : (954039898761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (954039898761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (910192128427899129335121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-145471729015 : Int) * (-145471729015 : Int) * (910192128427899129335121 : Int) = (21162023942613592870225 : Int) * 954039898761 * 954039898761 := rfl
  have hBridge8 : (q11EdgeS003G023082F04LogY * q11EdgeS003G023082F04LogY) = N3.frac (21162023942613592870225) (910192128427899129335121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G023082F04LogY ^ 2) = (q11EdgeS003G023082F04LogY * q11EdgeS003G023082F04LogY) := pow_two q11EdgeS003G023082F04LogY
  have hBridge10 : (q11EdgeS003G023082F04LogY ^ 2) = N3.frac (21162023942613592870225) (910192128427899129335121) := hBridge9.trans hBridge8
  have hInt11 : (828449710652109222380859681140730609131524084641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (910192128427899129335121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (754048405433920470693230353399965719144990569757225290771171660457976561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (447831257347750953385060394064290953691550625 : Int) * (21162023942613592870225 : Int) * (754048405433920470693230353399965719144990569757225290771171660457976561 : Int) = (9477015790243855161960451132740499236103485448810164857324642640625 : Int) * 828449710652109222380859681140730609131524084641 * 910192128427899129335121 := rfl
  have hBridge15 : (q11EdgeS003G023082F04LogP2 * (q11EdgeS003G023082F04LogY ^ 2)) = N3.frac (9477015790243855161960451132740499236103485448810164857324642640625) (754048405433920470693230353399965719144990569757225290771171660457976561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (754048405433920470693230353399965719144990569757225290771171660457976561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (754048405433920470693230353399965719144990569757225290771171660457976561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (9477015790243855161960451132740499236103485448810164857324642640625 : Int) * 754048405433920470693230353399965719144990569757225290771171660457976561 = (9477015790243855161960451132740499236103485448810164857324642640625 : Int) * 754048405433920470693230353399965719144990569757225290771171660457976561 := rfl
  have hBridge19 : (q11EdgeS003G023082F04LogP2 * (q11EdgeS003G023082F04LogY ^ 2)) = q11EdgeS003G023082F04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G023082F04LogY ^ 2) 2 q11EdgeS003G023082F04LogP2 q11EdgeS003G023082F04LogP3 q11EdgeS003G023082F04LogP2_exact hBridge19
theorem q11EdgeS003G023082F04LogP4_exact : (q11EdgeS003G023082F04LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G023082F04LogP4 := by
  have hBridge1 : q11EdgeS003G023082F04LogP4 = N3.frac (200552835057667542275690728169671960355928765253749481705333052993461606936233516937890625) (686328923079563492764743862697630989511022876341011332060350322790906329118689537578652932098881) := rfl
  have hBridge2 : q11EdgeS003G023082F04LogP3 = N3.frac (9477015790243855161960451132740499236103485448810164857324642640625) (754048405433920470693230353399965719144990569757225290771171660457976561) := rfl
  have hBridge3 : q11EdgeS003G023082F04LogY = N3.frac (-145471729015) (954039898761) := rfl
  have hInt4 : (954039898761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (954039898761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (910192128427899129335121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-145471729015 : Int) * (-145471729015 : Int) * (910192128427899129335121 : Int) = (21162023942613592870225 : Int) * 954039898761 * 954039898761 := rfl
  have hBridge8 : (q11EdgeS003G023082F04LogY * q11EdgeS003G023082F04LogY) = N3.frac (21162023942613592870225) (910192128427899129335121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G023082F04LogY ^ 2) = (q11EdgeS003G023082F04LogY * q11EdgeS003G023082F04LogY) := pow_two q11EdgeS003G023082F04LogY
  have hBridge10 : (q11EdgeS003G023082F04LogY ^ 2) = N3.frac (21162023942613592870225) (910192128427899129335121) := hBridge9.trans hBridge8
  have hInt11 : (754048405433920470693230353399965719144990569757225290771171660457976561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (910192128427899129335121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (686328923079563492764743862697630989511022876341011332060350322790906329118689537578652932098881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9477015790243855161960451132740499236103485448810164857324642640625 : Int) * (21162023942613592870225 : Int) * (686328923079563492764743862697630989511022876341011332060350322790906329118689537578652932098881 : Int) = (200552835057667542275690728169671960355928765253749481705333052993461606936233516937890625 : Int) * 754048405433920470693230353399965719144990569757225290771171660457976561 * 910192128427899129335121 := rfl
  have hBridge15 : (q11EdgeS003G023082F04LogP3 * (q11EdgeS003G023082F04LogY ^ 2)) = N3.frac (200552835057667542275690728169671960355928765253749481705333052993461606936233516937890625) (686328923079563492764743862697630989511022876341011332060350322790906329118689537578652932098881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (686328923079563492764743862697630989511022876341011332060350322790906329118689537578652932098881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (686328923079563492764743862697630989511022876341011332060350322790906329118689537578652932098881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (200552835057667542275690728169671960355928765253749481705333052993461606936233516937890625 : Int) * 686328923079563492764743862697630989511022876341011332060350322790906329118689537578652932098881 = (200552835057667542275690728169671960355928765253749481705333052993461606936233516937890625 : Int) * 686328923079563492764743862697630989511022876341011332060350322790906329118689537578652932098881 := rfl
  have hBridge19 : (q11EdgeS003G023082F04LogP3 * (q11EdgeS003G023082F04LogY ^ 2)) = q11EdgeS003G023082F04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G023082F04LogY ^ 2) 3 q11EdgeS003G023082F04LogP3 q11EdgeS003G023082F04LogP4 q11EdgeS003G023082F04LogP3_exact hBridge19
theorem q11EdgeS003G023082F04LogP5_exact : (q11EdgeS003G023082F04LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G023082F04LogP5 := by
  have hBridge1 : q11EdgeS003G023082F04LogP5 = N3.frac (4244103897249395270009259584772774465480288650897840980786037451454270731118187088300848225436110211650869140625) (624691183299415757413911271049274668917009210059773577521441838036571667917702722654535990312422718970071071032558099601) := rfl
  have hBridge2 : q11EdgeS003G023082F04LogP4 = N3.frac (200552835057667542275690728169671960355928765253749481705333052993461606936233516937890625) (686328923079563492764743862697630989511022876341011332060350322790906329118689537578652932098881) := rfl
  have hBridge3 : q11EdgeS003G023082F04LogY = N3.frac (-145471729015) (954039898761) := rfl
  have hInt4 : (954039898761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (954039898761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (910192128427899129335121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-145471729015 : Int) * (-145471729015 : Int) * (910192128427899129335121 : Int) = (21162023942613592870225 : Int) * 954039898761 * 954039898761 := rfl
  have hBridge8 : (q11EdgeS003G023082F04LogY * q11EdgeS003G023082F04LogY) = N3.frac (21162023942613592870225) (910192128427899129335121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G023082F04LogY ^ 2) = (q11EdgeS003G023082F04LogY * q11EdgeS003G023082F04LogY) := pow_two q11EdgeS003G023082F04LogY
  have hBridge10 : (q11EdgeS003G023082F04LogY ^ 2) = N3.frac (21162023942613592870225) (910192128427899129335121) := hBridge9.trans hBridge8
  have hInt11 : (686328923079563492764743862697630989511022876341011332060350322790906329118689537578652932098881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (910192128427899129335121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (624691183299415757413911271049274668917009210059773577521441838036571667917702722654535990312422718970071071032558099601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (200552835057667542275690728169671960355928765253749481705333052993461606936233516937890625 : Int) * (21162023942613592870225 : Int) * (624691183299415757413911271049274668917009210059773577521441838036571667917702722654535990312422718970071071032558099601 : Int) = (4244103897249395270009259584772774465480288650897840980786037451454270731118187088300848225436110211650869140625 : Int) * 686328923079563492764743862697630989511022876341011332060350322790906329118689537578652932098881 * 910192128427899129335121 := rfl
  have hBridge15 : (q11EdgeS003G023082F04LogP4 * (q11EdgeS003G023082F04LogY ^ 2)) = N3.frac (4244103897249395270009259584772774465480288650897840980786037451454270731118187088300848225436110211650869140625) (624691183299415757413911271049274668917009210059773577521441838036571667917702722654535990312422718970071071032558099601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (624691183299415757413911271049274668917009210059773577521441838036571667917702722654535990312422718970071071032558099601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (624691183299415757413911271049274668917009210059773577521441838036571667917702722654535990312422718970071071032558099601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4244103897249395270009259584772774465480288650897840980786037451454270731118187088300848225436110211650869140625 : Int) * 624691183299415757413911271049274668917009210059773577521441838036571667917702722654535990312422718970071071032558099601 = (4244103897249395270009259584772774465480288650897840980786037451454270731118187088300848225436110211650869140625 : Int) * 624691183299415757413911271049274668917009210059773577521441838036571667917702722654535990312422718970071071032558099601 := rfl
  have hBridge19 : (q11EdgeS003G023082F04LogP4 * (q11EdgeS003G023082F04LogY ^ 2)) = q11EdgeS003G023082F04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G023082F04LogY ^ 2) 4 q11EdgeS003G023082F04LogP4 q11EdgeS003G023082F04LogP5 q11EdgeS003G023082F04LogP4_exact hBridge19
theorem q11EdgeS003G023082F04LogP6_exact : (q11EdgeS003G023082F04LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G023082F04LogP6 := by
  have hBridge1 : q11EdgeS003G023082F04LogP6 = N3.frac (89813828288531362540803870821024952319207939348081631127968785797640073726515089672498835884796230671253820816141503875361972900390625) (568588997737438102834446159444295537163642974276559910314106307433818830639094367057042094504104391687463831390957816326368069784665050425386721) := rfl
  have hBridge2 : q11EdgeS003G023082F04LogP5 = N3.frac (4244103897249395270009259584772774465480288650897840980786037451454270731118187088300848225436110211650869140625) (624691183299415757413911271049274668917009210059773577521441838036571667917702722654535990312422718970071071032558099601) := rfl
  have hBridge3 : q11EdgeS003G023082F04LogY = N3.frac (-145471729015) (954039898761) := rfl
  have hInt4 : (954039898761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (954039898761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (910192128427899129335121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-145471729015 : Int) * (-145471729015 : Int) * (910192128427899129335121 : Int) = (21162023942613592870225 : Int) * 954039898761 * 954039898761 := rfl
  have hBridge8 : (q11EdgeS003G023082F04LogY * q11EdgeS003G023082F04LogY) = N3.frac (21162023942613592870225) (910192128427899129335121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G023082F04LogY ^ 2) = (q11EdgeS003G023082F04LogY * q11EdgeS003G023082F04LogY) := pow_two q11EdgeS003G023082F04LogY
  have hBridge10 : (q11EdgeS003G023082F04LogY ^ 2) = N3.frac (21162023942613592870225) (910192128427899129335121) := hBridge9.trans hBridge8
  have hInt11 : (624691183299415757413911271049274668917009210059773577521441838036571667917702722654535990312422718970071071032558099601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (910192128427899129335121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (568588997737438102834446159444295537163642974276559910314106307433818830639094367057042094504104391687463831390957816326368069784665050425386721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4244103897249395270009259584772774465480288650897840980786037451454270731118187088300848225436110211650869140625 : Int) * (21162023942613592870225 : Int) * (568588997737438102834446159444295537163642974276559910314106307433818830639094367057042094504104391687463831390957816326368069784665050425386721 : Int) = (89813828288531362540803870821024952319207939348081631127968785797640073726515089672498835884796230671253820816141503875361972900390625 : Int) * 624691183299415757413911271049274668917009210059773577521441838036571667917702722654535990312422718970071071032558099601 * 910192128427899129335121 := rfl
  have hBridge15 : (q11EdgeS003G023082F04LogP5 * (q11EdgeS003G023082F04LogY ^ 2)) = N3.frac (89813828288531362540803870821024952319207939348081631127968785797640073726515089672498835884796230671253820816141503875361972900390625) (568588997737438102834446159444295537163642974276559910314106307433818830639094367057042094504104391687463831390957816326368069784665050425386721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (568588997737438102834446159444295537163642974276559910314106307433818830639094367057042094504104391687463831390957816326368069784665050425386721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (568588997737438102834446159444295537163642974276559910314106307433818830639094367057042094504104391687463831390957816326368069784665050425386721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (89813828288531362540803870821024952319207939348081631127968785797640073726515089672498835884796230671253820816141503875361972900390625 : Int) * 568588997737438102834446159444295537163642974276559910314106307433818830639094367057042094504104391687463831390957816326368069784665050425386721 = (89813828288531362540803870821024952319207939348081631127968785797640073726515089672498835884796230671253820816141503875361972900390625 : Int) * 568588997737438102834446159444295537163642974276559910314106307433818830639094367057042094504104391687463831390957816326368069784665050425386721 := rfl
  have hBridge19 : (q11EdgeS003G023082F04LogP5 * (q11EdgeS003G023082F04LogY ^ 2)) = q11EdgeS003G023082F04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G023082F04LogY ^ 2) 5 q11EdgeS003G023082F04LogP5 q11EdgeS003G023082F04LogP6 q11EdgeS003G023082F04LogP5_exact hBridge19
def q11EdgeS003G023082F04LogPositive : QI := ⟨((1058699594989 : Rat) / 274877906944), ((4234798380067 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G023082F04LogPositive_exact : logPos q11EdgeS003G023082F04LogArgument q11EdgeS003G023082F04LogK = q11EdgeS003G023082F04LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G023082F04LogArgument q11EdgeS003G023082F04LogK q11EdgeS003G023082F04LogDown q11EdgeS003G023082F04LogUp q11EdgeS003G023082F04LogY q11EdgeS003G023082F04LogH0 q11EdgeS003G023082F04LogP6 q11EdgeS003G023082F04LogPositive
    q11EdgeS003G023082F04LogDown_exact q11EdgeS003G023082F04LogUp_exact q11EdgeS003G023082F04LogY_exact q11EdgeS003G023082F04LogH0_exact q11EdgeS003G023082F04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G023082F04LogDown = N3.frac (404284084873) (549755813888) := rfl
  have hBridge5 : q11EdgeS003G023082F04LogUp = N3.frac (808568169747) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G023082F04LogY = N3.frac (-145471729015) (954039898761) := rfl
  have hBridge7 : q11EdgeS003G023082F04LogH0 = N3.frac (5386588323031120486989962104351539072570449847484798526686194636174487546852437665737534093828839415075037447027465071228) (5344580123783890368985685318977127722956634352733618385461224614312890936629234404933252361561838817855052496611885963253) := rfl
  have hBridge8 : q11EdgeS003G023082F04LogP6 = N3.frac (89813828288531362540803870821024952319207939348081631127968785797640073726515089672498835884796230671253820816141503875361972900390625) (568588997737438102834446159444295537163642974276559910314106307433818830639094367057042094504104391687463831390957816326368069784665050425386721) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (404284084873 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 404284084872 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G023082F04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (954039898761 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 954039898760 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-145471729015 : Int) * 1 < (0 : Int) * 954039898761 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 145471729014 rfl
  have hBridge16 : q11EdgeS003G023082F04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G023082F04LogY) = N3.frac (145471729015) (954039898761) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-145471729015) (954039898761))
  have hInt18 : (954039898761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (5344580123783890368985685318977127722956634352733618385461224614312890936629234404933252361561838817855052496611885963253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5098942680214835615869826155975142924884113893475276048066635005330151740758989258275458161986920873627434203039943979891169086229533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-145471729015 : Int) * (5386588323031120486989962104351539072570449847484798526686194636174487546852437665737534093828839415075037447027465071228 : Int) * (5098942680214835615869826155975142924884113893475276048066635005330151740758989258275458161986920873627434203039943979891169086229533 : Int) = (-783596316843346442895218600269346244263152899709956690605965352055121568672209928302349709811792511181746953384956816104057289280420 : Int) * 954039898761 * 5344580123783890368985685318977127722956634352733618385461224614312890936629234404933252361561838817855052496611885963253 := rfl
  have hBridge22 : (q11EdgeS003G023082F04LogY * q11EdgeS003G023082F04LogH0) = N3.frac (-783596316843346442895218600269346244263152899709956690605965352055121568672209928302349709811792511181746953384956816104057289280420) (5098942680214835615869826155975142924884113893475276048066635005330151740758989258275458161986920873627434203039943979891169086229533) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (5098942680214835615869826155975142924884113893475276048066635005330151740758989258275458161986920873627434203039943979891169086229533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5098942680214835615869826155975142924884113893475276048066635005330151740758989258275458161986920873627434203039943979891169086229533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-783596316843346442895218600269346244263152899709956690605965352055121568672209928302349709811792511181746953384956816104057289280420 : Int) * (5098942680214835615869826155975142924884113893475276048066635005330151740758989258275458161986920873627434203039943979891169086229533 : Int) = (-1567192633686692885790437200538692488526305799419913381211930704110243137344419856604699419623585022363493906769913632208114578560840 : Int) * 1 * 5098942680214835615869826155975142924884113893475276048066635005330151740758989258275458161986920873627434203039943979891169086229533 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G023082F04LogY * q11EdgeS003G023082F04LogH0)) = N3.frac (-1567192633686692885790437200538692488526305799419913381211930704110243137344419856604699419623585022363493906769913632208114578560840) (5098942680214835615869826155975142924884113893475276048066635005330151740758989258275458161986920873627434203039943979891169086229533) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (954039898761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (568588997737438102834446159444295537163642974276559910314106307433818830639094367057042094504104391687463831390957816326368069784665050425386721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (542456589838043905687678921099740978294566056268758144051421221254352058890536994875825813352811148344483483653078568898829826232184827778130907287113752681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (145471729015 : Int) * (89813828288531362540803870821024952319207939348081631127968785797640073726515089672498835884796230671253820816141503875361972900390625 : Int) * (542456589838043905687678921099740978294566056268758144051421221254352058890536994875825813352811148344483483653078568898829826232184827778130907287113752681 : Int) = (13065372890588975603864542576339207428333113132280686803547063994932877431648224345146175751736035026702067372049102989651229256801398587646484375 : Int) * 954039898761 * 568588997737438102834446159444295537163642974276559910314106307433818830639094367057042094504104391687463831390957816326368069784665050425386721 := rfl
  have hBridge32 : ((-q11EdgeS003G023082F04LogY) * q11EdgeS003G023082F04LogP6) = N3.frac (13065372890588975603864542576339207428333113132280686803547063994932877431648224345146175751736035026702067372049102989651229256801398587646484375) (542456589838043905687678921099740978294566056268758144051421221254352058890536994875825813352811148344483483653078568898829826232184827778130907287113752681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (954039898761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (954039898761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (910192128427899129335121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-145471729015 : Int) * (-145471729015 : Int) * (910192128427899129335121 : Int) = (21162023942613592870225 : Int) * 954039898761 * 954039898761 := rfl
  have hBridge37 : (q11EdgeS003G023082F04LogY * q11EdgeS003G023082F04LogY) = N3.frac (21162023942613592870225) (910192128427899129335121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G023082F04LogY ^ 2) = (q11EdgeS003G023082F04LogY * q11EdgeS003G023082F04LogY) := pow_two q11EdgeS003G023082F04LogY
  have hBridge39 : (q11EdgeS003G023082F04LogY ^ 2) = N3.frac (21162023942613592870225) (910192128427899129335121) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (910192128427899129335121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (910192128427899129335121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 910192128427899129335121 - (21162023942613592870225 : Int) * 1) * (910192128427899129335121 : Int) = (889030104485285536464896 : Int) * 1 * 910192128427899129335121 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G023082F04LogY ^ 2)) = N3.frac (889030104485285536464896) (910192128427899129335121) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (542456589838043905687678921099740978294566056268758144051421221254352058890536994875825813352811148344483483653078568898829826232184827778130907287113752681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (910192128427899129335121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (529844440179258372143158451435330234033285863665746249648786973125505119494605641041524015945727051666136938317433373445548375418718094690000191688546451456 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (889030104485285536464896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (13065372890588975603864542576339207428333113132280686803547063994932877431648224345146175751736035026702067372049102989651229256801398587646484375 : Int) * 910192128427899129335121 * (529844440179258372143158451435330234033285863665746249648786973125505119494605641041524015945727051666136938317433373445548375418718094690000191688546451456 : Int) = (13065372890588975603864542576339207428333113132280686803547063994932877431648224345146175751736035026702067372049102989651229256801398587646484375 : Int) * 542456589838043905687678921099740978294566056268758144051421221254352058890536994875825813352811148344483483653078568898829826232184827778130907287113752681 * (889030104485285536464896 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G023082F04LogY) * q11EdgeS003G023082F04LogP6) / ((1 : Rat) - (q11EdgeS003G023082F04LogY ^ 2))) = N3.frac (13065372890588975603864542576339207428333113132280686803547063994932877431648224345146175751736035026702067372049102989651229256801398587646484375) (529844440179258372143158451435330234033285863665746249648786973125505119494605641041524015945727051666136938317433373445548375418718094690000191688546451456) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (529844440179258372143158451435330234033285863665746249648786973125505119494605641041524015945727051666136938317433373445548375418718094690000191688546451456 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (264922220089629186071579225717665117016642931832873124824393486562752559747302820520762007972863525833068469158716686722774187709359047345000095844273225728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (13065372890588975603864542576339207428333113132280686803547063994932877431648224345146175751736035026702067372049102989651229256801398587646484375 : Int) * (264922220089629186071579225717665117016642931832873124824393486562752559747302820520762007972863525833068469158716686722774187709359047345000095844273225728 : Int) = (13065372890588975603864542576339207428333113132280686803547063994932877431648224345146175751736035026702067372049102989651229256801398587646484375 : Int) * 1 * 529844440179258372143158451435330234033285863665746249648786973125505119494605641041524015945727051666136938317433373445548375418718094690000191688546451456 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G023082F04LogY) * q11EdgeS003G023082F04LogP6) / ((1 : Rat) - (q11EdgeS003G023082F04LogY ^ 2)))) = N3.frac (13065372890588975603864542576339207428333113132280686803547063994932877431648224345146175751736035026702067372049102989651229256801398587646484375) (264922220089629186071579225717665117016642931832873124824393486562752559747302820520762007972863525833068469158716686722774187709359047345000095844273225728) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (6 : Rat) = N3.frac (6) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (6 : Int)
  have hBridge61 : (q11EdgeS003G023082F04LogK : Rat) = (6 : Rat) := by simp only [q11EdgeS003G023082F04LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS003G023082F04LogK : Rat) = N3.frac (6) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (6 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G023082F04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((808568169747 : Int) * 549755813888 - (404284084873 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS003G023082F04LogUp - q11EdgeS003G023082F04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (808568169746 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (404284084873 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (808568169746 : Int) = (1 : Int) * 1099511627776 * (404284084873 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G023082F04LogUp - q11EdgeS003G023082F04LogDown) / q11EdgeS003G023082F04LogDown) = N3.frac (1) (808568169746) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (5098942680214835615869826155975142924884113893475276048066635005330151740758989258275458161986920873627434203039943979891169086229533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (264922220089629186071579225717665117016642931832873124824393486562752559747302820520762007972863525833068469158716686722774187709359047345000095844273225728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (20399010946901447327511600380260214010281505751131230611478298465331947100542317180098674613910491489146272125221184877653612453620646645565007380009038381056 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-1567192633686692885790437200538692488526305799419913381211930704110243137344419856604699419623585022363493906769913632208114578560840 : Int) * 264922220089629186071579225717665117016642931832873124824393486562752559747302820520762007972863525833068469158716686722774187709359047345000095844273225728 - (13065372890588975603864542576339207428333113132280686803547063994932877431648224345146175751736035026702067372049102989651229256801398587646484375 : Int) * 5098942680214835615869826155975142924884113893475276048066635005330151740758989258275458161986920873627434203039943979891169086229533) * (20399010946901447327511600380260214010281505751131230611478298465331947100542317180098674613910491489146272125221184877653612453620646645565007380009038381056 : Int) = (-6269766439943760502013007400203027097987495850323890653577837451904334781722556135218595829552852484986225836302209374669488200928387369090835115310650523755 : Int) * 5098942680214835615869826155975142924884113893475276048066635005330151740758989258275458161986920873627434203039943979891169086229533 * 264922220089629186071579225717665117016642931832873124824393486562752559747302820520762007972863525833068469158716686722774187709359047345000095844273225728 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G023082F04LogY * q11EdgeS003G023082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS003G023082F04LogY) * q11EdgeS003G023082F04LogP6) / ((1 : Rat) - (q11EdgeS003G023082F04LogY ^ 2))))) = N3.frac (-6269766439943760502013007400203027097987495850323890653577837451904334781722556135218595829552852484986225836302209374669488200928387369090835115310650523755) (20399010946901447327511600380260214010281505751131230611478298465331947100542317180098674613910491489146272125221184877653612453620646645565007380009038381056) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (6 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G023082F04LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (20399010946901447327511600380260214010281505751131230611478298465331947100542317180098674613910491489146272125221184877653612453620646645565007380009038381056 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (9727006410074924148326683225755793576374771953168502145518445236841176557799490537690484339671369309018264830217926443888479449091265986235145273212928000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-6269766439943760502013007400203027097987495850323890653577837451904334781722556135218595829552852484986225836302209374669488200928387369090835115310650523755 : Int) * 500000000000000000000 + (2079441541679835928251 : Int) * 20399010946901447327511600380260214010281505751131230611478298465331947100542317180098674613910491489146272125221184877653612453620646645565007380009038381056) * (9727006410074924148326683225755793576374771953168502145518445236841176557799490537690484339671369309018264830217926443888479449091265986235145273212928000000000000000000000 : Int) = (37463824798771586510976415830723956974049170881628404683407003096509863984052555947330740720815690437018627150416919863000079130458109183097236826337431228357166248179523481 : Int) * 20399010946901447327511600380260214010281505751131230611478298465331947100542317180098674613910491489146272125221184877653612453620646645565007380009038381056 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G023082F04LogY * q11EdgeS003G023082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS003G023082F04LogY) * q11EdgeS003G023082F04LogP6) / ((1 : Rat) - (q11EdgeS003G023082F04LogY ^ 2))))) + ((q11EdgeS003G023082F04LogK : Rat) * L2.lo)) = N3.frac (37463824798771586510976415830723956974049170881628404683407003096509863984052555947330740720815690437018627150416919863000079130458109183097236826337431228357166248179523481) (9727006410074924148326683225755793576374771953168502145518445236841176557799490537690484339671369309018264830217926443888479449091265986235145273212928000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (5098942680214835615869826155975142924884113893475276048066635005330151740758989258275458161986920873627434203039943979891169086229533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (264922220089629186071579225717665117016642931832873124824393486562752559747302820520762007972863525833068469158716686722774187709359047345000095844273225728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (20399010946901447327511600380260214010281505751131230611478298465331947100542317180098674613910491489146272125221184877653612453620646645565007380009038381056 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-1567192633686692885790437200538692488526305799419913381211930704110243137344419856604699419623585022363493906769913632208114578560840 : Int) * 264922220089629186071579225717665117016642931832873124824393486562752559747302820520762007972863525833068469158716686722774187709359047345000095844273225728 + (13065372890588975603864542576339207428333113132280686803547063994932877431648224345146175751736035026702067372049102989651229256801398587646484375 : Int) * 5098942680214835615869826155975142924884113893475276048066635005330151740758989258275458161986920873627434203039943979891169086229533) * (20399010946901447327511600380260214010281505751131230611478298465331947100542317180098674613910491489146272125221184877653612453620646645565007380009038381056 : Int) = (-6269766437931693076862305157207887541231257906360591231206611684158086926502893010744769280400341419218876442190090999373926340522098063543419732813091930005 : Int) * 5098942680214835615869826155975142924884113893475276048066635005330151740758989258275458161986920873627434203039943979891169086229533 * 264922220089629186071579225717665117016642931832873124824393486562752559747302820520762007972863525833068469158716686722774187709359047345000095844273225728 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G023082F04LogY * q11EdgeS003G023082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS003G023082F04LogY) * q11EdgeS003G023082F04LogP6) / ((1 : Rat) - (q11EdgeS003G023082F04LogY ^ 2))))) = N3.frac (-6269766437931693076862305157207887541231257906360591231206611684158086926502893010744769280400341419218876442190090999373926340522098063543419732813091930005) (20399010946901447327511600380260214010281505751131230611478298465331947100542317180098674613910491489146272125221184877653612453620646645565007380009038381056) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (20399010946901447327511600380260214010281505751131230611478298465331947100542317180098674613910491489146272125221184877653612453620646645565007380009038381056 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (808568169746 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (20399010946901447327511600380260214010281505751131230611478298465331947100542317180098674613910491489146272125221184877653612453620646645565007380009038381056 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-6269766437931693076862305157207887541231257906360591231206611684158086926502893010744769280400341419218876442190090999373926340522098063543419732813091930005 : Int) * 808568169746 + (1 : Int) * 20399010946901447327511600380260214010281505751131230611478298465331947100542317180098674613910491489146272125221184877653612453620646645565007380009038381056) * (20399010946901447327511600380260214010281505751131230611478298465331947100542317180098674613910491489146272125221184877653612453620646645565007380009038381056 : Int) = (-6269766437906464516414137253589635727164305240163890113272308983908593820276978631649281797297522153748623532137262044607329803104147103443444253304717541269 : Int) * 20399010946901447327511600380260214010281505751131230611478298465331947100542317180098674613910491489146272125221184877653612453620646645565007380009038381056 * 808568169746 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G023082F04LogY * q11EdgeS003G023082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS003G023082F04LogY) * q11EdgeS003G023082F04LogP6) / ((1 : Rat) - (q11EdgeS003G023082F04LogY ^ 2))))) + ((q11EdgeS003G023082F04LogUp - q11EdgeS003G023082F04LogDown) / q11EdgeS003G023082F04LogDown)) = N3.frac (-6269766437906464516414137253589635727164305240163890113272308983908593820276978631649281797297522153748623532137262044607329803104147103443444253304717541269) (20399010946901447327511600380260214010281505751131230611478298465331947100542317180098674613910491489146272125221184877653612453620646645565007380009038381056) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (6 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G023082F04LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (20399010946901447327511600380260214010281505751131230611478298465331947100542317180098674613910491489146272125221184877653612453620646645565007380009038381056 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (9727006410074924148326683225755793576374771953168502145518445236841176557799490537690484339671369309018264830217926443888479449091265986235145273212928000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-6269766437906464516414137253589635727164305240163890113272308983908593820276978631649281797297522153748623532137262044607329803104147103443444253304717541269 : Int) * 250000000000000000000 + (1039720770839917964127 : Int) * 20399010946901447327511600380260214010281505751131230611478298465331947100542317180098674613910491489146272125221184877653612453620646645565007380009038381056) * (9727006410074924148326683225755793576374771953168502145518445236841176557799490537690484339671369309018264830217926443888479449091265986235145273212928000000000000000000000 : Int) = (37463824799743044939226377784981349883475030434222380620471754484345618543147198250016147269725156338545170935439851094974221219622636778099083395745684355626620271674269799 : Int) * 20399010946901447327511600380260214010281505751131230611478298465331947100542317180098674613910491489146272125221184877653612453620646645565007380009038381056 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G023082F04LogY * q11EdgeS003G023082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS003G023082F04LogY) * q11EdgeS003G023082F04LogP6) / ((1 : Rat) - (q11EdgeS003G023082F04LogY ^ 2))))) + ((q11EdgeS003G023082F04LogUp - q11EdgeS003G023082F04LogDown) / q11EdgeS003G023082F04LogDown)) + ((q11EdgeS003G023082F04LogK : Rat) * L2.hi)) = N3.frac (37463824799743044939226377784981349883475030434222380620471754484345618543147198250016147269725156338545170935439851094974221219622636778099083395745684355626620271674269799) (9727006410074924148326683225755793576374771953168502145518445236841176557799490537690484339671369309018264830217926443888479449091265986235145273212928000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (9727006410074924148326683225755793576374771953168502145518445236841176557799490537690484339671369309018264830217926443888479449091265986235145273212928000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (4234798379956 : Int) * 9727006410074924148326683225755793576374771953168502145518445236841176557799490537690484339671369309018264830217926443888479449091265986235145273212928000000000000000000000 ≤ (37463824798771586510976415830723956974049170881628404683407003096509863984052555947330740720815690437018627150416919863000079130458109183097236826337431228357166248179523481 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5306549988262288508118354143555643135509460082273857470513759703735169489118012790564187620940502766689656610859011402909713588696689541622740694171863850514659266323808256 rfl
  have hInt115 : (37463824798771586510976415830723956974049170881628404683407003096509863984052555947330740720815690437018627150416919863000079130458109183097236826337431228357166248179523481 : Int) * 1099511627776 < ((4234798379956 : Int)+1) * 9727006410074924148326683225755793576374771953168502145518445236841176557799490537690484339671369309018264830217926443888479449091265986235145273212928000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4420456421812635640208329082200150440865311870894644675004685533106007068681477747126296718730866542328608219358915040978765860394576444612404579041064149485340733676191743 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G023082F04LogY * q11EdgeS003G023082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS003G023082F04LogY) * q11EdgeS003G023082F04LogP6) / ((1 : Rat) - (q11EdgeS003G023082F04LogY ^ 2))))) + ((q11EdgeS003G023082F04LogK : Rat) * L2.lo))) = N3.frac (4234798379956) 1099511627776 := root129_rdn_cert (4234798379956 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (9727006410074924148326683225755793576374771953168502145518445236841176557799490537690484339671369309018264830217926443888479449091265986235145273212928000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((4234798380067 : Int)-1) * 9727006410074924148326683225755793576374771953168502145518445236841176557799490537690484339671369309018264830217926443888479449091265986235145273212928000000000000000000000 < (37463824799743044939226377784981349883475030434222380620471754484345618543147198250016147269725156338545170935439851094974221219622636778099083395745684355626620271674269799 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3465682641850803527799330435245719994846111007578351415530364654569091197274304276388321299307359116579853641685128973580042047208234311626521693429671386015731554686337023 rfl
  have hInt119 : (37463824799743044939226377784981349883475030434222380620471754484345618543147198250016147269725156338545170935439851094974221219622636778099083395745684355626620271674269799 : Int) * 1099511627776 ≤ (4234798380067 : Int) * 9727006410074924148326683225755793576374771953168502145518445236841176557799490537690484339671369309018264830217926443888479449091265986235145273212928000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6261323768224120620527352790510073581528660945590150729988080582272085360525186261302163040364010192438411188532797470308437401883031674608623579783256613984268445313662976 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G023082F04LogY * q11EdgeS003G023082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS003G023082F04LogY) * q11EdgeS003G023082F04LogP6) / ((1 : Rat) - (q11EdgeS003G023082F04LogY ^ 2))))) + ((q11EdgeS003G023082F04LogUp - q11EdgeS003G023082F04LogDown) / q11EdgeS003G023082F04LogDown)) + ((q11EdgeS003G023082F04LogK : Rat) * L2.hi))) = N3.frac (4234798380067) 1099511627776 := root129_rup_cert (4234798380067 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G023082F04LogPositive.lo = N3.frac (1058699594989) (274877906944) := rfl
  have hBridge122 : q11EdgeS003G023082F04LogPositive.hi = N3.frac (4234798380067) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (4234798379956 : Int) * 274877906944 = (1058699594989 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G023082F04LogY * q11EdgeS003G023082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS003G023082F04LogY) * q11EdgeS003G023082F04LogP6) / ((1 : Rat) - (q11EdgeS003G023082F04LogY ^ 2))))) + ((q11EdgeS003G023082F04LogK : Rat) * L2.lo))) = q11EdgeS003G023082F04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (4234798380067 : Int) * 1099511627776 = (4234798380067 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G023082F04LogY * q11EdgeS003G023082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS003G023082F04LogY) * q11EdgeS003G023082F04LogP6) / ((1 : Rat) - (q11EdgeS003G023082F04LogY ^ 2))))) + ((q11EdgeS003G023082F04LogUp - q11EdgeS003G023082F04LogDown) / q11EdgeS003G023082F04LogDown)) + ((q11EdgeS003G023082F04LogK : Rat) * L2.hi))) = q11EdgeS003G023082F04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G023082F04LogValue : QI := ⟨((1058699594989 : Rat) / 274877906944), ((4234798380067 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G023082F04LogValue_exact : logI q11EdgeS003G023082F04LogArgument = q11EdgeS003G023082F04LogValue := by
  refine q11LogI082_exact q11EdgeS003G023082F04LogArgument q11EdgeS003G023082F04LogK q11EdgeS003G023082F04LogPositive q11EdgeS003G023082F04LogValue q11EdgeS003G023082F04LogK_exact q11EdgeS003G023082F04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G023082F04LogArgument = N3.frac (1227858784484979814597355213797388944561863161) (26088651622897043640572477753245104025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (26088651622897043640572477753245104025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26088651622897043640572477753245104024999999 rfl
  have hInt7 : (0 : Int) * 26088651622897043640572477753245104025000000 < (1227858784484979814597355213797388944561863161 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1227858784484979814597355213797388944561863160 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G023082F04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G023082F04LogPositive.lo = N3.frac (1058699594989) (274877906944) := rfl
  have hBridge10 : q11EdgeS003G023082F04LogPositive.hi = N3.frac (4234798380067) (1099511627776) := rfl
  have hBridge11 : q11EdgeS003G023082F04LogValue.lo = N3.frac (1058699594989) (274877906944) := rfl
  have hBridge12 : q11EdgeS003G023082F04LogValue.hi = N3.frac (4234798380067) (1099511627776) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1058699594989 : Int) * 274877906944 = (1058699594989 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS003G023082F04LogPositive.lo = q11EdgeS003G023082F04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4234798380067 : Int) * 1099511627776 = (4234798380067 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS003G023082F04LogPositive.hi = q11EdgeS003G023082F04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G023082F04AtanMagnitude : Rat := ((35000495743759950866869 : Rat) / 1680500573050000000000)
def q11EdgeS003G023082F04AtanReduced : Rat := ((1680500573050000000000 : Rat) / 35000495743759950866869)
def q11EdgeS003G023082F04AtanRatio : Rat := ((1680500573050000000000 : Rat) / 35000495743759950866869)
def q11EdgeS003G023082F04AtanDown : Rat := ((52791535699 : Rat) / 1099511627776)
def q11EdgeS003G023082F04AtanUp : Rat := ((13197883925 : Rat) / 274877906944)
def q11EdgeS003G023082F04AtanIndex : Nat := 0
theorem q11EdgeS003G023082F04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G023082F04AtanArgument = q11EdgeS003G023082F04AtanMagnitude := by
  have hBridge1 : q11EdgeS003G023082F04AtanArgument = N3.frac (35000495743759950866869) (1680500573050000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1680500573050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1680500573049999999999 rfl
  have hInt5 : (0 : Int) * 1680500573050000000000 ≤ (35000495743759950866869 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 35000495743759950866869 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G023082F04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G023082F04AtanMagnitude = N3.frac (35000495743759950866869) (1680500573050000000000) := rfl
  have hInt8 : (1680500573050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1680500573050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (35000495743759950866869 : Int) * 1680500573050000000000 = (35000495743759950866869 : Int) * 1680500573050000000000 := rfl
  have hBridge11 : q11EdgeS003G023082F04AtanArgument = q11EdgeS003G023082F04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G023082F04AtanReduced_exact : q11AtanPArg082 q11EdgeS003G023082F04AtanMagnitude = q11EdgeS003G023082F04AtanReduced := by
  have hBridge1 : q11EdgeS003G023082F04AtanMagnitude = N3.frac (35000495743759950866869) (1680500573050000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1680500573050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1680500573049999999999 rfl
  have hInt5 : (1 : Int) * 1680500573050000000000 < (35000495743759950866869 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33319995170709950866868 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G023082F04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1680500573050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (35000495743759950866869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (35000495743759950866869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 1680500573050000000000 * (35000495743759950866869 : Int) = (1680500573050000000000 : Int) * 1 * (35000495743759950866869 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G023082F04AtanMagnitude) = N3.frac (1680500573050000000000) (35000495743759950866869) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G023082F04AtanReduced = N3.frac (1680500573050000000000) (35000495743759950866869) := rfl
  have hInt14 : (35000495743759950866869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (35000495743759950866869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1680500573050000000000 : Int) * 35000495743759950866869 = (1680500573050000000000 : Int) * 35000495743759950866869 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G023082F04AtanMagnitude) = q11EdgeS003G023082F04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G023082F04AtanIndex_exact : atIdx q11EdgeS003G023082F04AtanReduced = q11EdgeS003G023082F04AtanIndex := by
  have hBridge1 : q11EdgeS003G023082F04AtanReduced = N3.frac (1680500573050000000000) (35000495743759950866869) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (35000495743759950866869 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 35000495743759950866868 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (1680500573050000000000 : Int) * 8 < (1 : Int) * 35000495743759950866869 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21556491159359950866868 rfl
  have hBridge13 : q11EdgeS003G023082F04AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS003G023082F04AtanIndex]
theorem q11EdgeS003G023082F04AtanRatio_exact : (q11EdgeS003G023082F04AtanReduced - (q11EdgeS003G023082F04AtanIndex : Rat) / 4) / (1 + q11EdgeS003G023082F04AtanReduced * ((q11EdgeS003G023082F04AtanIndex : Rat) / 4)) = q11EdgeS003G023082F04AtanRatio := by
  have hBridge1 : q11EdgeS003G023082F04AtanReduced = N3.frac (1680500573050000000000) (35000495743759950866869) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS003G023082F04AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS003G023082F04AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS003G023082F04AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G023082F04AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (35000495743759950866869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (35000495743759950866869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1680500573050000000000 : Int) * 1 - (0 : Int) * 35000495743759950866869) * (35000495743759950866869 : Int) = (1680500573050000000000 : Int) * 35000495743759950866869 * 1 := rfl
  have hBridge16 : (q11EdgeS003G023082F04AtanReduced - ((q11EdgeS003G023082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (1680500573050000000000) (35000495743759950866869) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (35000495743759950866869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1680500573050000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 35000495743759950866869 * 1 := rfl
  have hBridge22 : (q11EdgeS003G023082F04AtanReduced * ((q11EdgeS003G023082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G023082F04AtanReduced * ((q11EdgeS003G023082F04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (35000495743759950866869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (35000495743759950866869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1680500573050000000000 : Int) * 1 * (35000495743759950866869 : Int) = (1680500573050000000000 : Int) * 35000495743759950866869 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G023082F04AtanReduced - ((q11EdgeS003G023082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G023082F04AtanReduced * ((q11EdgeS003G023082F04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (1680500573050000000000) (35000495743759950866869) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G023082F04AtanRatio = N3.frac (1680500573050000000000) (35000495743759950866869) := rfl
  have hInt35 : (35000495743759950866869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (35000495743759950866869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (1680500573050000000000 : Int) * 35000495743759950866869 = (1680500573050000000000 : Int) * 35000495743759950866869 := rfl
  have hBridge38 : ((q11EdgeS003G023082F04AtanReduced - ((q11EdgeS003G023082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G023082F04AtanReduced * ((q11EdgeS003G023082F04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G023082F04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G023082F04AtanDown_exact : rdn q11EdgeS003G023082F04AtanRatio = q11EdgeS003G023082F04AtanDown := by
  have hBridge1 : q11EdgeS003G023082F04AtanRatio = N3.frac (1680500573050000000000) (35000495743759950866869) := rfl
  have hInt2 : 0 < (35000495743759950866869 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (52791535699 : Int) * 35000495743759950866869 ≤ (1680500573050000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13305294361999190143569 rfl
  have hInt4 : (1680500573050000000000 : Int) * 1099511627776 < ((52791535699 : Int)+1) * 35000495743759950866869 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21695201381760760723299 rfl
  have hBridge5 : (rdn q11EdgeS003G023082F04AtanRatio) = N3.frac (52791535699) 1099511627776 := root129_rdn_cert (52791535699 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G023082F04AtanDown = N3.frac (52791535699) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (52791535699 : Int) * 1099511627776 = (52791535699 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G023082F04AtanRatio) = q11EdgeS003G023082F04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G023082F04AtanUp_exact : rup q11EdgeS003G023082F04AtanRatio = q11EdgeS003G023082F04AtanUp := by
  have hBridge1 : q11EdgeS003G023082F04AtanRatio = N3.frac (1680500573050000000000) (35000495743759950866869) := rfl
  have hInt2 : 0 < (35000495743759950866869 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((52791535700 : Int)-1) * 35000495743759950866869 < (1680500573050000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13305294361999190143568 rfl
  have hInt4 : (1680500573050000000000 : Int) * 1099511627776 ≤ (52791535700 : Int) * 35000495743759950866869 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 21695201381760760723300 rfl
  have hBridge5 : (rup q11EdgeS003G023082F04AtanRatio) = N3.frac (52791535700) 1099511627776 := root129_rup_cert (52791535700 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G023082F04AtanUp = N3.frac (13197883925) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (52791535700 : Int) * 274877906944 = (13197883925 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G023082F04AtanRatio) = q11EdgeS003G023082F04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G023082F04AtanH0 : Rat := ((1277232820647175125876666957190096658484865892241434301087068647573325577987402093090851779925152509247303241410836353315179 : Rat) / (495 * 2 ^ 400))
def q11EdgeS003G023082F04AtanH1 : Rat := ((351951175538715324616602885242474920843157567113452017558161933145570222572644725144342302830363341 : Rat) / (495 * 2 ^ 320))
def q11EdgeS003G023082F04AtanH2 : Rat := ((174630346647838362127326778374923616422263360038849811422854577280294010299 : Rat) / (495 * 2 ^ 240))
def q11EdgeS003G023082F04AtanH3 : Rat := ((144429722153401948190875175811040904497483385535535 : Rat) / (693 * 2 ^ 160))
def q11EdgeS003G023082F04AtanH4 : Rat := ((13273101499587791799000527 : Rat) / (99 * 2 ^ 80))
def q11EdgeS003G023082F04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G023082F04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G023082F04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G023082F04AtanP1 : Rat := ((2786946241458791418601 : Rat) / (1 * 2 ^ 80))
def q11EdgeS003G023082F04AtanP2 : Rat := ((7767069352781284120156718423463918008797201 : Rat) / (1 * 2 ^ 160))
def q11EdgeS003G023082F04AtanP3 : Rat := ((21646404739883567440558635007537347477691487445865060044508135801 : Rat) / (1 * 2 ^ 240))
def q11EdgeS003G023082F04AtanP4 : Rat := ((60327366330914275794357471083969768119091362271731066810191454853954405864426745434401 : Rat) / (1 * 2 ^ 320))
def q11EdgeS003G023082F04AtanP5 : Rat := ((168129126853049180997744208040751560927060639524725066817356041777360280986106262949382239256135334776693001 : Rat) / (1 * 2 ^ 400))
def q11EdgeS003G023082F04AtanP6 : Rat := ((468566838162853774986849766691070815328501803958419785021803158009692484572065967472026064516926811248097454783000272480257911601 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS003G023082F04AtanH6_exact : hsum (-q11EdgeS003G023082F04AtanDown ^ 2) 6 0 = q11EdgeS003G023082F04AtanH6 := by
  have hBridge1 : q11EdgeS003G023082F04AtanDown = N3.frac (52791535699) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (52791535699 : Int) * (52791535699 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2786946241458791418601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G023082F04AtanDown * q11EdgeS003G023082F04AtanDown) = N3.frac (2786946241458791418601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G023082F04AtanDown ^ 2) = (q11EdgeS003G023082F04AtanDown * q11EdgeS003G023082F04AtanDown) := pow_two q11EdgeS003G023082F04AtanDown
  have hBridge8 : (q11EdgeS003G023082F04AtanDown ^ 2) = N3.frac (2786946241458791418601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G023082F04AtanDown ^ 2)) = N3.frac (-2786946241458791418601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2786946241458791418601) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G023082F04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G023082F04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G023082F04AtanH5_exact : hsum (-q11EdgeS003G023082F04AtanDown ^ 2) 5 1 = q11EdgeS003G023082F04AtanH5 := by
  have hBridge1 : q11EdgeS003G023082F04AtanDown = N3.frac (52791535699) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (52791535699 : Int) * (52791535699 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2786946241458791418601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G023082F04AtanDown * q11EdgeS003G023082F04AtanDown) = N3.frac (2786946241458791418601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G023082F04AtanDown ^ 2) = (q11EdgeS003G023082F04AtanDown * q11EdgeS003G023082F04AtanDown) := pow_two q11EdgeS003G023082F04AtanDown
  have hBridge8 : (q11EdgeS003G023082F04AtanDown ^ 2) = N3.frac (2786946241458791418601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G023082F04AtanDown ^ 2)) = N3.frac (-2786946241458791418601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2786946241458791418601) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G023082F04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G023082F04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-2786946241458791418601 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G023082F04AtanDown ^ 2)) * q11EdgeS003G023082F04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G023082F04AtanDown ^ 2)) * q11EdgeS003G023082F04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G023082F04AtanDown ^ 2)) * q11EdgeS003G023082F04AtanH6)) = q11EdgeS003G023082F04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G023082F04AtanDown ^ 2) 5 0 q11EdgeS003G023082F04AtanH6 q11EdgeS003G023082F04AtanH5 q11EdgeS003G023082F04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_b3fe29b996830e37 : q11EdgeS003G023082F04AtanH4 = N3.frac (13273101499587791799000527) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G023082F04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G023082F04AtanH4_exact : hsum (-q11EdgeS003G023082F04AtanDown ^ 2) 4 2 = q11EdgeS003G023082F04AtanH4 := by
  have hBridge1 : q11EdgeS003G023082F04AtanDown = N3.frac (52791535699) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (52791535699 : Int) * (52791535699 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2786946241458791418601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G023082F04AtanDown * q11EdgeS003G023082F04AtanDown) = N3.frac (2786946241458791418601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G023082F04AtanDown ^ 2) = (q11EdgeS003G023082F04AtanDown * q11EdgeS003G023082F04AtanDown) := pow_two q11EdgeS003G023082F04AtanDown
  have hBridge8 : (q11EdgeS003G023082F04AtanDown ^ 2) = N3.frac (2786946241458791418601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G023082F04AtanDown ^ 2)) = N3.frac (-2786946241458791418601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2786946241458791418601) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G023082F04AtanH4 = N3.frac (13273101499587791799000527) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_b3fe29b996830e37
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G023082F04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-2786946241458791418601 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-2786946241458791418601 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G023082F04AtanDown ^ 2)) * q11EdgeS003G023082F04AtanH5) = N3.frac (-2786946241458791418601) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-2786946241458791418601 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13273101499587791799000527 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G023082F04AtanDown ^ 2)) * q11EdgeS003G023082F04AtanH5)) = N3.frac (13273101499587791799000527) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13273101499587791799000527 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13273101499587791799000527 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G023082F04AtanDown ^ 2)) * q11EdgeS003G023082F04AtanH5)) = q11EdgeS003G023082F04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G023082F04AtanDown ^ 2) 4 1 q11EdgeS003G023082F04AtanH5 q11EdgeS003G023082F04AtanH4 q11EdgeS003G023082F04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_1223678a25baebc6 : q11EdgeS003G023082F04AtanH3 = N3.frac (144429722153401948190875175811040904497483385535535) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G023082F04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G023082F04AtanH3_exact : hsum (-q11EdgeS003G023082F04AtanDown ^ 2) 3 3 = q11EdgeS003G023082F04AtanH3 := by
  have hBridge1 : q11EdgeS003G023082F04AtanDown = N3.frac (52791535699) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (52791535699 : Int) * (52791535699 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2786946241458791418601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G023082F04AtanDown * q11EdgeS003G023082F04AtanDown) = N3.frac (2786946241458791418601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G023082F04AtanDown ^ 2) = (q11EdgeS003G023082F04AtanDown * q11EdgeS003G023082F04AtanDown) := pow_two q11EdgeS003G023082F04AtanDown
  have hBridge8 : (q11EdgeS003G023082F04AtanDown ^ 2) = N3.frac (2786946241458791418601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G023082F04AtanDown ^ 2)) = N3.frac (-2786946241458791418601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2786946241458791418601) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G023082F04AtanH3 = N3.frac (144429722153401948190875175811040904497483385535535) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_1223678a25baebc6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G023082F04AtanH4 = N3.frac (13273101499587791799000527) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_b3fe29b996830e37
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-2786946241458791418601 : Int) * (13273101499587791799000527 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-36991420336777244469946089695873492636276602727 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G023082F04AtanDown ^ 2)) * q11EdgeS003G023082F04AtanH4) = N3.frac (-36991420336777244469946089695873492636276602727) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-36991420336777244469946089695873492636276602727 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144429722153401948190875175811040904497483385535535 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G023082F04AtanDown ^ 2)) * q11EdgeS003G023082F04AtanH4)) = N3.frac (144429722153401948190875175811040904497483385535535) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144429722153401948190875175811040904497483385535535 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144429722153401948190875175811040904497483385535535 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G023082F04AtanDown ^ 2)) * q11EdgeS003G023082F04AtanH4)) = q11EdgeS003G023082F04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G023082F04AtanDown ^ 2) 3 2 q11EdgeS003G023082F04AtanH4 q11EdgeS003G023082F04AtanH3 q11EdgeS003G023082F04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_40329e24c1490441 : q11EdgeS003G023082F04AtanH2 = N3.frac (174630346647838362127326778374923616422263360038849811422854577280294010299) (((495 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G023082F04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G023082F04AtanH2_exact : hsum (-q11EdgeS003G023082F04AtanDown ^ 2) 2 4 = q11EdgeS003G023082F04AtanH2 := by
  have hBridge1 : q11EdgeS003G023082F04AtanDown = N3.frac (52791535699) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (52791535699 : Int) * (52791535699 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2786946241458791418601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G023082F04AtanDown * q11EdgeS003G023082F04AtanDown) = N3.frac (2786946241458791418601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G023082F04AtanDown ^ 2) = (q11EdgeS003G023082F04AtanDown * q11EdgeS003G023082F04AtanDown) := pow_two q11EdgeS003G023082F04AtanDown
  have hBridge8 : (q11EdgeS003G023082F04AtanDown ^ 2) = N3.frac (2786946241458791418601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G023082F04AtanDown ^ 2)) = N3.frac (-2786946241458791418601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2786946241458791418601) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G023082F04AtanH2 = N3.frac (174630346647838362127326778374923616422263360038849811422854577280294010299) (((495 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_40329e24c1490441
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G023082F04AtanH3 = N3.frac (144429722153401948190875175811040904497483385535535) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_1223678a25baebc6
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((99 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-2786946241458791418601 : Int) * (144429722153401948190875175811040904497483385535535 : Int) * (((99 * 2 ^ 240 : Nat) : Int) : Int) = (-57502553044337300283934839725063328931509150367293086236887329535069505 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G023082F04AtanDown ^ 2)) * q11EdgeS003G023082F04AtanH3) = N3.frac (-57502553044337300283934839725063328931509150367293086236887329535069505) (((99 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 240 : Nat) : Int) + (-57502553044337300283934839725063328931509150367293086236887329535069505 : Int) * 5) * (((495 * 2 ^ 240 : Nat) : Int) : Int) = (174630346647838362127326778374923616422263360038849811422854577280294010299 : Int) * 5 * ((99 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G023082F04AtanDown ^ 2)) * q11EdgeS003G023082F04AtanH3)) = N3.frac (174630346647838362127326778374923616422263360038849811422854577280294010299) (((495 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (174630346647838362127326778374923616422263360038849811422854577280294010299 : Int) * ((495 * 2 ^ 240 : Nat) : Int) = (174630346647838362127326778374923616422263360038849811422854577280294010299 : Int) * ((495 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G023082F04AtanDown ^ 2)) * q11EdgeS003G023082F04AtanH3)) = q11EdgeS003G023082F04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G023082F04AtanDown ^ 2) 2 3 q11EdgeS003G023082F04AtanH3 q11EdgeS003G023082F04AtanH2 q11EdgeS003G023082F04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_f0dcee04d76a50d4 : q11EdgeS003G023082F04AtanH1 = N3.frac (351951175538715324616602885242474920843157567113452017558161933145570222572644725144342302830363341) (((495 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G023082F04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G023082F04AtanH1_exact : hsum (-q11EdgeS003G023082F04AtanDown ^ 2) 1 5 = q11EdgeS003G023082F04AtanH1 := by
  have hBridge1 : q11EdgeS003G023082F04AtanDown = N3.frac (52791535699) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (52791535699 : Int) * (52791535699 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2786946241458791418601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G023082F04AtanDown * q11EdgeS003G023082F04AtanDown) = N3.frac (2786946241458791418601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G023082F04AtanDown ^ 2) = (q11EdgeS003G023082F04AtanDown * q11EdgeS003G023082F04AtanDown) := pow_two q11EdgeS003G023082F04AtanDown
  have hBridge8 : (q11EdgeS003G023082F04AtanDown ^ 2) = N3.frac (2786946241458791418601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G023082F04AtanDown ^ 2)) = N3.frac (-2786946241458791418601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2786946241458791418601) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G023082F04AtanH1 = N3.frac (351951175538715324616602885242474920843157567113452017558161933145570222572644725144342302830363341) (((495 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_f0dcee04d76a50d4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G023082F04AtanH2 = N3.frac (174630346647838362127326778374923616422263360038849811422854577280294010299) (((495 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_40329e24c1490441
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-2786946241458791418601 : Int) * (174630346647838362127326778374923616422263360038849811422854577280294010299 : Int) * (((495 * 2 ^ 320 : Nat) : Int) : Int) = (-486685388234838978575696275501178066288679075395689483099932145096032181160965609446441514171699 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((495 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G023082F04AtanDown ^ 2)) * q11EdgeS003G023082F04AtanH2) = N3.frac (-486685388234838978575696275501178066288679075395689483099932145096032181160965609446441514171699) (((495 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 320 : Nat) : Int) + (-486685388234838978575696275501178066288679075395689483099932145096032181160965609446441514171699 : Int) * 3) * (((495 * 2 ^ 320 : Nat) : Int) : Int) = (351951175538715324616602885242474920843157567113452017558161933145570222572644725144342302830363341 : Int) * 3 * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G023082F04AtanDown ^ 2)) * q11EdgeS003G023082F04AtanH2)) = N3.frac (351951175538715324616602885242474920843157567113452017558161933145570222572644725144342302830363341) (((495 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (351951175538715324616602885242474920843157567113452017558161933145570222572644725144342302830363341 : Int) * ((495 * 2 ^ 320 : Nat) : Int) = (351951175538715324616602885242474920843157567113452017558161933145570222572644725144342302830363341 : Int) * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G023082F04AtanDown ^ 2)) * q11EdgeS003G023082F04AtanH2)) = q11EdgeS003G023082F04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G023082F04AtanDown ^ 2) 1 4 q11EdgeS003G023082F04AtanH2 q11EdgeS003G023082F04AtanH1 q11EdgeS003G023082F04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_a0f51c6ec700041f : q11EdgeS003G023082F04AtanH0 = N3.frac (1277232820647175125876666957190096658484865892241434301087068647573325577987402093090851779925152509247303241410836353315179) (((495 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G023082F04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G023082F04AtanH0_exact : hsum (-q11EdgeS003G023082F04AtanDown ^ 2) 0 6 = q11EdgeS003G023082F04AtanH0 := by
  have hBridge1 : q11EdgeS003G023082F04AtanDown = N3.frac (52791535699) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (52791535699 : Int) * (52791535699 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2786946241458791418601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G023082F04AtanDown * q11EdgeS003G023082F04AtanDown) = N3.frac (2786946241458791418601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G023082F04AtanDown ^ 2) = (q11EdgeS003G023082F04AtanDown * q11EdgeS003G023082F04AtanDown) := pow_two q11EdgeS003G023082F04AtanDown
  have hBridge8 : (q11EdgeS003G023082F04AtanDown ^ 2) = N3.frac (2786946241458791418601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G023082F04AtanDown ^ 2)) = N3.frac (-2786946241458791418601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2786946241458791418601) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G023082F04AtanH0 = N3.frac (1277232820647175125876666957190096658484865892241434301087068647573325577987402093090851779925152509247303241410836353315179) (((495 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_a0f51c6ec700041f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G023082F04AtanH1 = N3.frac (351951175538715324616602885242474920843157567113452017558161933145570222572644725144342302830363341) (((495 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_f0dcee04d76a50d4
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-2786946241458791418601 : Int) * (351951175538715324616602885242474920843157567113452017558161933145570222572644725144342302830363341 : Int) * (((495 * 2 ^ 400 : Nat) : Int) : Int) = (-980869005844626003013032951394219308338475209031337764107733914294994910934298250822669948515717313468828715673655905941 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G023082F04AtanDown ^ 2)) * q11EdgeS003G023082F04AtanH1) = N3.frac (-980869005844626003013032951394219308338475209031337764107733914294994910934298250822669948515717313468828715673655905941) (((495 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 400 : Nat) : Int) + (-980869005844626003013032951394219308338475209031337764107733914294994910934298250822669948515717313468828715673655905941 : Int) * 1) * (((495 * 2 ^ 400 : Nat) : Int) : Int) = (1277232820647175125876666957190096658484865892241434301087068647573325577987402093090851779925152509247303241410836353315179 : Int) * 1 * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G023082F04AtanDown ^ 2)) * q11EdgeS003G023082F04AtanH1)) = N3.frac (1277232820647175125876666957190096658484865892241434301087068647573325577987402093090851779925152509247303241410836353315179) (((495 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (1277232820647175125876666957190096658484865892241434301087068647573325577987402093090851779925152509247303241410836353315179 : Int) * ((495 * 2 ^ 400 : Nat) : Int) = (1277232820647175125876666957190096658484865892241434301087068647573325577987402093090851779925152509247303241410836353315179 : Int) * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G023082F04AtanDown ^ 2)) * q11EdgeS003G023082F04AtanH1)) = q11EdgeS003G023082F04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G023082F04AtanDown ^ 2) 0 5 q11EdgeS003G023082F04AtanH1 q11EdgeS003G023082F04AtanH0 q11EdgeS003G023082F04AtanH1_exact hBridge33
theorem q11EdgeS003G023082F04AtanP0_exact : (q11EdgeS003G023082F04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G023082F04AtanP0 := by
  have hBridge1 : q11EdgeS003G023082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G023082F04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_2b0fc516b1f53f66 : q11EdgeS003G023082F04AtanP1 = N3.frac (2786946241458791418601) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G023082F04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G023082F04AtanP1_exact : (q11EdgeS003G023082F04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G023082F04AtanP1 := by
  have hBridge1 : q11EdgeS003G023082F04AtanP1 = N3.frac (2786946241458791418601) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_2b0fc516b1f53f66
  have hBridge2 : q11EdgeS003G023082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G023082F04AtanDown = N3.frac (52791535699) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (52791535699 : Int) * (52791535699 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2786946241458791418601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G023082F04AtanDown * q11EdgeS003G023082F04AtanDown) = N3.frac (2786946241458791418601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G023082F04AtanDown ^ 2) = (q11EdgeS003G023082F04AtanDown * q11EdgeS003G023082F04AtanDown) := pow_two q11EdgeS003G023082F04AtanDown
  have hBridge10 : (q11EdgeS003G023082F04AtanDown ^ 2) = N3.frac (2786946241458791418601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (2786946241458791418601 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2786946241458791418601 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G023082F04AtanP0 * (q11EdgeS003G023082F04AtanDown ^ 2)) = N3.frac (2786946241458791418601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2786946241458791418601 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (2786946241458791418601 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G023082F04AtanP0 * (q11EdgeS003G023082F04AtanDown ^ 2)) = q11EdgeS003G023082F04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G023082F04AtanDown ^ 2) 0 q11EdgeS003G023082F04AtanP0 q11EdgeS003G023082F04AtanP1 q11EdgeS003G023082F04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_39984c32c93bc773 : q11EdgeS003G023082F04AtanP2 = N3.frac (7767069352781284120156718423463918008797201) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G023082F04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G023082F04AtanP2_exact : (q11EdgeS003G023082F04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G023082F04AtanP2 := by
  have hBridge1 : q11EdgeS003G023082F04AtanP2 = N3.frac (7767069352781284120156718423463918008797201) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_39984c32c93bc773
  have hBridge2 : q11EdgeS003G023082F04AtanP1 = N3.frac (2786946241458791418601) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_2b0fc516b1f53f66
  have hBridge3 : q11EdgeS003G023082F04AtanDown = N3.frac (52791535699) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (52791535699 : Int) * (52791535699 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2786946241458791418601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G023082F04AtanDown * q11EdgeS003G023082F04AtanDown) = N3.frac (2786946241458791418601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G023082F04AtanDown ^ 2) = (q11EdgeS003G023082F04AtanDown * q11EdgeS003G023082F04AtanDown) := pow_two q11EdgeS003G023082F04AtanDown
  have hBridge10 : (q11EdgeS003G023082F04AtanDown ^ 2) = N3.frac (2786946241458791418601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2786946241458791418601 : Int) * (2786946241458791418601 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (7767069352781284120156718423463918008797201 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G023082F04AtanP1 * (q11EdgeS003G023082F04AtanDown ^ 2)) = N3.frac (7767069352781284120156718423463918008797201) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7767069352781284120156718423463918008797201 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (7767069352781284120156718423463918008797201 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G023082F04AtanP1 * (q11EdgeS003G023082F04AtanDown ^ 2)) = q11EdgeS003G023082F04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G023082F04AtanDown ^ 2) 1 q11EdgeS003G023082F04AtanP1 q11EdgeS003G023082F04AtanP2 q11EdgeS003G023082F04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_4ada6f5d80035918 : q11EdgeS003G023082F04AtanP3 = N3.frac (21646404739883567440558635007537347477691487445865060044508135801) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G023082F04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G023082F04AtanP3_exact : (q11EdgeS003G023082F04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G023082F04AtanP3 := by
  have hBridge1 : q11EdgeS003G023082F04AtanP3 = N3.frac (21646404739883567440558635007537347477691487445865060044508135801) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_4ada6f5d80035918
  have hBridge2 : q11EdgeS003G023082F04AtanP2 = N3.frac (7767069352781284120156718423463918008797201) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_39984c32c93bc773
  have hBridge3 : q11EdgeS003G023082F04AtanDown = N3.frac (52791535699) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (52791535699 : Int) * (52791535699 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2786946241458791418601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G023082F04AtanDown * q11EdgeS003G023082F04AtanDown) = N3.frac (2786946241458791418601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G023082F04AtanDown ^ 2) = (q11EdgeS003G023082F04AtanDown * q11EdgeS003G023082F04AtanDown) := pow_two q11EdgeS003G023082F04AtanDown
  have hBridge10 : (q11EdgeS003G023082F04AtanDown ^ 2) = N3.frac (2786946241458791418601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7767069352781284120156718423463918008797201 : Int) * (2786946241458791418601 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (21646404739883567440558635007537347477691487445865060044508135801 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G023082F04AtanP2 * (q11EdgeS003G023082F04AtanDown ^ 2)) = N3.frac (21646404739883567440558635007537347477691487445865060044508135801) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (21646404739883567440558635007537347477691487445865060044508135801 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (21646404739883567440558635007537347477691487445865060044508135801 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G023082F04AtanP2 * (q11EdgeS003G023082F04AtanDown ^ 2)) = q11EdgeS003G023082F04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G023082F04AtanDown ^ 2) 2 q11EdgeS003G023082F04AtanP2 q11EdgeS003G023082F04AtanP3 q11EdgeS003G023082F04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_8cae08edaea83ad1 : q11EdgeS003G023082F04AtanP4 = N3.frac (60327366330914275794357471083969768119091362271731066810191454853954405864426745434401) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G023082F04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G023082F04AtanP4_exact : (q11EdgeS003G023082F04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G023082F04AtanP4 := by
  have hBridge1 : q11EdgeS003G023082F04AtanP4 = N3.frac (60327366330914275794357471083969768119091362271731066810191454853954405864426745434401) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_8cae08edaea83ad1
  have hBridge2 : q11EdgeS003G023082F04AtanP3 = N3.frac (21646404739883567440558635007537347477691487445865060044508135801) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_4ada6f5d80035918
  have hBridge3 : q11EdgeS003G023082F04AtanDown = N3.frac (52791535699) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (52791535699 : Int) * (52791535699 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2786946241458791418601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G023082F04AtanDown * q11EdgeS003G023082F04AtanDown) = N3.frac (2786946241458791418601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G023082F04AtanDown ^ 2) = (q11EdgeS003G023082F04AtanDown * q11EdgeS003G023082F04AtanDown) := pow_two q11EdgeS003G023082F04AtanDown
  have hBridge10 : (q11EdgeS003G023082F04AtanDown ^ 2) = N3.frac (2786946241458791418601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (21646404739883567440558635007537347477691487445865060044508135801 : Int) * (2786946241458791418601 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (60327366330914275794357471083969768119091362271731066810191454853954405864426745434401 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G023082F04AtanP3 * (q11EdgeS003G023082F04AtanDown ^ 2)) = N3.frac (60327366330914275794357471083969768119091362271731066810191454853954405864426745434401) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (60327366330914275794357471083969768119091362271731066810191454853954405864426745434401 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (60327366330914275794357471083969768119091362271731066810191454853954405864426745434401 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G023082F04AtanP3 * (q11EdgeS003G023082F04AtanDown ^ 2)) = q11EdgeS003G023082F04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G023082F04AtanDown ^ 2) 3 q11EdgeS003G023082F04AtanP3 q11EdgeS003G023082F04AtanP4 q11EdgeS003G023082F04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_a426169c755298e8 : q11EdgeS003G023082F04AtanP5 = N3.frac (168129126853049180997744208040751560927060639524725066817356041777360280986106262949382239256135334776693001) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G023082F04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G023082F04AtanP5_exact : (q11EdgeS003G023082F04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G023082F04AtanP5 := by
  have hBridge1 : q11EdgeS003G023082F04AtanP5 = N3.frac (168129126853049180997744208040751560927060639524725066817356041777360280986106262949382239256135334776693001) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_a426169c755298e8
  have hBridge2 : q11EdgeS003G023082F04AtanP4 = N3.frac (60327366330914275794357471083969768119091362271731066810191454853954405864426745434401) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_8cae08edaea83ad1
  have hBridge3 : q11EdgeS003G023082F04AtanDown = N3.frac (52791535699) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (52791535699 : Int) * (52791535699 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2786946241458791418601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G023082F04AtanDown * q11EdgeS003G023082F04AtanDown) = N3.frac (2786946241458791418601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G023082F04AtanDown ^ 2) = (q11EdgeS003G023082F04AtanDown * q11EdgeS003G023082F04AtanDown) := pow_two q11EdgeS003G023082F04AtanDown
  have hBridge10 : (q11EdgeS003G023082F04AtanDown ^ 2) = N3.frac (2786946241458791418601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (60327366330914275794357471083969768119091362271731066810191454853954405864426745434401 : Int) * (2786946241458791418601 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (168129126853049180997744208040751560927060639524725066817356041777360280986106262949382239256135334776693001 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G023082F04AtanP4 * (q11EdgeS003G023082F04AtanDown ^ 2)) = N3.frac (168129126853049180997744208040751560927060639524725066817356041777360280986106262949382239256135334776693001) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (168129126853049180997744208040751560927060639524725066817356041777360280986106262949382239256135334776693001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (168129126853049180997744208040751560927060639524725066817356041777360280986106262949382239256135334776693001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G023082F04AtanP4 * (q11EdgeS003G023082F04AtanDown ^ 2)) = q11EdgeS003G023082F04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G023082F04AtanDown ^ 2) 4 q11EdgeS003G023082F04AtanP4 q11EdgeS003G023082F04AtanP5 q11EdgeS003G023082F04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_7caddb2a2725b00c : q11EdgeS003G023082F04AtanP6 = N3.frac (468566838162853774986849766691070815328501803958419785021803158009692484572065967472026064516926811248097454783000272480257911601) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS003G023082F04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G023082F04AtanP6_exact : (q11EdgeS003G023082F04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G023082F04AtanP6 := by
  have hBridge1 : q11EdgeS003G023082F04AtanP6 = N3.frac (468566838162853774986849766691070815328501803958419785021803158009692484572065967472026064516926811248097454783000272480257911601) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_7caddb2a2725b00c
  have hBridge2 : q11EdgeS003G023082F04AtanP5 = N3.frac (168129126853049180997744208040751560927060639524725066817356041777360280986106262949382239256135334776693001) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_a426169c755298e8
  have hBridge3 : q11EdgeS003G023082F04AtanDown = N3.frac (52791535699) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (52791535699 : Int) * (52791535699 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2786946241458791418601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G023082F04AtanDown * q11EdgeS003G023082F04AtanDown) = N3.frac (2786946241458791418601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G023082F04AtanDown ^ 2) = (q11EdgeS003G023082F04AtanDown * q11EdgeS003G023082F04AtanDown) := pow_two q11EdgeS003G023082F04AtanDown
  have hBridge10 : (q11EdgeS003G023082F04AtanDown ^ 2) = N3.frac (2786946241458791418601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (168129126853049180997744208040751560927060639524725066817356041777360280986106262949382239256135334776693001 : Int) * (2786946241458791418601 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (468566838162853774986849766691070815328501803958419785021803158009692484572065967472026064516926811248097454783000272480257911601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G023082F04AtanP5 * (q11EdgeS003G023082F04AtanDown ^ 2)) = N3.frac (468566838162853774986849766691070815328501803958419785021803158009692484572065967472026064516926811248097454783000272480257911601) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (468566838162853774986849766691070815328501803958419785021803158009692484572065967472026064516926811248097454783000272480257911601 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (468566838162853774986849766691070815328501803958419785021803158009692484572065967472026064516926811248097454783000272480257911601 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G023082F04AtanP5 * (q11EdgeS003G023082F04AtanDown ^ 2)) = q11EdgeS003G023082F04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G023082F04AtanDown ^ 2) 5 q11EdgeS003G023082F04AtanP5 q11EdgeS003G023082F04AtanP6 q11EdgeS003G023082F04AtanP5_exact hBridge19
def q11EdgeS003G023082F04AtanSeries : QI := ⟨((1059686425564640288117243272560143335473188789620109314004269250336274093923701441840757712016650438433901014631392437478214496936277407217102767387021327085843 : Rat) / (6435 * 2 ^ 520)), ((1059686425584728764527526017168516045202748601480872734484441341590302185639253349305485305207369595589726986581586680096410563262328826079179172384231271026413 : Rat) / (6435 * 2 ^ 520))⟩
def q11EdgeS003G023082F04AtanShifted : QI := ⟨((1059686425564640288117243272560143335473188789620109314004269250336274093923701441840757712016650438433901014631392437478214496936277407217102767387021327085843 : Rat) / (6435 * 2 ^ 520)), ((1059686425584728764527526017168516045202748601480872734484441341590302185639253349305485305207369595589726986581586680096410563262328826079179172384231271026413 : Rat) / (6435 * 2 ^ 520))⟩
def q11EdgeS003G023082F04AtanPositive : QI := ⟨((641541599119809937985939770832460316814185903311181011424054562755580757008113871317506023858484496050144869910387696681889482649292914892419374306196110696839189343944406151 : Rat) / (122737884521484375 * 2 ^ 520)), ((641541599120193095268210587196094882043970509118790289795159644917390363893817632196343132835871522815860424150983235637032330105949597234295377666546822241789765833967700857 : Rat) / (122737884521484375 * 2 ^ 520))⟩
def q11EdgeS003G023082F04AtanValue : QI := ⟨((837178900687 : Rat) / 549755813888), ((52323681293 : Rat) / 34359738368)⟩
private theorem root158SharedFracBridge_44b013a03f1c54be : q11EdgeS003G023082F04AtanSeries.lo = N3.frac (1059686425564640288117243272560143335473188789620109314004269250336274093923701441840757712016650438433901014631392437478214496936277407217102767387021327085843) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G023082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_04552764a6538563 : q11EdgeS003G023082F04AtanSeries.hi = N3.frac (1059686425584728764527526017168516045202748601480872734484441341590302185639253349305485305207369595589726986581586680096410563262328826079179172384231271026413) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G023082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G023082F04AtanSeries_exact : atser q11EdgeS003G023082F04AtanRatio = q11EdgeS003G023082F04AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G023082F04AtanRatio q11EdgeS003G023082F04AtanDown q11EdgeS003G023082F04AtanUp q11EdgeS003G023082F04AtanH0 q11EdgeS003G023082F04AtanP6 q11EdgeS003G023082F04AtanSeries
    q11EdgeS003G023082F04AtanDown_exact q11EdgeS003G023082F04AtanUp_exact q11EdgeS003G023082F04AtanH0_exact q11EdgeS003G023082F04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G023082F04AtanDown = N3.frac (52791535699) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G023082F04AtanUp = N3.frac (13197883925) (274877906944) := rfl
  have hBridge6 : q11EdgeS003G023082F04AtanH0 = N3.frac (1277232820647175125876666957190096658484865892241434301087068647573325577987402093090851779925152509247303241410836353315179) (((495 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_a0f51c6ec700041f
  have hBridge7 : q11EdgeS003G023082F04AtanP6 = N3.frac (468566838162853774986849766691070815328501803958419785021803158009692484572065967472026064516926811248097454783000272480257911601) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_7caddb2a2725b00c
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (52791535699 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 52791535699 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS003G023082F04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt14 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt15 : (52791535699 : Int) * (1277232820647175125876666957190096658484865892241434301087068647573325577987402093090851779925152509247303241410836353315179 : Int) * (((495 * 2 ^ 440 : Nat) : Int) : Int) = (67427082047129809941222882341634692475664409001491166032801099015630866970471746169673022990236380239948436688418582471485249177075121 : Int) * 1099511627776 * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G023082F04AtanDown * q11EdgeS003G023082F04AtanH0) = N3.frac (67427082047129809941222882341634692475664409001491166032801099015630866970471746169673022990236380239948436688418582471485249177075121) (((495 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (52791535699 : Int) * (468566838162853774986849766691070815328501803958419785021803158009692484572065967472026064516926811248097454783000272480257911601 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (24736362964241850637935192713821486051951639395856817592606426909419618587298227259982436768803818945774171530007797182968262813011377744099 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS003G023082F04AtanDown * q11EdgeS003G023082F04AtanP6) = N3.frac (24736362964241850637935192713821486051951639395856817592606426909419618587298227259982436768803818945774171530007797182968262813011377744099) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (24736362964241850637935192713821486051951639395856817592606426909419618587298227259982436768803818945774171530007797182968262813011377744099 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (24736362964241850637935192713821486051951639395856817592606426909419618587298227259982436768803818945774171530007797182968262813011377744099 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS003G023082F04AtanDown * q11EdgeS003G023082F04AtanP6) / (13 : Rat)) = N3.frac (24736362964241850637935192713821486051951639395856817592606426909419618587298227259982436768803818945774171530007797182968262813011377744099) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt32 : ((67427082047129809941222882341634692475664409001491166032801099015630866970471746169673022990236380239948436688418582471485249177075121 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (24736362964241850637935192713821486051951639395856817592606426909419618587298227259982436768803818945774171530007797182968262813011377744099 : Int) * ((495 * 2 ^ 440 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (1059686425564640288117243272560143335473188789620109314004269250336274093923701441840757712016650438433901014631392437478214496936277407217102767387021327085843 : Int) * ((495 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS003G023082F04AtanDown * q11EdgeS003G023082F04AtanH0) - ((q11EdgeS003G023082F04AtanDown * q11EdgeS003G023082F04AtanP6) / (13 : Rat))) = N3.frac (1059686425564640288117243272560143335473188789620109314004269250336274093923701441840757712016650438433901014631392437478214496936277407217102767387021327085843) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt37 : ((67427082047129809941222882341634692475664409001491166032801099015630866970471746169673022990236380239948436688418582471485249177075121 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (24736362964241850637935192713821486051951639395856817592606426909419618587298227259982436768803818945774171530007797182968262813011377744099 : Int) * ((495 * 2 ^ 440 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (1059686425564640312606242607159575467029029576303380505436392252234523510604064082166180113441895425816513415747173193794644311643996618355682952268285293743853 : Int) * ((495 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS003G023082F04AtanDown * q11EdgeS003G023082F04AtanH0) + ((q11EdgeS003G023082F04AtanDown * q11EdgeS003G023082F04AtanP6) / (13 : Rat))) = N3.frac (1059686425564640312606242607159575467029029576303380505436392252234523510604064082166180113441895425816513415747173193794644311643996618355682952268285293743853) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((13197883925 : Int) * 1099511627776 - (52791535699 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS003G023082F04AtanUp - q11EdgeS003G023082F04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt47 : ((1059686425564640312606242607159575467029029576303380505436392252234523510604064082166180113441895425816513415747173193794644311643996618355682952268285293743853 : Int) * 1099511627776 + (1 : Int) * ((6435 * 2 ^ 520 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (1059686425584728764527526017168516045202748601480872734484441341590302185639253349305485305207369595589726986581586680096410563262328826079179172384231271026413 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS003G023082F04AtanDown * q11EdgeS003G023082F04AtanH0) + ((q11EdgeS003G023082F04AtanDown * q11EdgeS003G023082F04AtanP6) / (13 : Rat))) + (q11EdgeS003G023082F04AtanUp - q11EdgeS003G023082F04AtanDown)) = N3.frac (1059686425584728764527526017168516045202748601480872734484441341590302185639253349305485305207369595589726986581586680096410563262328826079179172384231271026413) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS003G023082F04AtanSeries.lo = N3.frac (1059686425564640288117243272560143335473188789620109314004269250336274093923701441840757712016650438433901014631392437478214496936277407217102767387021327085843) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_44b013a03f1c54be
  have hBridge52 : q11EdgeS003G023082F04AtanSeries.hi = N3.frac (1059686425584728764527526017168516045202748601480872734484441341590302185639253349305485305207369595589726986581586680096410563262328826079179172384231271026413) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_04552764a6538563
  have hInt53 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt54 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt55 : (1059686425564640288117243272560143335473188789620109314004269250336274093923701441840757712016650438433901014631392437478214496936277407217102767387021327085843 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (1059686425564640288117243272560143335473188789620109314004269250336274093923701441840757712016650438433901014631392437478214496936277407217102767387021327085843 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS003G023082F04AtanDown * q11EdgeS003G023082F04AtanH0) - ((q11EdgeS003G023082F04AtanDown * q11EdgeS003G023082F04AtanP6) / (13 : Rat))) = q11EdgeS003G023082F04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt58 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt59 : (1059686425584728764527526017168516045202748601480872734484441341590302185639253349305485305207369595589726986581586680096410563262328826079179172384231271026413 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (1059686425584728764527526017168516045202748601480872734484441341590302185639253349305485305207369595589726986581586680096410563262328826079179172384231271026413 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS003G023082F04AtanDown * q11EdgeS003G023082F04AtanH0) + ((q11EdgeS003G023082F04AtanDown * q11EdgeS003G023082F04AtanP6) / (13 : Rat))) + (q11EdgeS003G023082F04AtanUp - q11EdgeS003G023082F04AtanDown)) = q11EdgeS003G023082F04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_aec4bc64752fa419 : q11EdgeS003G023082F04AtanShifted.lo = N3.frac (1059686425564640288117243272560143335473188789620109314004269250336274093923701441840757712016650438433901014631392437478214496936277407217102767387021327085843) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G023082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_57fd202e0dea367c : q11EdgeS003G023082F04AtanShifted.hi = N3.frac (1059686425584728764527526017168516045202748601480872734484441341590302185639253349305485305207369595589726986581586680096410563262328826079179172384231271026413) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G023082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G023082F04AtanShifted_exact : atanS q11EdgeS003G023082F04AtanReduced = q11EdgeS003G023082F04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G023082F04AtanReduced q11EdgeS003G023082F04AtanRatio q11EdgeS003G023082F04AtanIndex q11EdgeS003G023082F04AtanSeries q11EdgeS003G023082F04AtanShifted
    q11EdgeS003G023082F04AtanIndex_exact q11EdgeS003G023082F04AtanRatio_exact q11EdgeS003G023082F04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G023082F04AtanSeries.lo = N3.frac (1059686425564640288117243272560143335473188789620109314004269250336274093923701441840757712016650438433901014631392437478214496936277407217102767387021327085843) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_44b013a03f1c54be
  have hBridge5 : q11EdgeS003G023082F04AtanSeries.hi = N3.frac (1059686425584728764527526017168516045202748601480872734484441341590302185639253349305485305207369595589726986581586680096410563262328826079179172384231271026413) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_04552764a6538563
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt8 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt9 : ((0 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) + (1059686425564640288117243272560143335473188789620109314004269250336274093923701441840757712016650438433901014631392437478214496936277407217102767387021327085843 : Int) * 1) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (1059686425564640288117243272560143335473188789620109314004269250336274093923701441840757712016650438433901014631392437478214496936277407217102767387021327085843 : Int) * 1 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS003G023082F04AtanSeries.lo) = N3.frac (1059686425564640288117243272560143335473188789620109314004269250336274093923701441840757712016650438433901014631392437478214496936277407217102767387021327085843) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt13 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt14 : ((0 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) + (1059686425584728764527526017168516045202748601480872734484441341590302185639253349305485305207369595589726986581586680096410563262328826079179172384231271026413 : Int) * 1) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (1059686425584728764527526017168516045202748601480872734484441341590302185639253349305485305207369595589726986581586680096410563262328826079179172384231271026413 : Int) * 1 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS003G023082F04AtanSeries.hi) = N3.frac (1059686425584728764527526017168516045202748601480872734484441341590302185639253349305485305207369595589726986581586680096410563262328826079179172384231271026413) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS003G023082F04AtanShifted.lo = N3.frac (1059686425564640288117243272560143335473188789620109314004269250336274093923701441840757712016650438433901014631392437478214496936277407217102767387021327085843) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_aec4bc64752fa419
  have hBridge17 : q11EdgeS003G023082F04AtanShifted.hi = N3.frac (1059686425584728764527526017168516045202748601480872734484441341590302185639253349305485305207369595589726986581586680096410563262328826079179172384231271026413) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_57fd202e0dea367c
  have hInt18 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt19 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt20 : (1059686425564640288117243272560143335473188789620109314004269250336274093923701441840757712016650438433901014631392437478214496936277407217102767387021327085843 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (1059686425564640288117243272560143335473188789620109314004269250336274093923701441840757712016650438433901014631392437478214496936277407217102767387021327085843 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS003G023082F04AtanSeries.lo) = q11EdgeS003G023082F04AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt23 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt24 : (1059686425584728764527526017168516045202748601480872734484441341590302185639253349305485305207369595589726986581586680096410563262328826079179172384231271026413 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (1059686425584728764527526017168516045202748601480872734484441341590302185639253349305485305207369595589726986581586680096410563262328826079179172384231271026413 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS003G023082F04AtanSeries.hi) = q11EdgeS003G023082F04AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS003G023082F04AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_98ecf34224ec9ab7 : q11EdgeS003G023082F04AtanPositive.lo = N3.frac (641541599119809937985939770832460316814185903311181011424054562755580757008113871317506023858484496050144869910387696681889482649292914892419374306196110696839189343944406151) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G023082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7099c4bea24e5d64 : q11EdgeS003G023082F04AtanPositive.hi = N3.frac (641541599120193095268210587196094882043970509118790289795159644917390363893817632196343132835871522815860424150983235637032330105949597234295377666546822241789765833967700857) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G023082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G023082F04AtanPositive_exact : atanP q11EdgeS003G023082F04AtanMagnitude = q11EdgeS003G023082F04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G023082F04AtanMagnitude q11EdgeS003G023082F04AtanReduced q11EdgeS003G023082F04AtanShifted q11EdgeS003G023082F04AtanPositive
    q11EdgeS003G023082F04AtanReduced_exact q11EdgeS003G023082F04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G023082F04AtanMagnitude = N3.frac (35000495743759950866869) (1680500573050000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1680500573050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1680500573049999999999 rfl
  have hInt7 : (1 : Int) * 1680500573050000000000 < (35000495743759950866869 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33319995170709950866868 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G023082F04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G023082F04AtanShifted.lo = N3.frac (1059686425564640288117243272560143335473188789620109314004269250336274093923701441840757712016650438433901014631392437478214496936277407217102767387021327085843) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_aec4bc64752fa419
  have hBridge24 : q11EdgeS003G023082F04AtanShifted.hi = N3.frac (1059686425584728764527526017168516045202748601480872734484441341590302185639253349305485305207369595589726986581586680096410563262328826079179172384231271026413) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_57fd202e0dea367c
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt32 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt33 : ((157079632679489661923 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) - (1059686425584728764527526017168516045202748601480872734484441341590302185639253349305485305207369595589726986581586680096410563262328826079179172384231271026413 : Int) * 100000000000000000000) * (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) = (641541599119809937985939770832460316814185903311181011424054562755580757008113871317506023858484496050144869910387696681889482649292914892419374306196110696839189343944406151 : Int) * 100000000000000000000 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G023082F04AtanShifted.hi) = N3.frac (641541599119809937985939770832460316814185903311181011424054562755580757008113871317506023858484496050144869910387696681889482649292914892419374306196110696839189343944406151) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt42 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt43 : ((314159265358979323847 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) - (1059686425564640288117243272560143335473188789620109314004269250336274093923701441840757712016650438433901014631392437478214496936277407217102767387021327085843 : Int) * 200000000000000000000) * (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) = (641541599120193095268210587196094882043970509118790289795159644917390363893817632196343132835871522815860424150983235637032330105949597234295377666546822241789765833967700857 : Int) * 200000000000000000000 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G023082F04AtanShifted.lo) = N3.frac (641541599120193095268210587196094882043970509118790289795159644917390363893817632196343132835871522815860424150983235637032330105949597234295377666546822241789765833967700857) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G023082F04AtanPositive.lo = N3.frac (641541599119809937985939770832460316814185903311181011424054562755580757008113871317506023858484496050144869910387696681889482649292914892419374306196110696839189343944406151) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_98ecf34224ec9ab7
  have hBridge46 : q11EdgeS003G023082F04AtanPositive.hi = N3.frac (641541599120193095268210587196094882043970509118790289795159644917390363893817632196343132835871522815860424150983235637032330105949597234295377666546822241789765833967700857) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7099c4bea24e5d64
  have hInt47 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt48 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt49 : (641541599119809937985939770832460316814185903311181011424054562755580757008113871317506023858484496050144869910387696681889482649292914892419374306196110696839189343944406151 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) = (641541599119809937985939770832460316814185903311181011424054562755580757008113871317506023858484496050144869910387696681889482649292914892419374306196110696839189343944406151 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G023082F04AtanShifted.hi) = q11EdgeS003G023082F04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt52 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt53 : (641541599120193095268210587196094882043970509118790289795159644917390363893817632196343132835871522815860424150983235637032330105949597234295377666546822241789765833967700857 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) = (641541599120193095268210587196094882043970509118790289795159644917390363893817632196343132835871522815860424150983235637032330105949597234295377666546822241789765833967700857 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G023082F04AtanShifted.lo) = q11EdgeS003G023082F04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G023082F04AtanValue_exact : atanI q11EdgeS003G023082F04AtanArgument = q11EdgeS003G023082F04AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G023082F04AtanArgument q11EdgeS003G023082F04AtanMagnitude q11EdgeS003G023082F04AtanPositive q11EdgeS003G023082F04AtanValue
    q11EdgeS003G023082F04AtanMagnitude_exact q11EdgeS003G023082F04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G023082F04AtanArgument = N3.frac (35000495743759950866869) (1680500573050000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1680500573050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1680500573049999999999 rfl
  have hInt7 : (0 : Int) * 1680500573050000000000 ≤ (35000495743759950866869 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 35000495743759950866869 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G023082F04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G023082F04AtanPositive.lo = N3.frac (641541599119809937985939770832460316814185903311181011424054562755580757008113871317506023858484496050144869910387696681889482649292914892419374306196110696839189343944406151) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_98ecf34224ec9ab7
  have hBridge10 : q11EdgeS003G023082F04AtanPositive.hi = N3.frac (641541599120193095268210587196094882043970509118790289795159644917390363893817632196343132835871522815860424150983235637032330105949597234295377666546822241789765833967700857) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7099c4bea24e5d64
  have hInt11 : 0 < ((122737884521484375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt12 : (1674357801374 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) ≤ (641541599119809937985939770832460316814185903311181011424054562755580757008113871317506023858484496050144869910387696681889482649292914892419374306196110696839189343944406151 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 111039537817466239667902520589573636161153353331999320319595300994166535927459576143240980923098113363193243924432762252150284260611417970455751216385024868587535535676850176 rfl
  have hInt13 : (641541599119809937985939770832460316814185903311181011424054562755580757008113871317506023858484496050144869910387696681889482649292914892419374306196110696839189343944406151 : Int) * 1099511627776 < ((1674357801374 : Int)+1) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 310245833418767219002794993392138374729128477993743118086904298079805883669822039070235879959245751662125872322784218886735976656844032115507630284367666331412464464323149823 rfl
  have hBridge14 : (rdn q11EdgeS003G023082F04AtanPositive.lo) = N3.frac (1674357801374) 1099511627776 := root129_rdn_cert (1674357801374 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((122737884521484375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt16 : ((1674357801376 : Int)-1) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) < (641541599120193095268210587196094882043970509118790289795159644917390363893817632196343132835871522815860424150983235637032330105949597234295377666546822241789765833967700857 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 111040053705046386637422954026385034661852270820715573590597590614994223545435962610476694357543880817094703890346234785514431846996152176949118744076483683696921888300204031 rfl
  have hInt17 : (641541599120193095268210587196094882043970509118790289795159644917390363893817632196343132835871522815860424150983235637032330105949597234295377666546822241789765833967700857 : Int) * 1099511627776 ≤ (1674357801376 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 310245317531187072033274559955326976228429560505026864815902008458978196051845652603000166524799984208224412356870746353371829070459297909014262756676207516303078111699795968 rfl
  have hBridge18 : (rup q11EdgeS003G023082F04AtanPositive.hi) = N3.frac (1674357801376) 1099511627776 := root129_rup_cert (1674357801376 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G023082F04AtanValue.lo = N3.frac (837178900687) (549755813888) := rfl
  have hBridge20 : q11EdgeS003G023082F04AtanValue.hi = N3.frac (52323681293) (34359738368) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1674357801374 : Int) * 549755813888 = (837178900687 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G023082F04AtanPositive.lo) = q11EdgeS003G023082F04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1674357801376 : Int) * 34359738368 = (52323681293 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G023082F04AtanPositive.hi) = q11EdgeS003G023082F04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G023082F04 : EV := ⟨⟨((7525949053037 : Rat) / 1099511627776), ((7525949053419 : Rat) / 1099511627776)⟩, ⟨((1058699594989 : Rat) / 549755813888), ((4234798380067 : Rat) / 2199023255552)⟩, ⟨((837178900687 : Rat) / 549755813888), ((52323681293 : Rat) / 34359738368)⟩⟩
theorem q11EdgeS003G023082F04AtU_exact : edge q11EdgeS003G023082F04U q11EdgeS003G023082Y = q11EdgeS003G023082F04 := by
  refine q11Edge082_exact q11EdgeS003G023082F04U q11EdgeS003G023082Y q11EdgeS003G023082F04LogArgument q11EdgeS003G023082F04AtanArgument q11EdgeS003G023082F04LogValue q11EdgeS003G023082F04AtanValue q11EdgeS003G023082F04
    q11EdgeS003G023082F04LogArgument_exact q11EdgeS003G023082F04AtanArgument_exact q11EdgeS003G023082F04LogValue_exact q11EdgeS003G023082F04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G023082F04U = N3.frac (35000495743759950866869) (5107705122938974405000) := rfl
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
  have hInt18 : (0 : Int) * 5107705122938974405000 ≤ (35000495743759950866869 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 35000495743759950866869 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G023082F04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1021541024587794881 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1021541024587794880 rfl
  have hInt22 : (0 : Int) * 1021541024587794881 ≤ (336100114610000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 336100114610000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G023082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G023082F04LogValue.lo = N3.frac (1058699594989) (274877906944) := rfl
  have hBridge25 : q11EdgeS003G023082F04LogValue.hi = N3.frac (4234798380067) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1058699594989 : Int) * (549755813888 : Int) = (1058699594989 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G023082F04LogValue.lo) = N3.frac (1058699594989) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (4234798380067 : Int) * (2199023255552 : Int) = (4234798380067 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G023082F04LogValue.hi) = N3.frac (4234798380067) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G023082F04AtanValue.lo = N3.frac (837178900687) (549755813888) := rfl
  have hBridge37 : q11EdgeS003G023082F04AtanValue.hi = N3.frac (52323681293) (34359738368) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1058699594989 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (508943781101 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G023082F04LogValue.lo) - (1 : Rat)) = N3.frac (508943781101) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5107705122938974405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2807990586961222972576775536640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (35000495743759950866869 : Int) * (508943781101 : Int) * (2807990586961222972576775536640000 : Int) = (17813284644238646620678291529242769 : Int) * 5107705122938974405000 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS003G023082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G023082F04LogValue.lo) - (1 : Rat))) = N3.frac (17813284644238646620678291529242769) (2807990586961222972576775536640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1021541024587794881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4387485292126910894651211776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (336100114610000000 : Int) * (837178900687 : Int) * (4387485292126910894651211776 : Int) = (2198249409921675841695859375 : Int) * 1021541024587794881 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS003G023082Y * q11EdgeS003G023082F04AtanValue.lo) = N3.frac (2198249409921675841695859375) (4387485292126910894651211776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2807990586961222972576775536640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4387485292126910894651211776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (2807990586961222972576775536640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((17813284644238646620678291529242769 : Int) * 4387485292126910894651211776 + (2198249409921675841695859375 : Int) * 2807990586961222972576775536640000) * (2807990586961222972576775536640000 : Int) = (19220164266588519159363641529242769 : Int) * 2807990586961222972576775536640000 * 4387485292126910894651211776 := rfl
  have hBridge57 : ((q11EdgeS003G023082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G023082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS003G023082Y * q11EdgeS003G023082F04AtanValue.lo)) = N3.frac (19220164266588519159363641529242769) (2807990586961222972576775536640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((4234798380067 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (2035775124515 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G023082F04LogValue.hi) - (1 : Rat)) = N3.frac (2035775124515) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5107705122938974405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2246392469568978378061420429312000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (35000495743759950866869 : Int) * (2035775124515 : Int) * (2246392469568978378061420429312000 : Int) = (14250627716167928302054104132638707 : Int) * 5107705122938974405000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS003G023082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G023082F04LogValue.hi) - (1 : Rat))) = N3.frac (14250627716167928302054104132638707) (2246392469568978378061420429312000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1021541024587794881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (274217830757931930915700736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (336100114610000000 : Int) * (52323681293 : Int) * (274217830757931930915700736 : Int) = (137390588120268851490078125 : Int) * 1021541024587794881 * 34359738368 := rfl
  have hBridge72 : (q11EdgeS003G023082Y * q11EdgeS003G023082F04AtanValue.hi) = N3.frac (137390588120268851490078125) (274217830757931930915700736) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2246392469568978378061420429312000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (274217830757931930915700736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2246392469568978378061420429312000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((14250627716167928302054104132638707 : Int) * 274217830757931930915700736 + (137390588120268851490078125 : Int) * 2246392469568978378061420429312000) * (2246392469568978378061420429312000 : Int) = (15376131414049170733460824132638707 : Int) * 2246392469568978378061420429312000 * 274217830757931930915700736 := rfl
  have hBridge77 : ((q11EdgeS003G023082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G023082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS003G023082Y * q11EdgeS003G023082F04AtanValue.hi)) = N3.frac (15376131414049170733460824132638707) (2246392469568978378061420429312000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2807990586961222972576775536640000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (7525949053037 : Int) * 2807990586961222972576775536640000 ≤ (19220164266588519159363641529242769 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1226081401686580373955351091871744 rfl
  have hInt80 : (19220164266588519159363641529242769 : Int) * 1099511627776 < ((7525949053037 : Int)+1) * 2807990586961222972576775536640000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1581909185274642598621424444768255 rfl
  have hBridge81 : (rdn ((q11EdgeS003G023082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G023082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS003G023082Y * q11EdgeS003G023082F04AtanValue.lo))) = N3.frac (7525949053037) 1099511627776 := root129_rdn_cert (7525949053037 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2246392469568978378061420429312000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((7525949053419 : Int)-1) * 2246392469568978378061420429312000 < (15376131414049170733460824132638707 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 916153621794554158874482685509631 rfl
  have hInt84 : (15376131414049170733460824132638707 : Int) * 1099511627776 ≤ (7525949053419 : Int) * 2246392469568978378061420429312000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1330238847774424219186937743802368 rfl
  have hBridge85 : (rup ((q11EdgeS003G023082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G023082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS003G023082Y * q11EdgeS003G023082F04AtanValue.hi))) = N3.frac (7525949053419) 1099511627776 := root129_rup_cert (7525949053419 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G023082F04.g.lo = N3.frac (7525949053037) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (7525949053037 : Int) * 1099511627776 = (7525949053037 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G023082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G023082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS003G023082Y * q11EdgeS003G023082F04AtanValue.lo))) = q11EdgeS003G023082F04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G023082F04.g.hi = N3.frac (7525949053419) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (7525949053419 : Int) * 1099511627776 = (7525949053419 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G023082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G023082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS003G023082Y * q11EdgeS003G023082F04AtanValue.hi))) = q11EdgeS003G023082F04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G023082F04.l.lo = N3.frac (1058699594989) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1058699594989 : Int) * 549755813888 = (1058699594989 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G023082F04LogValue.lo) = q11EdgeS003G023082F04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G023082F04.l.hi = N3.frac (4234798380067) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (4234798380067 : Int) * 2199023255552 = (4234798380067 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G023082F04LogValue.hi) = q11EdgeS003G023082F04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G023082F04.a.lo = N3.frac (837178900687) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (837178900687 : Int) * 549755813888 = (837178900687 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS003G023082F04AtanValue.lo = q11EdgeS003G023082F04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G023082F04.a.hi = N3.frac (52323681293) (34359738368) := rfl
  have hInt112 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (52323681293 : Int) * 34359738368 = (52323681293 : Int) * 34359738368 := rfl
  have hBridge115 : q11EdgeS003G023082F04AtanValue.hi = q11EdgeS003G023082F04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G023082F04_exact : edge (q11EdgeS003G023082X + frequencyEdge 4) q11EdgeS003G023082Y = q11EdgeS003G023082F04 := by
  rw [q11EdgeS003G023082F04U_exact]
  exact q11EdgeS003G023082F04AtU_exact

end Li2Lean.P0.Q11Data
end
