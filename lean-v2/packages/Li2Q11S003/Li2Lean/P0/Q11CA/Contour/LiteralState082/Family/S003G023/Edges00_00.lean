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
def q11EdgeS003G023082P00U : Rat := ((10738896409799822443119 : Rat) / 5107705122938974405000)
def q11EdgeS003G023082P00LogArgument : Rat := ((118147978276432894392438687659858845990448161 : Rat) / 26088651622897043640572477753245104025000000)
def q11EdgeS003G023082P00AtanArgument : Rat := ((10738896409799822443119 : Rat) / 1680500573050000000000)
theorem q11EdgeS003G023082P00U_exact : q11EdgeS003G023082X - pinnedEdge 0 = q11EdgeS003G023082P00U := by
  have hBridge1 : q11EdgeS003G023082X = N3.frac (12015822690534566044369) (5107705122938974405000) := rfl
  have hBridge2 : pinnedEdge 0 = N3.frac (8) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5107705122938974405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5107705122938974405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12015822690534566044369 : Int) * 32 - (8 : Int) * 5107705122938974405000) * (5107705122938974405000 : Int) = (10738896409799822443119 : Int) * 5107705122938974405000 * 32 := rfl
  have hBridge7 : (q11EdgeS003G023082X - pinnedEdge 0) = N3.frac (10738896409799822443119) (5107705122938974405000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G023082P00U = N3.frac (10738896409799822443119) (5107705122938974405000) := rfl
  have hInt9 : (5107705122938974405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5107705122938974405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (10738896409799822443119 : Int) * 5107705122938974405000 = (10738896409799822443119 : Int) * 5107705122938974405000 := rfl
  have hBridge12 : (q11EdgeS003G023082X - pinnedEdge 0) = q11EdgeS003G023082P00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G023082P00LogArgument_exact : q11EdgeS003G023082P00U ^ 2 + q11EdgeS003G023082Y ^ 2 = q11EdgeS003G023082P00LogArgument := by
  have hBridge1 : q11EdgeS003G023082P00U = N3.frac (10738896409799822443119) (5107705122938974405000) := rfl
  have hInt2 : (5107705122938974405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5107705122938974405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (26088651622897043640572477753245104025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (10738896409799822443119 : Int) * (10738896409799822443119 : Int) * (26088651622897043640572477753245104025000000 : Int) = (115323896100411516006136187659858845990448161 : Int) * 5107705122938974405000 * 5107705122938974405000 := rfl
  have hBridge6 : (q11EdgeS003G023082P00U * q11EdgeS003G023082P00U) = N3.frac (115323896100411516006136187659858845990448161) (26088651622897043640572477753245104025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G023082P00U ^ 2) = (q11EdgeS003G023082P00U * q11EdgeS003G023082P00U) := pow_two q11EdgeS003G023082P00U
  have hBridge8 : (q11EdgeS003G023082P00U ^ 2) = N3.frac (115323896100411516006136187659858845990448161) (26088651622897043640572477753245104025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((115323896100411516006136187659858845990448161 : Int) * 1043546064915881745622899110129804161 + (112963287040855135452100000000000000 : Int) * 26088651622897043640572477753245104025000000) * (26088651622897043640572477753245104025000000 : Int) = (118147978276432894392438687659858845990448161 : Int) * 26088651622897043640572477753245104025000000 * 1043546064915881745622899110129804161 := rfl
  have hBridge21 : ((q11EdgeS003G023082P00U ^ 2) + (q11EdgeS003G023082Y ^ 2)) = N3.frac (118147978276432894392438687659858845990448161) (26088651622897043640572477753245104025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G023082P00LogArgument = N3.frac (118147978276432894392438687659858845990448161) (26088651622897043640572477753245104025000000) := rfl
  have hInt23 : (26088651622897043640572477753245104025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (26088651622897043640572477753245104025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (118147978276432894392438687659858845990448161 : Int) * 26088651622897043640572477753245104025000000 = (118147978276432894392438687659858845990448161 : Int) * 26088651622897043640572477753245104025000000 := rfl
  have hBridge26 : ((q11EdgeS003G023082P00U ^ 2) + (q11EdgeS003G023082Y ^ 2)) = q11EdgeS003G023082P00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G023082P00AtanArgument_exact : q11EdgeS003G023082P00U / q11EdgeS003G023082Y = q11EdgeS003G023082P00AtanArgument := by
  have hBridge1 : q11EdgeS003G023082P00U = N3.frac (10738896409799822443119) (5107705122938974405000) := rfl
  have hBridge2 : q11EdgeS003G023082Y = N3.frac (336100114610000000) (1021541024587794881) := rfl
  have hInt3 : (5107705122938974405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1021541024587794881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1680500573050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (336100114610000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (10738896409799822443119 : Int) * 1021541024587794881 * (1680500573050000000000 : Int) = (10738896409799822443119 : Int) * 5107705122938974405000 * (336100114610000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G023082P00U / q11EdgeS003G023082Y) = N3.frac (10738896409799822443119) (1680500573050000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G023082P00AtanArgument = N3.frac (10738896409799822443119) (1680500573050000000000) := rfl
  have hInt10 : (1680500573050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1680500573050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (10738896409799822443119 : Int) * 1680500573050000000000 = (10738896409799822443119 : Int) * 1680500573050000000000 := rfl
  have hBridge13 : (q11EdgeS003G023082P00U / q11EdgeS003G023082Y) = q11EdgeS003G023082P00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G023082P00LogK : Int := 2
def q11EdgeS003G023082P00LogDown : Rat := ((622421377841 : Rat) / 549755813888)
def q11EdgeS003G023082P00LogUp : Rat := ((1244842755683 : Rat) / 1099511627776)
def q11EdgeS003G023082P00LogY : Rat := ((72665563953 : Rat) / 1172177191729)
theorem q11EdgeS003G023082P00LogK_exact : logRed q11EdgeS003G023082P00LogArgument = q11EdgeS003G023082P00LogK := by
  have hBridge1 : q11EdgeS003G023082P00LogArgument = N3.frac (118147978276432894392438687659858845990448161) (26088651622897043640572477753245104025000000) := rfl
  have hInt2 : (26088651622897043640572477753245104025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-5129597879575005936755334148788723262798559 : Int) * 118147978276432894392438687659858845990448161 + (23230469232490151843592039543178533398270859 : Int) * 26088651622897043640572477753245104025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G023082P00LogArgument.num = (118147978276432894392438687659858845990448161 : Int) ∧ q11EdgeS003G023082P00LogArgument.den = (26088651622897043640572477753245104025000000 : Nat) := N3.canonical hInt2 (-5129597879575005936755334148788723262798559) (23230469232490151843592039543178533398270859) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 146 ≤ 118147978276432894392438687659858845990448161 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (118147978276432894392438687659858845990448161 : Nat) < 2 ^ (146 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 118147978276432894392438687659858845990448161 = 146 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 26088651622897043640572477753245104025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (26088651622897043640572477753245104025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 26088651622897043640572477753245104025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (26088651622897043640572477753245104025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (104354606491588174562289911012980416100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (118147978276432894392438687659858845990448161 : Int) * 1 * (104354606491588174562289911012980416100000000 : Int) = (118147978276432894392438687659858845990448161 : Int) * 26088651622897043640572477753245104025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS003G023082P00LogArgument / pow2z (2 : Int)) = N3.frac (118147978276432894392438687659858845990448161) (104354606491588174562289911012980416100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (104354606491588174562289911012980416100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 104354606491588174562289911012980416099999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (118147978276432894392438687659858845990448161 : Int) * 3 ≤ (4 : Int) * 104354606491588174562289911012980416100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 62974491137054015071843581072345126428655517 rfl
  have hBridge42 : (q11EdgeS003G023082P00LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (104354606491588174562289911012980416100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 104354606491588174562289911012980416099999999 rfl
  have hInt45 : (2 : Int) * 104354606491588174562289911012980416100000000 ≤ (118147978276432894392438687659858845990448161 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 145734721846122334052736240953615705771344483 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G023082P00LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (146 : Int) - 144 = 2 := rfl
  have he : (Nat.log2 q11EdgeS003G023082P00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G023082P00LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 118147978276432894392438687659858845990448161 : Int) - (Nat.log2 26088651622897043640572477753245104025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G023082P00LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS003G023082P00LogDown_exact : rdn (q11EdgeS003G023082P00LogArgument / pow2z q11EdgeS003G023082P00LogK) = q11EdgeS003G023082P00LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G023082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G023082P00LogK]
  have hBridge8 : pow2z q11EdgeS003G023082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G023082P00LogArgument = N3.frac (118147978276432894392438687659858845990448161) (26088651622897043640572477753245104025000000) := rfl
  have hInt10 : (26088651622897043640572477753245104025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (104354606491588174562289911012980416100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (118147978276432894392438687659858845990448161 : Int) * 1 * (104354606491588174562289911012980416100000000 : Int) = (118147978276432894392438687659858845990448161 : Int) * 26088651622897043640572477753245104025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G023082P00LogArgument / pow2z q11EdgeS003G023082P00LogK) = N3.frac (118147978276432894392438687659858845990448161) (104354606491588174562289911012980416100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (104354606491588174562289911012980416100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1244842755682 : Int) * 104354606491588174562289911012980416100000000 ≤ (118147978276432894392438687659858845990448161 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 64869437456337029583542719527549168655719936 rfl
  have hInt18 : (118147978276432894392438687659858845990448161 : Int) * 1099511627776 < ((1244842755682 : Int)+1) * 104354606491588174562289911012980416100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 39485169035251144978747191485431247444280063 rfl
  have hBridge19 : (rdn (q11EdgeS003G023082P00LogArgument / pow2z q11EdgeS003G023082P00LogK)) = N3.frac (1244842755682) 1099511627776 := root129_rdn_cert (1244842755682 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G023082P00LogDown = N3.frac (622421377841) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1244842755682 : Int) * 549755813888 = (622421377841 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G023082P00LogArgument / pow2z q11EdgeS003G023082P00LogK)) = q11EdgeS003G023082P00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G023082P00LogUp_exact : rup (q11EdgeS003G023082P00LogArgument / pow2z q11EdgeS003G023082P00LogK) = q11EdgeS003G023082P00LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G023082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G023082P00LogK]
  have hBridge8 : pow2z q11EdgeS003G023082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G023082P00LogArgument = N3.frac (118147978276432894392438687659858845990448161) (26088651622897043640572477753245104025000000) := rfl
  have hInt10 : (26088651622897043640572477753245104025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (104354606491588174562289911012980416100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (118147978276432894392438687659858845990448161 : Int) * 1 * (104354606491588174562289911012980416100000000 : Int) = (118147978276432894392438687659858845990448161 : Int) * 26088651622897043640572477753245104025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G023082P00LogArgument / pow2z q11EdgeS003G023082P00LogK) = N3.frac (118147978276432894392438687659858845990448161) (104354606491588174562289911012980416100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (104354606491588174562289911012980416100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1244842755683 : Int)-1) * 104354606491588174562289911012980416100000000 < (118147978276432894392438687659858845990448161 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 64869437456337029583542719527549168655719935 rfl
  have hInt18 : (118147978276432894392438687659858845990448161 : Int) * 1099511627776 ≤ (1244842755683 : Int) * 104354606491588174562289911012980416100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 39485169035251144978747191485431247444280064 rfl
  have hBridge19 : (rup (q11EdgeS003G023082P00LogArgument / pow2z q11EdgeS003G023082P00LogK)) = N3.frac (1244842755683) 1099511627776 := root129_rup_cert (1244842755683 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G023082P00LogUp = N3.frac (1244842755683) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1244842755683 : Int) * 1099511627776 = (1244842755683 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G023082P00LogArgument / pow2z q11EdgeS003G023082P00LogK)) = q11EdgeS003G023082P00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G023082P00LogY_exact : logCoordinate q11EdgeS003G023082P00LogDown = q11EdgeS003G023082P00LogY := by
  have hBridge1 : q11EdgeS003G023082P00LogDown = N3.frac (622421377841) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((622421377841 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (72665563953 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS003G023082P00LogDown - (1 : Rat)) = N3.frac (72665563953) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((622421377841 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1172177191729 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS003G023082P00LogDown + (1 : Rat)) = N3.frac (1172177191729) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1172177191729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1172177191729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (72665563953 : Int) * 549755813888 * (1172177191729 : Int) = (72665563953 : Int) * 549755813888 * (1172177191729 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G023082P00LogDown - (1 : Rat)) / (q11EdgeS003G023082P00LogDown + (1 : Rat))) = N3.frac (72665563953) (1172177191729) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G023082P00LogDown = ((q11EdgeS003G023082P00LogDown - (1 : Rat)) / (q11EdgeS003G023082P00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G023082P00LogDown = N3.frac (72665563953) (1172177191729) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G023082P00LogY = N3.frac (72665563953) (1172177191729) := rfl
  have hInt23 : (1172177191729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1172177191729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (72665563953 : Int) * 1172177191729 = (72665563953 : Int) * 1172177191729 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G023082P00LogDown = q11EdgeS003G023082P00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G023082P00LogH0 : Rat := ((1887776849860552790784186937817415563787139536795320488515541442971398886366999103964067095139604964226376460308868547242892 : Rat) / 1885356122384483971197351270852757453160604432359782779231031433232162467330652381868334706362097412829480130529734505932385)
def q11EdgeS003G023082P00LogH1 : Rat := ((1375339314004409797504804956517026116059972281706111270902639746249866655491368679886650526953255969 : Rat) / 4116499974853252150611709810621626686477648648583408999958627459999585789820218580662761830963741955)
def q11EdgeS003G023082P00LogH2 : Rat := ((200283141908723330543059913278652878263698718870702868605694885048746192992 : Rat) / 998666148932182446606164644427919987002862885039374373385653999445834951585)
def q11EdgeS003G023082P00LogH3 : Rat := ((20828883562361311448565011021766621637442818858615 : Rat) / 145366318442684747337769324834311635356115827201037)
def q11EdgeS003G023082P00LogH4 : Rat := ((15161515614568000882979732 : Rat) / 136025937512158797774934659)
def q11EdgeS003G023082P00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G023082P00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G023082P00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G023082P00LogP1 : Rat := ((5280284184607532986209 : Rat) / 1373999368809684826009441)
def q11EdgeS003G023082P00LogP2 : Rat := ((27881401070216439493044441966244024984191681 : Rat) / 1887874265489412303087913309536514744884621132481)
def q11EdgeS003G023082P00LogP3 : Rat := ((147221721115763409763794946898637038921030415282922879975985527329 : Rat) / 2593938049174499861314713362150441524682760740362011359443257141417753121)
def q11EdgeS003G023082P00LogP4 : Rat := ((777372525638266417525965969644527459192982870289076535957076208641879442161952949605761 : Rat) / 3564069242297188009187627541663746048898397098340613852778032432900074276900622147759966953215361)
def q11EdgeS003G023082P00LogP5 : Rat := ((4104747852676152121538546929197692964265864867268546613184563578337356011363291876110267218061367669599950049 : Rat) / 4897028889310347977135977326890279099118453071064370855145536190213409006053642550307362873667785487868779559817492223201)
def q11EdgeS003G023082P00LogP6 : Rat := ((21674235168287617841909358187182210091899284728813315972480936480684517085188626972401829482200859557551335531055469937666205874241 : Rat) / 6728514602955210060649366508820347663047605392184437195496284339466255159536289019325406103604166896493287469561207961537240867291091792105240641)
theorem q11EdgeS003G023082P00LogH6_exact : hsum (q11EdgeS003G023082P00LogY ^ 2) 6 0 = q11EdgeS003G023082P00LogH6 := by
  have hBridge1 : q11EdgeS003G023082P00LogY = N3.frac (72665563953) (1172177191729) := rfl
  have hInt2 : (1172177191729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1172177191729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1373999368809684826009441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (72665563953 : Int) * (72665563953 : Int) * (1373999368809684826009441 : Int) = (5280284184607532986209 : Int) * 1172177191729 * 1172177191729 := rfl
  have hBridge6 : (q11EdgeS003G023082P00LogY * q11EdgeS003G023082P00LogY) = N3.frac (5280284184607532986209) (1373999368809684826009441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G023082P00LogY ^ 2) = (q11EdgeS003G023082P00LogY * q11EdgeS003G023082P00LogY) := pow_two q11EdgeS003G023082P00LogY
  have hBridge8 : (q11EdgeS003G023082P00LogY ^ 2) = N3.frac (5280284184607532986209) (1373999368809684826009441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G023082P00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G023082P00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G023082P00LogH5_exact : hsum (q11EdgeS003G023082P00LogY ^ 2) 5 1 = q11EdgeS003G023082P00LogH5 := by
  have hBridge1 : q11EdgeS003G023082P00LogY = N3.frac (72665563953) (1172177191729) := rfl
  have hInt2 : (1172177191729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1172177191729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1373999368809684826009441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (72665563953 : Int) * (72665563953 : Int) * (1373999368809684826009441 : Int) = (5280284184607532986209 : Int) * 1172177191729 * 1172177191729 := rfl
  have hBridge6 : (q11EdgeS003G023082P00LogY * q11EdgeS003G023082P00LogY) = N3.frac (5280284184607532986209) (1373999368809684826009441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G023082P00LogY ^ 2) = (q11EdgeS003G023082P00LogY * q11EdgeS003G023082P00LogY) := pow_two q11EdgeS003G023082P00LogY
  have hBridge8 : (q11EdgeS003G023082P00LogY ^ 2) = N3.frac (5280284184607532986209) (1373999368809684826009441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G023082P00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G023082P00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1373999368809684826009441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (5280284184607532986209 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1373999368809684826009441 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G023082P00LogY ^ 2) * q11EdgeS003G023082P00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G023082P00LogY ^ 2) * q11EdgeS003G023082P00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G023082P00LogY ^ 2) * q11EdgeS003G023082P00LogH6)) = q11EdgeS003G023082P00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G023082P00LogY ^ 2) 5 0 q11EdgeS003G023082P00LogH6 q11EdgeS003G023082P00LogH5 q11EdgeS003G023082P00LogH6_exact hBridge32
theorem q11EdgeS003G023082P00LogH4_exact : hsum (q11EdgeS003G023082P00LogY ^ 2) 4 2 = q11EdgeS003G023082P00LogH4 := by
  have hBridge1 : q11EdgeS003G023082P00LogY = N3.frac (72665563953) (1172177191729) := rfl
  have hInt2 : (1172177191729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1172177191729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1373999368809684826009441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (72665563953 : Int) * (72665563953 : Int) * (1373999368809684826009441 : Int) = (5280284184607532986209 : Int) * 1172177191729 * 1172177191729 := rfl
  have hBridge6 : (q11EdgeS003G023082P00LogY * q11EdgeS003G023082P00LogY) = N3.frac (5280284184607532986209) (1373999368809684826009441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G023082P00LogY ^ 2) = (q11EdgeS003G023082P00LogY * q11EdgeS003G023082P00LogY) := pow_two q11EdgeS003G023082P00LogY
  have hBridge8 : (q11EdgeS003G023082P00LogY ^ 2) = N3.frac (5280284184607532986209) (1373999368809684826009441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G023082P00LogH4 = N3.frac (15161515614568000882979732) (136025937512158797774934659) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G023082P00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1373999368809684826009441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (15113993056906533086103851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (5280284184607532986209 : Int) * (1 : Int) * (15113993056906533086103851 : Int) = (5280284184607532986209 : Int) * 1373999368809684826009441 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G023082P00LogY ^ 2) * q11EdgeS003G023082P00LogH5) = N3.frac (5280284184607532986209) (15113993056906533086103851) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (15113993056906533086103851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (136025937512158797774934659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 15113993056906533086103851 + (5280284184607532986209 : Int) * 9) * (136025937512158797774934659 : Int) = (15161515614568000882979732 : Int) * 9 * 15113993056906533086103851 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G023082P00LogY ^ 2) * q11EdgeS003G023082P00LogH5)) = N3.frac (15161515614568000882979732) (136025937512158797774934659) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (136025937512158797774934659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (136025937512158797774934659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (15161515614568000882979732 : Int) * 136025937512158797774934659 = (15161515614568000882979732 : Int) * 136025937512158797774934659 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G023082P00LogY ^ 2) * q11EdgeS003G023082P00LogH5)) = q11EdgeS003G023082P00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G023082P00LogY ^ 2) 4 1 q11EdgeS003G023082P00LogH5 q11EdgeS003G023082P00LogH4 q11EdgeS003G023082P00LogH5_exact hBridge32
theorem q11EdgeS003G023082P00LogH3_exact : hsum (q11EdgeS003G023082P00LogY ^ 2) 3 3 = q11EdgeS003G023082P00LogH3 := by
  have hBridge1 : q11EdgeS003G023082P00LogY = N3.frac (72665563953) (1172177191729) := rfl
  have hInt2 : (1172177191729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1172177191729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1373999368809684826009441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (72665563953 : Int) * (72665563953 : Int) * (1373999368809684826009441 : Int) = (5280284184607532986209 : Int) * 1172177191729 * 1172177191729 := rfl
  have hBridge6 : (q11EdgeS003G023082P00LogY * q11EdgeS003G023082P00LogY) = N3.frac (5280284184607532986209) (1373999368809684826009441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G023082P00LogY ^ 2) = (q11EdgeS003G023082P00LogY * q11EdgeS003G023082P00LogY) := pow_two q11EdgeS003G023082P00LogY
  have hBridge8 : (q11EdgeS003G023082P00LogY ^ 2) = N3.frac (5280284184607532986209) (1373999368809684826009441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G023082P00LogH3 = N3.frac (20828883562361311448565011021766621637442818858615) (145366318442684747337769324834311635356115827201037) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G023082P00LogH4 = N3.frac (15161515614568000882979732) (136025937512158797774934659) := rfl
  have hInt19 : (1373999368809684826009441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (136025937512158797774934659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (20766616920383535333967046404901662193730832457291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (5280284184607532986209 : Int) * (15161515614568000882979732 : Int) * (20766616920383535333967046404901662193730832457291 : Int) = (8895234568253730656852088123565634815998057332 : Int) * 1373999368809684826009441 * 136025937512158797774934659 := rfl
  have hBridge23 : ((q11EdgeS003G023082P00LogY ^ 2) * q11EdgeS003G023082P00LogH4) = N3.frac (8895234568253730656852088123565634815998057332) (20766616920383535333967046404901662193730832457291) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (20766616920383535333967046404901662193730832457291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (145366318442684747337769324834311635356115827201037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 20766616920383535333967046404901662193730832457291 + (8895234568253730656852088123565634815998057332 : Int) * 7) * (145366318442684747337769324834311635356115827201037 : Int) = (20828883562361311448565011021766621637442818858615 : Int) * 7 * 20766616920383535333967046404901662193730832457291 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G023082P00LogY ^ 2) * q11EdgeS003G023082P00LogH4)) = N3.frac (20828883562361311448565011021766621637442818858615) (145366318442684747337769324834311635356115827201037) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (145366318442684747337769324834311635356115827201037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (145366318442684747337769324834311635356115827201037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (20828883562361311448565011021766621637442818858615 : Int) * 145366318442684747337769324834311635356115827201037 = (20828883562361311448565011021766621637442818858615 : Int) * 145366318442684747337769324834311635356115827201037 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G023082P00LogY ^ 2) * q11EdgeS003G023082P00LogH4)) = q11EdgeS003G023082P00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G023082P00LogY ^ 2) 3 2 q11EdgeS003G023082P00LogH4 q11EdgeS003G023082P00LogH3 q11EdgeS003G023082P00LogH4_exact hBridge32
theorem q11EdgeS003G023082P00LogH2_exact : hsum (q11EdgeS003G023082P00LogY ^ 2) 2 4 = q11EdgeS003G023082P00LogH2 := by
  have hBridge1 : q11EdgeS003G023082P00LogY = N3.frac (72665563953) (1172177191729) := rfl
  have hInt2 : (1172177191729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1172177191729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1373999368809684826009441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (72665563953 : Int) * (72665563953 : Int) * (1373999368809684826009441 : Int) = (5280284184607532986209 : Int) * 1172177191729 * 1172177191729 := rfl
  have hBridge6 : (q11EdgeS003G023082P00LogY * q11EdgeS003G023082P00LogY) = N3.frac (5280284184607532986209) (1373999368809684826009441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G023082P00LogY ^ 2) = (q11EdgeS003G023082P00LogY * q11EdgeS003G023082P00LogY) := pow_two q11EdgeS003G023082P00LogY
  have hBridge8 : (q11EdgeS003G023082P00LogY ^ 2) = N3.frac (5280284184607532986209) (1373999368809684826009441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G023082P00LogH2 = N3.frac (200283141908723330543059913278652878263698718870702868605694885048746192992) (998666148932182446606164644427919987002862885039374373385653999445834951585) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G023082P00LogH3 = N3.frac (20828883562361311448565011021766621637442818858615) (145366318442684747337769324834311635356115827201037) := rfl
  have hInt19 : (1373999368809684826009441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (145366318442684747337769324834311635356115827201037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (199733229786436489321232928885583997400572577007874874677130799889166990317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (5280284184607532986209 : Int) * (20828883562361311448565011021766621637442818858615 : Int) * (199733229786436489321232928885583997400572577007874874677130799889166990317 : Int) = (109982424457368244365396878613776172625228372565598785712817031915840535 : Int) * 1373999368809684826009441 * 145366318442684747337769324834311635356115827201037 := rfl
  have hBridge23 : ((q11EdgeS003G023082P00LogY ^ 2) * q11EdgeS003G023082P00LogH3) = N3.frac (109982424457368244365396878613776172625228372565598785712817031915840535) (199733229786436489321232928885583997400572577007874874677130799889166990317) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (199733229786436489321232928885583997400572577007874874677130799889166990317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (998666148932182446606164644427919987002862885039374373385653999445834951585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 199733229786436489321232928885583997400572577007874874677130799889166990317 + (109982424457368244365396878613776172625228372565598785712817031915840535 : Int) * 5) * (998666148932182446606164644427919987002862885039374373385653999445834951585 : Int) = (200283141908723330543059913278652878263698718870702868605694885048746192992 : Int) * 5 * 199733229786436489321232928885583997400572577007874874677130799889166990317 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G023082P00LogY ^ 2) * q11EdgeS003G023082P00LogH3)) = N3.frac (200283141908723330543059913278652878263698718870702868605694885048746192992) (998666148932182446606164644427919987002862885039374373385653999445834951585) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (998666148932182446606164644427919987002862885039374373385653999445834951585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (998666148932182446606164644427919987002862885039374373385653999445834951585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (200283141908723330543059913278652878263698718870702868605694885048746192992 : Int) * 998666148932182446606164644427919987002862885039374373385653999445834951585 = (200283141908723330543059913278652878263698718870702868605694885048746192992 : Int) * 998666148932182446606164644427919987002862885039374373385653999445834951585 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G023082P00LogY ^ 2) * q11EdgeS003G023082P00LogH3)) = q11EdgeS003G023082P00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G023082P00LogY ^ 2) 2 3 q11EdgeS003G023082P00LogH3 q11EdgeS003G023082P00LogH2 q11EdgeS003G023082P00LogH3_exact hBridge32
theorem q11EdgeS003G023082P00LogH1_exact : hsum (q11EdgeS003G023082P00LogY ^ 2) 1 5 = q11EdgeS003G023082P00LogH1 := by
  have hBridge1 : q11EdgeS003G023082P00LogY = N3.frac (72665563953) (1172177191729) := rfl
  have hInt2 : (1172177191729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1172177191729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1373999368809684826009441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (72665563953 : Int) * (72665563953 : Int) * (1373999368809684826009441 : Int) = (5280284184607532986209 : Int) * 1172177191729 * 1172177191729 := rfl
  have hBridge6 : (q11EdgeS003G023082P00LogY * q11EdgeS003G023082P00LogY) = N3.frac (5280284184607532986209) (1373999368809684826009441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G023082P00LogY ^ 2) = (q11EdgeS003G023082P00LogY * q11EdgeS003G023082P00LogY) := pow_two q11EdgeS003G023082P00LogY
  have hBridge8 : (q11EdgeS003G023082P00LogY ^ 2) = N3.frac (5280284184607532986209) (1373999368809684826009441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G023082P00LogH1 = N3.frac (1375339314004409797504804956517026116059972281706111270902639746249866655491368679886650526953255969) (4116499974853252150611709810621626686477648648583408999958627459999585789820218580662761830963741955) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G023082P00LogH2 = N3.frac (200283141908723330543059913278652878263698718870702868605694885048746192992) (998666148932182446606164644427919987002862885039374373385653999445834951585) := rfl
  have hInt19 : (1373999368809684826009441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (998666148932182446606164644427919987002862885039374373385653999445834951585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1372166658284417383537236603540542228825882882861136333319542486666528596606739526887587276987913985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (5280284184607532986209 : Int) * (200283141908723330543059913278652878263698718870702868605694885048746192992 : Int) * (1372166658284417383537236603540542228825882882861136333319542486666528596606739526887587276987913985 : Int) = (1057551906664137989189450992161295744696466281658312527699086527779352961543050999687749988447328 : Int) * 1373999368809684826009441 * 998666148932182446606164644427919987002862885039374373385653999445834951585 := rfl
  have hBridge23 : ((q11EdgeS003G023082P00LogY ^ 2) * q11EdgeS003G023082P00LogH2) = N3.frac (1057551906664137989189450992161295744696466281658312527699086527779352961543050999687749988447328) (1372166658284417383537236603540542228825882882861136333319542486666528596606739526887587276987913985) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1372166658284417383537236603540542228825882882861136333319542486666528596606739526887587276987913985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4116499974853252150611709810621626686477648648583408999958627459999585789820218580662761830963741955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1372166658284417383537236603540542228825882882861136333319542486666528596606739526887587276987913985 + (1057551906664137989189450992161295744696466281658312527699086527779352961543050999687749988447328 : Int) * 3) * (4116499974853252150611709810621626686477648648583408999958627459999585789820218580662761830963741955 : Int) = (1375339314004409797504804956517026116059972281706111270902639746249866655491368679886650526953255969 : Int) * 3 * 1372166658284417383537236603540542228825882882861136333319542486666528596606739526887587276987913985 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G023082P00LogY ^ 2) * q11EdgeS003G023082P00LogH2)) = N3.frac (1375339314004409797504804956517026116059972281706111270902639746249866655491368679886650526953255969) (4116499974853252150611709810621626686477648648583408999958627459999585789820218580662761830963741955) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4116499974853252150611709810621626686477648648583408999958627459999585789820218580662761830963741955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4116499974853252150611709810621626686477648648583408999958627459999585789820218580662761830963741955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1375339314004409797504804956517026116059972281706111270902639746249866655491368679886650526953255969 : Int) * 4116499974853252150611709810621626686477648648583408999958627459999585789820218580662761830963741955 = (1375339314004409797504804956517026116059972281706111270902639746249866655491368679886650526953255969 : Int) * 4116499974853252150611709810621626686477648648583408999958627459999585789820218580662761830963741955 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G023082P00LogY ^ 2) * q11EdgeS003G023082P00LogH2)) = q11EdgeS003G023082P00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G023082P00LogY ^ 2) 1 4 q11EdgeS003G023082P00LogH2 q11EdgeS003G023082P00LogH1 q11EdgeS003G023082P00LogH2_exact hBridge32
theorem q11EdgeS003G023082P00LogH0_exact : hsum (q11EdgeS003G023082P00LogY ^ 2) 0 6 = q11EdgeS003G023082P00LogH0 := by
  have hBridge1 : q11EdgeS003G023082P00LogY = N3.frac (72665563953) (1172177191729) := rfl
  have hInt2 : (1172177191729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1172177191729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1373999368809684826009441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (72665563953 : Int) * (72665563953 : Int) * (1373999368809684826009441 : Int) = (5280284184607532986209 : Int) * 1172177191729 * 1172177191729 := rfl
  have hBridge6 : (q11EdgeS003G023082P00LogY * q11EdgeS003G023082P00LogY) = N3.frac (5280284184607532986209) (1373999368809684826009441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G023082P00LogY ^ 2) = (q11EdgeS003G023082P00LogY * q11EdgeS003G023082P00LogY) := pow_two q11EdgeS003G023082P00LogY
  have hBridge8 : (q11EdgeS003G023082P00LogY ^ 2) = N3.frac (5280284184607532986209) (1373999368809684826009441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G023082P00LogH0 = N3.frac (1887776849860552790784186937817415563787139536795320488515541442971398886366999103964067095139604964226376460308868547242892) (1885356122384483971197351270852757453160604432359782779231031433232162467330652381868334706362097412829480130529734505932385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G023082P00LogH1 = N3.frac (1375339314004409797504804956517026116059972281706111270902639746249866655491368679886650526953255969) (4116499974853252150611709810621626686477648648583408999958627459999585789820218580662761830963741955) := rfl
  have hInt19 : (1373999368809684826009441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4116499974853252150611709810621626686477648648583408999958627459999585789820218580662761830963741955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1885356122384483971197351270852757453160604432359782779231031433232162467330652381868334706362097412829480130529734505932385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (5280284184607532986209 : Int) * (1375339314004409797504804956517026116059972281706111270902639746249866655491368679886650526953255969 : Int) * (1885356122384483971197351270852757453160604432359782779231031433232162467330652381868334706362097412829480130529734505932385 : Int) = (2420727476068819586835666964658110626535104435537709284510009739236419036346722095732388777507551396896329779134041310507 : Int) * 1373999368809684826009441 * 4116499974853252150611709810621626686477648648583408999958627459999585789820218580662761830963741955 := rfl
  have hBridge23 : ((q11EdgeS003G023082P00LogY ^ 2) * q11EdgeS003G023082P00LogH1) = N3.frac (2420727476068819586835666964658110626535104435537709284510009739236419036346722095732388777507551396896329779134041310507) (1885356122384483971197351270852757453160604432359782779231031433232162467330652381868334706362097412829480130529734505932385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1885356122384483971197351270852757453160604432359782779231031433232162467330652381868334706362097412829480130529734505932385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1885356122384483971197351270852757453160604432359782779231031433232162467330652381868334706362097412829480130529734505932385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1885356122384483971197351270852757453160604432359782779231031433232162467330652381868334706362097412829480130529734505932385 + (2420727476068819586835666964658110626535104435537709284510009739236419036346722095732388777507551396896329779134041310507 : Int) * 1) * (1885356122384483971197351270852757453160604432359782779231031433232162467330652381868334706362097412829480130529734505932385 : Int) = (1887776849860552790784186937817415563787139536795320488515541442971398886366999103964067095139604964226376460308868547242892 : Int) * 1 * 1885356122384483971197351270852757453160604432359782779231031433232162467330652381868334706362097412829480130529734505932385 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G023082P00LogY ^ 2) * q11EdgeS003G023082P00LogH1)) = N3.frac (1887776849860552790784186937817415563787139536795320488515541442971398886366999103964067095139604964226376460308868547242892) (1885356122384483971197351270852757453160604432359782779231031433232162467330652381868334706362097412829480130529734505932385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1885356122384483971197351270852757453160604432359782779231031433232162467330652381868334706362097412829480130529734505932385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1885356122384483971197351270852757453160604432359782779231031433232162467330652381868334706362097412829480130529734505932385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1887776849860552790784186937817415563787139536795320488515541442971398886366999103964067095139604964226376460308868547242892 : Int) * 1885356122384483971197351270852757453160604432359782779231031433232162467330652381868334706362097412829480130529734505932385 = (1887776849860552790784186937817415563787139536795320488515541442971398886366999103964067095139604964226376460308868547242892 : Int) * 1885356122384483971197351270852757453160604432359782779231031433232162467330652381868334706362097412829480130529734505932385 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G023082P00LogY ^ 2) * q11EdgeS003G023082P00LogH1)) = q11EdgeS003G023082P00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G023082P00LogY ^ 2) 0 5 q11EdgeS003G023082P00LogH1 q11EdgeS003G023082P00LogH0 q11EdgeS003G023082P00LogH1_exact hBridge32
theorem q11EdgeS003G023082P00LogP0_exact : (q11EdgeS003G023082P00LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G023082P00LogP0 := by
  have hBridge1 : q11EdgeS003G023082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G023082P00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G023082P00LogP1_exact : (q11EdgeS003G023082P00LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G023082P00LogP1 := by
  have hBridge1 : q11EdgeS003G023082P00LogP1 = N3.frac (5280284184607532986209) (1373999368809684826009441) := rfl
  have hBridge2 : q11EdgeS003G023082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G023082P00LogY = N3.frac (72665563953) (1172177191729) := rfl
  have hInt4 : (1172177191729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1172177191729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1373999368809684826009441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (72665563953 : Int) * (72665563953 : Int) * (1373999368809684826009441 : Int) = (5280284184607532986209 : Int) * 1172177191729 * 1172177191729 := rfl
  have hBridge8 : (q11EdgeS003G023082P00LogY * q11EdgeS003G023082P00LogY) = N3.frac (5280284184607532986209) (1373999368809684826009441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G023082P00LogY ^ 2) = (q11EdgeS003G023082P00LogY * q11EdgeS003G023082P00LogY) := pow_two q11EdgeS003G023082P00LogY
  have hBridge10 : (q11EdgeS003G023082P00LogY ^ 2) = N3.frac (5280284184607532986209) (1373999368809684826009441) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1373999368809684826009441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1373999368809684826009441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (5280284184607532986209 : Int) * (1373999368809684826009441 : Int) = (5280284184607532986209 : Int) * 1 * 1373999368809684826009441 := rfl
  have hBridge15 : (q11EdgeS003G023082P00LogP0 * (q11EdgeS003G023082P00LogY ^ 2)) = N3.frac (5280284184607532986209) (1373999368809684826009441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1373999368809684826009441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1373999368809684826009441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5280284184607532986209 : Int) * 1373999368809684826009441 = (5280284184607532986209 : Int) * 1373999368809684826009441 := rfl
  have hBridge19 : (q11EdgeS003G023082P00LogP0 * (q11EdgeS003G023082P00LogY ^ 2)) = q11EdgeS003G023082P00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G023082P00LogY ^ 2) 0 q11EdgeS003G023082P00LogP0 q11EdgeS003G023082P00LogP1 q11EdgeS003G023082P00LogP0_exact hBridge19
theorem q11EdgeS003G023082P00LogP2_exact : (q11EdgeS003G023082P00LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G023082P00LogP2 := by
  have hBridge1 : q11EdgeS003G023082P00LogP2 = N3.frac (27881401070216439493044441966244024984191681) (1887874265489412303087913309536514744884621132481) := rfl
  have hBridge2 : q11EdgeS003G023082P00LogP1 = N3.frac (5280284184607532986209) (1373999368809684826009441) := rfl
  have hBridge3 : q11EdgeS003G023082P00LogY = N3.frac (72665563953) (1172177191729) := rfl
  have hInt4 : (1172177191729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1172177191729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1373999368809684826009441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (72665563953 : Int) * (72665563953 : Int) * (1373999368809684826009441 : Int) = (5280284184607532986209 : Int) * 1172177191729 * 1172177191729 := rfl
  have hBridge8 : (q11EdgeS003G023082P00LogY * q11EdgeS003G023082P00LogY) = N3.frac (5280284184607532986209) (1373999368809684826009441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G023082P00LogY ^ 2) = (q11EdgeS003G023082P00LogY * q11EdgeS003G023082P00LogY) := pow_two q11EdgeS003G023082P00LogY
  have hBridge10 : (q11EdgeS003G023082P00LogY ^ 2) = N3.frac (5280284184607532986209) (1373999368809684826009441) := hBridge9.trans hBridge8
  have hInt11 : (1373999368809684826009441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1373999368809684826009441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1887874265489412303087913309536514744884621132481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5280284184607532986209 : Int) * (5280284184607532986209 : Int) * (1887874265489412303087913309536514744884621132481 : Int) = (27881401070216439493044441966244024984191681 : Int) * 1373999368809684826009441 * 1373999368809684826009441 := rfl
  have hBridge15 : (q11EdgeS003G023082P00LogP1 * (q11EdgeS003G023082P00LogY ^ 2)) = N3.frac (27881401070216439493044441966244024984191681) (1887874265489412303087913309536514744884621132481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1887874265489412303087913309536514744884621132481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1887874265489412303087913309536514744884621132481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (27881401070216439493044441966244024984191681 : Int) * 1887874265489412303087913309536514744884621132481 = (27881401070216439493044441966244024984191681 : Int) * 1887874265489412303087913309536514744884621132481 := rfl
  have hBridge19 : (q11EdgeS003G023082P00LogP1 * (q11EdgeS003G023082P00LogY ^ 2)) = q11EdgeS003G023082P00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G023082P00LogY ^ 2) 1 q11EdgeS003G023082P00LogP1 q11EdgeS003G023082P00LogP2 q11EdgeS003G023082P00LogP1_exact hBridge19
theorem q11EdgeS003G023082P00LogP3_exact : (q11EdgeS003G023082P00LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G023082P00LogP3 := by
  have hBridge1 : q11EdgeS003G023082P00LogP3 = N3.frac (147221721115763409763794946898637038921030415282922879975985527329) (2593938049174499861314713362150441524682760740362011359443257141417753121) := rfl
  have hBridge2 : q11EdgeS003G023082P00LogP2 = N3.frac (27881401070216439493044441966244024984191681) (1887874265489412303087913309536514744884621132481) := rfl
  have hBridge3 : q11EdgeS003G023082P00LogY = N3.frac (72665563953) (1172177191729) := rfl
  have hInt4 : (1172177191729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1172177191729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1373999368809684826009441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (72665563953 : Int) * (72665563953 : Int) * (1373999368809684826009441 : Int) = (5280284184607532986209 : Int) * 1172177191729 * 1172177191729 := rfl
  have hBridge8 : (q11EdgeS003G023082P00LogY * q11EdgeS003G023082P00LogY) = N3.frac (5280284184607532986209) (1373999368809684826009441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G023082P00LogY ^ 2) = (q11EdgeS003G023082P00LogY * q11EdgeS003G023082P00LogY) := pow_two q11EdgeS003G023082P00LogY
  have hBridge10 : (q11EdgeS003G023082P00LogY ^ 2) = N3.frac (5280284184607532986209) (1373999368809684826009441) := hBridge9.trans hBridge8
  have hInt11 : (1887874265489412303087913309536514744884621132481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1373999368809684826009441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2593938049174499861314713362150441524682760740362011359443257141417753121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (27881401070216439493044441966244024984191681 : Int) * (5280284184607532986209 : Int) * (2593938049174499861314713362150441524682760740362011359443257141417753121 : Int) = (147221721115763409763794946898637038921030415282922879975985527329 : Int) * 1887874265489412303087913309536514744884621132481 * 1373999368809684826009441 := rfl
  have hBridge15 : (q11EdgeS003G023082P00LogP2 * (q11EdgeS003G023082P00LogY ^ 2)) = N3.frac (147221721115763409763794946898637038921030415282922879975985527329) (2593938049174499861314713362150441524682760740362011359443257141417753121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2593938049174499861314713362150441524682760740362011359443257141417753121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2593938049174499861314713362150441524682760740362011359443257141417753121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (147221721115763409763794946898637038921030415282922879975985527329 : Int) * 2593938049174499861314713362150441524682760740362011359443257141417753121 = (147221721115763409763794946898637038921030415282922879975985527329 : Int) * 2593938049174499861314713362150441524682760740362011359443257141417753121 := rfl
  have hBridge19 : (q11EdgeS003G023082P00LogP2 * (q11EdgeS003G023082P00LogY ^ 2)) = q11EdgeS003G023082P00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G023082P00LogY ^ 2) 2 q11EdgeS003G023082P00LogP2 q11EdgeS003G023082P00LogP3 q11EdgeS003G023082P00LogP2_exact hBridge19
theorem q11EdgeS003G023082P00LogP4_exact : (q11EdgeS003G023082P00LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G023082P00LogP4 := by
  have hBridge1 : q11EdgeS003G023082P00LogP4 = N3.frac (777372525638266417525965969644527459192982870289076535957076208641879442161952949605761) (3564069242297188009187627541663746048898397098340613852778032432900074276900622147759966953215361) := rfl
  have hBridge2 : q11EdgeS003G023082P00LogP3 = N3.frac (147221721115763409763794946898637038921030415282922879975985527329) (2593938049174499861314713362150441524682760740362011359443257141417753121) := rfl
  have hBridge3 : q11EdgeS003G023082P00LogY = N3.frac (72665563953) (1172177191729) := rfl
  have hInt4 : (1172177191729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1172177191729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1373999368809684826009441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (72665563953 : Int) * (72665563953 : Int) * (1373999368809684826009441 : Int) = (5280284184607532986209 : Int) * 1172177191729 * 1172177191729 := rfl
  have hBridge8 : (q11EdgeS003G023082P00LogY * q11EdgeS003G023082P00LogY) = N3.frac (5280284184607532986209) (1373999368809684826009441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G023082P00LogY ^ 2) = (q11EdgeS003G023082P00LogY * q11EdgeS003G023082P00LogY) := pow_two q11EdgeS003G023082P00LogY
  have hBridge10 : (q11EdgeS003G023082P00LogY ^ 2) = N3.frac (5280284184607532986209) (1373999368809684826009441) := hBridge9.trans hBridge8
  have hInt11 : (2593938049174499861314713362150441524682760740362011359443257141417753121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1373999368809684826009441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3564069242297188009187627541663746048898397098340613852778032432900074276900622147759966953215361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (147221721115763409763794946898637038921030415282922879975985527329 : Int) * (5280284184607532986209 : Int) * (3564069242297188009187627541663746048898397098340613852778032432900074276900622147759966953215361 : Int) = (777372525638266417525965969644527459192982870289076535957076208641879442161952949605761 : Int) * 2593938049174499861314713362150441524682760740362011359443257141417753121 * 1373999368809684826009441 := rfl
  have hBridge15 : (q11EdgeS003G023082P00LogP3 * (q11EdgeS003G023082P00LogY ^ 2)) = N3.frac (777372525638266417525965969644527459192982870289076535957076208641879442161952949605761) (3564069242297188009187627541663746048898397098340613852778032432900074276900622147759966953215361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3564069242297188009187627541663746048898397098340613852778032432900074276900622147759966953215361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3564069242297188009187627541663746048898397098340613852778032432900074276900622147759966953215361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (777372525638266417525965969644527459192982870289076535957076208641879442161952949605761 : Int) * 3564069242297188009187627541663746048898397098340613852778032432900074276900622147759966953215361 = (777372525638266417525965969644527459192982870289076535957076208641879442161952949605761 : Int) * 3564069242297188009187627541663746048898397098340613852778032432900074276900622147759966953215361 := rfl
  have hBridge19 : (q11EdgeS003G023082P00LogP3 * (q11EdgeS003G023082P00LogY ^ 2)) = q11EdgeS003G023082P00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G023082P00LogY ^ 2) 3 q11EdgeS003G023082P00LogP3 q11EdgeS003G023082P00LogP4 q11EdgeS003G023082P00LogP3_exact hBridge19
theorem q11EdgeS003G023082P00LogP5_exact : (q11EdgeS003G023082P00LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G023082P00LogP5 := by
  have hBridge1 : q11EdgeS003G023082P00LogP5 = N3.frac (4104747852676152121538546929197692964265864867268546613184563578337356011363291876110267218061367669599950049) (4897028889310347977135977326890279099118453071064370855145536190213409006053642550307362873667785487868779559817492223201) := rfl
  have hBridge2 : q11EdgeS003G023082P00LogP4 = N3.frac (777372525638266417525965969644527459192982870289076535957076208641879442161952949605761) (3564069242297188009187627541663746048898397098340613852778032432900074276900622147759966953215361) := rfl
  have hBridge3 : q11EdgeS003G023082P00LogY = N3.frac (72665563953) (1172177191729) := rfl
  have hInt4 : (1172177191729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1172177191729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1373999368809684826009441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (72665563953 : Int) * (72665563953 : Int) * (1373999368809684826009441 : Int) = (5280284184607532986209 : Int) * 1172177191729 * 1172177191729 := rfl
  have hBridge8 : (q11EdgeS003G023082P00LogY * q11EdgeS003G023082P00LogY) = N3.frac (5280284184607532986209) (1373999368809684826009441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G023082P00LogY ^ 2) = (q11EdgeS003G023082P00LogY * q11EdgeS003G023082P00LogY) := pow_two q11EdgeS003G023082P00LogY
  have hBridge10 : (q11EdgeS003G023082P00LogY ^ 2) = N3.frac (5280284184607532986209) (1373999368809684826009441) := hBridge9.trans hBridge8
  have hInt11 : (3564069242297188009187627541663746048898397098340613852778032432900074276900622147759966953215361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1373999368809684826009441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4897028889310347977135977326890279099118453071064370855145536190213409006053642550307362873667785487868779559817492223201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (777372525638266417525965969644527459192982870289076535957076208641879442161952949605761 : Int) * (5280284184607532986209 : Int) * (4897028889310347977135977326890279099118453071064370855145536190213409006053642550307362873667785487868779559817492223201 : Int) = (4104747852676152121538546929197692964265864867268546613184563578337356011363291876110267218061367669599950049 : Int) * 3564069242297188009187627541663746048898397098340613852778032432900074276900622147759966953215361 * 1373999368809684826009441 := rfl
  have hBridge15 : (q11EdgeS003G023082P00LogP4 * (q11EdgeS003G023082P00LogY ^ 2)) = N3.frac (4104747852676152121538546929197692964265864867268546613184563578337356011363291876110267218061367669599950049) (4897028889310347977135977326890279099118453071064370855145536190213409006053642550307362873667785487868779559817492223201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4897028889310347977135977326890279099118453071064370855145536190213409006053642550307362873667785487868779559817492223201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4897028889310347977135977326890279099118453071064370855145536190213409006053642550307362873667785487868779559817492223201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4104747852676152121538546929197692964265864867268546613184563578337356011363291876110267218061367669599950049 : Int) * 4897028889310347977135977326890279099118453071064370855145536190213409006053642550307362873667785487868779559817492223201 = (4104747852676152121538546929197692964265864867268546613184563578337356011363291876110267218061367669599950049 : Int) * 4897028889310347977135977326890279099118453071064370855145536190213409006053642550307362873667785487868779559817492223201 := rfl
  have hBridge19 : (q11EdgeS003G023082P00LogP4 * (q11EdgeS003G023082P00LogY ^ 2)) = q11EdgeS003G023082P00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G023082P00LogY ^ 2) 4 q11EdgeS003G023082P00LogP4 q11EdgeS003G023082P00LogP5 q11EdgeS003G023082P00LogP4_exact hBridge19
theorem q11EdgeS003G023082P00LogP6_exact : (q11EdgeS003G023082P00LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G023082P00LogP6 := by
  have hBridge1 : q11EdgeS003G023082P00LogP6 = N3.frac (21674235168287617841909358187182210091899284728813315972480936480684517085188626972401829482200859557551335531055469937666205874241) (6728514602955210060649366508820347663047605392184437195496284339466255159536289019325406103604166896493287469561207961537240867291091792105240641) := rfl
  have hBridge2 : q11EdgeS003G023082P00LogP5 = N3.frac (4104747852676152121538546929197692964265864867268546613184563578337356011363291876110267218061367669599950049) (4897028889310347977135977326890279099118453071064370855145536190213409006053642550307362873667785487868779559817492223201) := rfl
  have hBridge3 : q11EdgeS003G023082P00LogY = N3.frac (72665563953) (1172177191729) := rfl
  have hInt4 : (1172177191729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1172177191729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1373999368809684826009441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (72665563953 : Int) * (72665563953 : Int) * (1373999368809684826009441 : Int) = (5280284184607532986209 : Int) * 1172177191729 * 1172177191729 := rfl
  have hBridge8 : (q11EdgeS003G023082P00LogY * q11EdgeS003G023082P00LogY) = N3.frac (5280284184607532986209) (1373999368809684826009441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G023082P00LogY ^ 2) = (q11EdgeS003G023082P00LogY * q11EdgeS003G023082P00LogY) := pow_two q11EdgeS003G023082P00LogY
  have hBridge10 : (q11EdgeS003G023082P00LogY ^ 2) = N3.frac (5280284184607532986209) (1373999368809684826009441) := hBridge9.trans hBridge8
  have hInt11 : (4897028889310347977135977326890279099118453071064370855145536190213409006053642550307362873667785487868779559817492223201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1373999368809684826009441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6728514602955210060649366508820347663047605392184437195496284339466255159536289019325406103604166896493287469561207961537240867291091792105240641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4104747852676152121538546929197692964265864867268546613184563578337356011363291876110267218061367669599950049 : Int) * (5280284184607532986209 : Int) * (6728514602955210060649366508820347663047605392184437195496284339466255159536289019325406103604166896493287469561207961537240867291091792105240641 : Int) = (21674235168287617841909358187182210091899284728813315972480936480684517085188626972401829482200859557551335531055469937666205874241 : Int) * 4897028889310347977135977326890279099118453071064370855145536190213409006053642550307362873667785487868779559817492223201 * 1373999368809684826009441 := rfl
  have hBridge15 : (q11EdgeS003G023082P00LogP5 * (q11EdgeS003G023082P00LogY ^ 2)) = N3.frac (21674235168287617841909358187182210091899284728813315972480936480684517085188626972401829482200859557551335531055469937666205874241) (6728514602955210060649366508820347663047605392184437195496284339466255159536289019325406103604166896493287469561207961537240867291091792105240641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6728514602955210060649366508820347663047605392184437195496284339466255159536289019325406103604166896493287469561207961537240867291091792105240641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (6728514602955210060649366508820347663047605392184437195496284339466255159536289019325406103604166896493287469561207961537240867291091792105240641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (21674235168287617841909358187182210091899284728813315972480936480684517085188626972401829482200859557551335531055469937666205874241 : Int) * 6728514602955210060649366508820347663047605392184437195496284339466255159536289019325406103604166896493287469561207961537240867291091792105240641 = (21674235168287617841909358187182210091899284728813315972480936480684517085188626972401829482200859557551335531055469937666205874241 : Int) * 6728514602955210060649366508820347663047605392184437195496284339466255159536289019325406103604166896493287469561207961537240867291091792105240641 := rfl
  have hBridge19 : (q11EdgeS003G023082P00LogP5 * (q11EdgeS003G023082P00LogY ^ 2)) = q11EdgeS003G023082P00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G023082P00LogY ^ 2) 5 q11EdgeS003G023082P00LogP5 q11EdgeS003G023082P00LogP6 q11EdgeS003G023082P00LogP5_exact hBridge19
def q11EdgeS003G023082P00LogPositive : QI := ⟨((1660743567817 : Rat) / 1099511627776), ((1660743567819 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G023082P00LogPositive_exact : logPos q11EdgeS003G023082P00LogArgument q11EdgeS003G023082P00LogK = q11EdgeS003G023082P00LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G023082P00LogArgument q11EdgeS003G023082P00LogK q11EdgeS003G023082P00LogDown q11EdgeS003G023082P00LogUp q11EdgeS003G023082P00LogY q11EdgeS003G023082P00LogH0 q11EdgeS003G023082P00LogP6 q11EdgeS003G023082P00LogPositive
    q11EdgeS003G023082P00LogDown_exact q11EdgeS003G023082P00LogUp_exact q11EdgeS003G023082P00LogY_exact q11EdgeS003G023082P00LogH0_exact q11EdgeS003G023082P00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G023082P00LogDown = N3.frac (622421377841) (549755813888) := rfl
  have hBridge5 : q11EdgeS003G023082P00LogUp = N3.frac (1244842755683) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G023082P00LogY = N3.frac (72665563953) (1172177191729) := rfl
  have hBridge7 : q11EdgeS003G023082P00LogH0 = N3.frac (1887776849860552790784186937817415563787139536795320488515541442971398886366999103964067095139604964226376460308868547242892) (1885356122384483971197351270852757453160604432359782779231031433232162467330652381868334706362097412829480130529734505932385) := rfl
  have hBridge8 : q11EdgeS003G023082P00LogP6 = N3.frac (21674235168287617841909358187182210091899284728813315972480936480684517085188626972401829482200859557551335531055469937666205874241) (6728514602955210060649366508820347663047605392184437195496284339466255159536289019325406103604166896493287469561207961537240867291091792105240641) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (622421377841 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 622421377840 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G023082P00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (1172177191729 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1172177191728 rfl
  have hInt15 : (0 : Int) * 1172177191729 ≤ (72665563953 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 72665563953 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS003G023082P00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (1172177191729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1885356122384483971197351270852757453160604432359782779231031433232162467330652381868334706362097412829480130529734505932385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2209971444945721256560924934311334482501771558739720310719485211498202166637519815859929494333349175176796395347348550295772340055243665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (72665563953 : Int) * (1887776849860552790784186937817415563787139536795320488515541442971398886366999103964067095139604964226376460308868547242892 : Int) * (2209971444945721256560924934311334482501771558739720310719485211498202166637519815859929494333349175176796395347348550295772340055243665 : Int) = (137176369412534877950660964951078644887551938889935157629357278758660088127174153217794613315849899991148035846027853552748570450672076 : Int) * 1172177191729 * 1885356122384483971197351270852757453160604432359782779231031433232162467330652381868334706362097412829480130529734505932385 := rfl
  have hBridge21 : (q11EdgeS003G023082P00LogY * q11EdgeS003G023082P00LogH0) = N3.frac (137176369412534877950660964951078644887551938889935157629357278758660088127174153217794613315849899991148035846027853552748570450672076) (2209971444945721256560924934311334482501771558739720310719485211498202166637519815859929494333349175176796395347348550295772340055243665) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (2209971444945721256560924934311334482501771558739720310719485211498202166637519815859929494333349175176796395347348550295772340055243665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2209971444945721256560924934311334482501771558739720310719485211498202166637519815859929494333349175176796395347348550295772340055243665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (137176369412534877950660964951078644887551938889935157629357278758660088127174153217794613315849899991148035846027853552748570450672076 : Int) * (2209971444945721256560924934311334482501771558739720310719485211498202166637519815859929494333349175176796395347348550295772340055243665 : Int) = (274352738825069755901321929902157289775103877779870315258714557517320176254348306435589226631699799982296071692055707105497140901344152 : Int) * 1 * 2209971444945721256560924934311334482501771558739720310719485211498202166637519815859929494333349175176796395347348550295772340055243665 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS003G023082P00LogY * q11EdgeS003G023082P00LogH0)) = N3.frac (274352738825069755901321929902157289775103877779870315258714557517320176254348306435589226631699799982296071692055707105497140901344152) (2209971444945721256560924934311334482501771558739720310719485211498202166637519815859929494333349175176796395347348550295772340055243665) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (1172177191729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (6728514602955210060649366508820347663047605392184437195496284339466255159536289019325406103604166896493287469561207961537240867291091792105240641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (7887011351799605573261262204451900032244590034248911276635207143489636695665404136538953936545208378154127123969361316231679645672324348448282867391139858289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (72665563953 : Int) * (21674235168287617841909358187182210091899284728813315972480936480684517085188626972401829482200859557551335531055469937666205874241 : Int) * (7887011351799605573261262204451900032244590034248911276635207143489636695665404136538953936545208378154127123969361316231679645672324348448282867391139858289 : Int) = (1574970521753565611789288310979873032296789481696540273596309877910511525470695322331325906253067435370817856112472468345952606521523660834673 : Int) * 1172177191729 * 6728514602955210060649366508820347663047605392184437195496284339466255159536289019325406103604166896493287469561207961537240867291091792105240641 := rfl
  have hBridge31 : (q11EdgeS003G023082P00LogY * q11EdgeS003G023082P00LogP6) = N3.frac (1574970521753565611789288310979873032296789481696540273596309877910511525470695322331325906253067435370817856112472468345952606521523660834673) (7887011351799605573261262204451900032244590034248911276635207143489636695665404136538953936545208378154127123969361316231679645672324348448282867391139858289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (1172177191729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1172177191729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1373999368809684826009441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (72665563953 : Int) * (72665563953 : Int) * (1373999368809684826009441 : Int) = (5280284184607532986209 : Int) * 1172177191729 * 1172177191729 := rfl
  have hBridge36 : (q11EdgeS003G023082P00LogY * q11EdgeS003G023082P00LogY) = N3.frac (5280284184607532986209) (1373999368809684826009441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS003G023082P00LogY ^ 2) = (q11EdgeS003G023082P00LogY * q11EdgeS003G023082P00LogY) := pow_two q11EdgeS003G023082P00LogY
  have hBridge38 : (q11EdgeS003G023082P00LogY ^ 2) = N3.frac (5280284184607532986209) (1373999368809684826009441) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1373999368809684826009441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1373999368809684826009441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 1373999368809684826009441 - (5280284184607532986209 : Int) * 1) * (1373999368809684826009441 : Int) = (1368719084625077293023232 : Int) * 1 * 1373999368809684826009441 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS003G023082P00LogY ^ 2)) = N3.frac (1368719084625077293023232) (1373999368809684826009441) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (7887011351799605573261262204451900032244590034248911276635207143489636695665404136538953936545208378154127123969361316231679645672324348448282867391139858289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1373999368809684826009441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (7856701540710823367440805708768858045338685667192639829722247272435484202032169474071930912351768648184277725584342402189982355210428425304107593708473417728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1368719084625077293023232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (1574970521753565611789288310979873032296789481696540273596309877910511525470695322331325906253067435370817856112472468345952606521523660834673 : Int) * 1373999368809684826009441 * (7856701540710823367440805708768858045338685667192639829722247272435484202032169474071930912351768648184277725584342402189982355210428425304107593708473417728 : Int) = (1574970521753565611789288310979873032296789481696540273596309877910511525470695322331325906253067435370817856112472468345952606521523660834673 : Int) * 7887011351799605573261262204451900032244590034248911276635207143489636695665404136538953936545208378154127123969361316231679645672324348448282867391139858289 * (1368719084625077293023232 : Int) := rfl
  have hBridge49 : ((q11EdgeS003G023082P00LogY * q11EdgeS003G023082P00LogP6) / ((1 : Rat) - (q11EdgeS003G023082P00LogY ^ 2))) = N3.frac (1574970521753565611789288310979873032296789481696540273596309877910511525470695322331325906253067435370817856112472468345952606521523660834673) (7856701540710823367440805708768858045338685667192639829722247272435484202032169474071930912351768648184277725584342402189982355210428425304107593708473417728) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (7856701540710823367440805708768858045338685667192639829722247272435484202032169474071930912351768648184277725584342402189982355210428425304107593708473417728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (3928350770355411683720402854384429022669342833596319914861123636217742101016084737035965456175884324092138862792171201094991177605214212652053796854236708864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (1574970521753565611789288310979873032296789481696540273596309877910511525470695322331325906253067435370817856112472468345952606521523660834673 : Int) * (3928350770355411683720402854384429022669342833596319914861123636217742101016084737035965456175884324092138862792171201094991177605214212652053796854236708864 : Int) = (1574970521753565611789288310979873032296789481696540273596309877910511525470695322331325906253067435370817856112472468345952606521523660834673 : Int) * 1 * 7856701540710823367440805708768858045338685667192639829722247272435484202032169474071930912351768648184277725584342402189982355210428425304107593708473417728 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS003G023082P00LogY * q11EdgeS003G023082P00LogP6) / ((1 : Rat) - (q11EdgeS003G023082P00LogY ^ 2)))) = N3.frac (1574970521753565611789288310979873032296789481696540273596309877910511525470695322331325906253067435370817856112472468345952606521523660834673) (3928350770355411683720402854384429022669342833596319914861123636217742101016084737035965456175884324092138862792171201094991177605214212652053796854236708864) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS003G023082P00LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS003G023082P00LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS003G023082P00LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS003G023082P00LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1244842755683 : Int) * 549755813888 - (622421377841 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge70 : (q11EdgeS003G023082P00LogUp - q11EdgeS003G023082P00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1244842755682 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (622421377841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 549755813888 * (1244842755682 : Int) = (1 : Int) * 1099511627776 * (622421377841 : Int) := rfl
  have hBridge76 : ((q11EdgeS003G023082P00LogUp - q11EdgeS003G023082P00LogDown) / q11EdgeS003G023082P00LogDown) = N3.frac (1) (1244842755682) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (2209971444945721256560924934311334482501771558739720310719485211498202166637519815859929494333349175176796395347348550295772340055243665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (3928350770355411683720402854384429022669342833596319914861123636217742101016084737035965456175884324092138862792171201094991177605214212652053796854236708864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1512415046586833498232355098938005173727696990934583167221532599943830708891192623758846700627715464775473462174985912421571603378007471871040711788881132912640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((274352738825069755901321929902157289775103877779870315258714557517320176254348306435589226631699799982296071692055707105497140901344152 : Int) * 3928350770355411683720402854384429022669342833596319914861123636217742101016084737035965456175884324092138862792171201094991177605214212652053796854236708864 - (1574970521753565611789288310979873032296789481696540273596309877910511525470695322331325906253067435370817856112472468345952606521523660834673 : Int) * 2209971444945721256560924934311334482501771558739720310719485211498202166637519815859929494333349175176796395347348550295772340055243665) * (1512415046586833498232355098938005173727696990934583167221532599943830708891192623758846700627715464775473462174985912421571603378007471871040711788881132912640 : Int) = (187755914774515583562171781211312482583389517862901305942148752844058477027836963447594840020421986485910854237953154073825972397780466076008219298870860320527 : Int) * 2209971444945721256560924934311334482501771558739720310719485211498202166637519815859929494333349175176796395347348550295772340055243665 * 3928350770355411683720402854384429022669342833596319914861123636217742101016084737035965456175884324092138862792171201094991177605214212652053796854236708864 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS003G023082P00LogY * q11EdgeS003G023082P00LogH0)) - ((2 : Rat) * ((q11EdgeS003G023082P00LogY * q11EdgeS003G023082P00LogP6) / ((1 : Rat) - (q11EdgeS003G023082P00LogY ^ 2))))) = N3.frac (187755914774515583562171781211312482583389517862901305942148752844058477027836963447594840020421986485910854237953154073825972397780466076008219298870860320527) (1512415046586833498232355098938005173727696990934583167221532599943830708891192623758846700627715464775473462174985912421571603378007471871040711788881132912640) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS003G023082P00LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (1512415046586833498232355098938005173727696990934583167221532599943830708891192623758846700627715464775473462174985912421571603378007471871040711788881132912640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (144235138567622518370852956670570866940278719991167370531228313440688200844878446937451047957202478864238115518091765634686622941780802905181952647102464000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((187755914774515583562171781211312482583389517862901305942148752844058477027836963447594840020421986485910854237953154073825972397780466076008219298870860320527 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 1512415046586833498232355098938005173727696990934583167221532599943830708891192623758846700627715464775473462174985912421571603378007471871040711788881132912640) * (144235138567622518370852956670570866940278719991167370531228313440688200844878446937451047957202478864238115518091765634686622941780802905181952647102464000000000000000000000 : Int) = (217858158639022782790826561950518058914550203551472601069990758691204943969678943410756743869669280790046671798695217319850358348264229084637546337291518798502744274940816351 : Int) * 1512415046586833498232355098938005173727696990934583167221532599943830708891192623758846700627715464775473462174985912421571603378007471871040711788881132912640 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS003G023082P00LogY * q11EdgeS003G023082P00LogH0)) - ((2 : Rat) * ((q11EdgeS003G023082P00LogY * q11EdgeS003G023082P00LogP6) / ((1 : Rat) - (q11EdgeS003G023082P00LogY ^ 2))))) + ((q11EdgeS003G023082P00LogK : Rat) * L2.lo)) = N3.frac (217858158639022782790826561950518058914550203551472601069990758691204943969678943410756743869669280790046671798695217319850358348264229084637546337291518798502744274940816351) (144235138567622518370852956670570866940278719991167370531228313440688200844878446937451047957202478864238115518091765634686622941780802905181952647102464000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (2209971444945721256560924934311334482501771558739720310719485211498202166637519815859929494333349175176796395347348550295772340055243665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (3928350770355411683720402854384429022669342833596319914861123636217742101016084737035965456175884324092138862792171201094991177605214212652053796854236708864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1512415046586833498232355098938005173727696990934583167221532599943830708891192623758846700627715464775473462174985912421571603378007471871040711788881132912640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((274352738825069755901321929902157289775103877779870315258714557517320176254348306435589226631699799982296071692055707105497140901344152 : Int) * 3928350770355411683720402854384429022669342833596319914861123636217742101016084737035965456175884324092138862792171201094991177605214212652053796854236708864 + (1574970521753565611789288310979873032296789481696540273596309877910511525470695322331325906253067435370817856112472468345952606521523660834673 : Int) * 2209971444945721256560924934311334482501771558739720310719485211498202166637519815859929494333349175176796395347348550295772340055243665) * (1512415046586833498232355098938005173727696990934583167221532599943830708891192623758846700627715464775473462174985912421571603378007471871040711788881132912640 : Int) = (187755914774516796289473531456833560335388972365136174470049659180069146186442954541469452455820181606858669099878389603575179001581092459515240872089703018737 : Int) * 2209971444945721256560924934311334482501771558739720310719485211498202166637519815859929494333349175176796395347348550295772340055243665 * 3928350770355411683720402854384429022669342833596319914861123636217742101016084737035965456175884324092138862792171201094991177605214212652053796854236708864 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS003G023082P00LogY * q11EdgeS003G023082P00LogH0)) + ((2 : Rat) * ((q11EdgeS003G023082P00LogY * q11EdgeS003G023082P00LogP6) / ((1 : Rat) - (q11EdgeS003G023082P00LogY ^ 2))))) = N3.frac (187755914774516796289473531456833560335388972365136174470049659180069146186442954541469452455820181606858669099878389603575179001581092459515240872089703018737) (1512415046586833498232355098938005173727696990934583167221532599943830708891192623758846700627715464775473462174985912421571603378007471871040711788881132912640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (1512415046586833498232355098938005173727696990934583167221532599943830708891192623758846700627715464775473462174985912421571603378007471871040711788881132912640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1244842755682 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1512415046586833498232355098938005173727696990934583167221532599943830708891192623758846700627715464775473462174985912421571603378007471871040711788881132912640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((187755914774516796289473531456833560335388972365136174470049659180069146186442954541469452455820181606858669099878389603575179001581092459515240872089703018737 : Int) * 1244842755682 + (1 : Int) * 1512415046586833498232355098938005173727696990934583167221532599943830708891192623758846700627715464775473462174985912421571603378007471871040711788881132912640) * (1512415046586833498232355098938005173727696990934583167221532599943830708891192623758846700627715464775473462174985912421571603378007471871040711788881132912640 : Int) = (187755914775731740939858905830217393682509372990347335187726464519042221029750528489438027162465985036622195759658602792191825220311761685447869656023934038257 : Int) * 1512415046586833498232355098938005173727696990934583167221532599943830708891192623758846700627715464775473462174985912421571603378007471871040711788881132912640 * 1244842755682 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS003G023082P00LogY * q11EdgeS003G023082P00LogH0)) + ((2 : Rat) * ((q11EdgeS003G023082P00LogY * q11EdgeS003G023082P00LogP6) / ((1 : Rat) - (q11EdgeS003G023082P00LogY ^ 2))))) + ((q11EdgeS003G023082P00LogUp - q11EdgeS003G023082P00LogDown) / q11EdgeS003G023082P00LogDown)) = N3.frac (187755914775731740939858905830217393682509372990347335187726464519042221029750528489438027162465985036622195759658602792191825220311761685447869656023934038257) (1512415046586833498232355098938005173727696990934583167221532599943830708891192623758846700627715464775473462174985912421571603378007471871040711788881132912640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS003G023082P00LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (1512415046586833498232355098938005173727696990934583167221532599943830708891192623758846700627715464775473462174985912421571603378007471871040711788881132912640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (144235138567622518370852956670570866940278719991167370531228313440688200844878446937451047957202478864238115518091765634686622941780802905181952647102464000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((187755914775731740939858905830217393682509372990347335187726464519042221029750528489438027162465985036622195759658602792191825220311761685447869656023934038257 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 1512415046586833498232355098938005173727696990934583167221532599943830708891192623758846700627715464775473462174985912421571603378007471871040711788881132912640) * (144235138567622518370852956670570866940278719991167370531228313440688200844878446937451047957202478864238115518091765634686622941780802905181952647102464000000000000000000000 : Int) = (217858158639138764596695850844415933565084315082284105395193043089937406884752016820955990138878797677542574329647754822894181566312445659714869637072277528577825282285802529 : Int) * 1512415046586833498232355098938005173727696990934583167221532599943830708891192623758846700627715464775473462174985912421571603378007471871040711788881132912640 * 250000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS003G023082P00LogY * q11EdgeS003G023082P00LogH0)) + ((2 : Rat) * ((q11EdgeS003G023082P00LogY * q11EdgeS003G023082P00LogP6) / ((1 : Rat) - (q11EdgeS003G023082P00LogY ^ 2))))) + ((q11EdgeS003G023082P00LogUp - q11EdgeS003G023082P00LogDown) / q11EdgeS003G023082P00LogDown)) + ((q11EdgeS003G023082P00LogK : Rat) * L2.hi)) = N3.frac (217858158639138764596695850844415933565084315082284105395193043089937406884752016820955990138878797677542574329647754822894181566312445659714869637072277528577825282285802529) (144235138567622518370852956670570866940278719991167370531228313440688200844878446937451047957202478864238115518091765634686622941780802905181952647102464000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (144235138567622518370852956670570866940278719991167370531228313440688200844878446937451047957202478864238115518091765634686622941780802905181952647102464000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1660743567817 : Int) * 144235138567622518370852956670570866940278719991167370531228313440688200844878446937451047957202478864238115518091765634686622941780802905181952647102464000000000000000000000 ≤ (217858158639022782790826561950518058914550203551472601069990758691204943969678943410756743869669280790046671798695217319850358348264229084637546337291518798502744274940816351 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 101176621810027648144645435083706295218554141503682514947869591942464519084566419879565844976081473438299916496281909180858332692836251574330974649255021343241872150286565376 rfl
  have hInt114 : (217858158639022782790826561950518058914550203551472601069990758691204943969678943410756743869669280790046671798695217319850358348264229084637546337291518798502744274940816351 : Int) * 1099511627776 < ((1660743567817 : Int)+1) * 144235138567622518370852956670570866940278719991167370531228313440688200844878446937451047957202478864238115518091765634686622941780802905181952647102464000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 43058516757594870226207521586864571721724578487484855583358721498223681760312027057885202981121005425938199021809856453828290248944551330850977997847442656758127849713434623 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS003G023082P00LogY * q11EdgeS003G023082P00LogH0)) - ((2 : Rat) * ((q11EdgeS003G023082P00LogY * q11EdgeS003G023082P00LogP6) / ((1 : Rat) - (q11EdgeS003G023082P00LogY ^ 2))))) + ((q11EdgeS003G023082P00LogK : Rat) * L2.lo))) = N3.frac (1660743567817) 1099511627776 := root129_rdn_cert (1660743567817 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (144235138567622518370852956670570866940278719991167370531228313440688200844878446937451047957202478864238115518091765634686622941780802905181952647102464000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1660743567819 : Int)-1) * 144235138567622518370852956670570866940278719991167370531228313440688200844878446937451047957202478864238115518091765634686622941780802905181952647102464000000000000000000000 < (217858158639138764596695850844415933565084315082284105395193043089937406884752016820955990138878797677542574329647754822894181566312445659714869637072277528577825282285802529 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 84464827406146992191043188928703545334763720342943324140661009387325309475004598888965818780059846911924534747590764684748897868106903076102677231327482424189436715287445503 rfl
  have hInt118 : (217858158639138764596695850844415933565084315082284105395193043089937406884752016820955990138878797677542574329647754822894181566312445659714869637072277528577825282285802529 : Int) * 1099511627776 ≤ (1660743567819 : Int) * 144235138567622518370852956670570866940278719991167370531228313440688200844878446937451047957202478864238115518091765634686622941780802905181952647102464000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 59770311161475526179809767741867321605514999648224046390567304053362891369873848048485229177142631952313580770501000949937725073673899829079275415774981575810563284712554496 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS003G023082P00LogY * q11EdgeS003G023082P00LogH0)) + ((2 : Rat) * ((q11EdgeS003G023082P00LogY * q11EdgeS003G023082P00LogP6) / ((1 : Rat) - (q11EdgeS003G023082P00LogY ^ 2))))) + ((q11EdgeS003G023082P00LogUp - q11EdgeS003G023082P00LogDown) / q11EdgeS003G023082P00LogDown)) + ((q11EdgeS003G023082P00LogK : Rat) * L2.hi))) = N3.frac (1660743567819) 1099511627776 := root129_rup_cert (1660743567819 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS003G023082P00LogPositive.lo = N3.frac (1660743567817) (1099511627776) := rfl
  have hBridge121 : q11EdgeS003G023082P00LogPositive.hi = N3.frac (1660743567819) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1660743567817 : Int) * 1099511627776 = (1660743567817 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS003G023082P00LogY * q11EdgeS003G023082P00LogH0)) - ((2 : Rat) * ((q11EdgeS003G023082P00LogY * q11EdgeS003G023082P00LogP6) / ((1 : Rat) - (q11EdgeS003G023082P00LogY ^ 2))))) + ((q11EdgeS003G023082P00LogK : Rat) * L2.lo))) = q11EdgeS003G023082P00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1660743567819 : Int) * 1099511627776 = (1660743567819 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS003G023082P00LogY * q11EdgeS003G023082P00LogH0)) + ((2 : Rat) * ((q11EdgeS003G023082P00LogY * q11EdgeS003G023082P00LogP6) / ((1 : Rat) - (q11EdgeS003G023082P00LogY ^ 2))))) + ((q11EdgeS003G023082P00LogUp - q11EdgeS003G023082P00LogDown) / q11EdgeS003G023082P00LogDown)) + ((q11EdgeS003G023082P00LogK : Rat) * L2.hi))) = q11EdgeS003G023082P00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS003G023082P00LogValue : QI := ⟨((1660743567817 : Rat) / 1099511627776), ((1660743567819 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G023082P00LogValue_exact : logI q11EdgeS003G023082P00LogArgument = q11EdgeS003G023082P00LogValue := by
  refine q11LogI082_exact q11EdgeS003G023082P00LogArgument q11EdgeS003G023082P00LogK q11EdgeS003G023082P00LogPositive q11EdgeS003G023082P00LogValue q11EdgeS003G023082P00LogK_exact q11EdgeS003G023082P00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G023082P00LogArgument = N3.frac (118147978276432894392438687659858845990448161) (26088651622897043640572477753245104025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (26088651622897043640572477753245104025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26088651622897043640572477753245104024999999 rfl
  have hInt7 : (0 : Int) * 26088651622897043640572477753245104025000000 < (118147978276432894392438687659858845990448161 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 118147978276432894392438687659858845990448160 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G023082P00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G023082P00LogPositive.lo = N3.frac (1660743567817) (1099511627776) := rfl
  have hBridge10 : q11EdgeS003G023082P00LogPositive.hi = N3.frac (1660743567819) (1099511627776) := rfl
  have hBridge11 : q11EdgeS003G023082P00LogValue.lo = N3.frac (1660743567817) (1099511627776) := rfl
  have hBridge12 : q11EdgeS003G023082P00LogValue.hi = N3.frac (1660743567819) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1660743567817 : Int) * 1099511627776 = (1660743567817 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS003G023082P00LogPositive.lo = q11EdgeS003G023082P00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1660743567819 : Int) * 1099511627776 = (1660743567819 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS003G023082P00LogPositive.hi = q11EdgeS003G023082P00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G023082P00AtanMagnitude : Rat := ((10738896409799822443119 : Rat) / 1680500573050000000000)
def q11EdgeS003G023082P00AtanReduced : Rat := ((1680500573050000000000 : Rat) / 10738896409799822443119)
def q11EdgeS003G023082P00AtanRatio : Rat := ((-4016894117599822443119 : Rat) / 44636086212249289772476)
def q11EdgeS003G023082P00AtanDown : Rat := ((-98947335321 : Rat) / 1099511627776)
def q11EdgeS003G023082P00AtanUp : Rat := ((-12368416915 : Rat) / 137438953472)
def q11EdgeS003G023082P00AtanIndex : Nat := 1
theorem q11EdgeS003G023082P00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G023082P00AtanArgument = q11EdgeS003G023082P00AtanMagnitude := by
  have hBridge1 : q11EdgeS003G023082P00AtanArgument = N3.frac (10738896409799822443119) (1680500573050000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1680500573050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1680500573049999999999 rfl
  have hInt5 : (0 : Int) * 1680500573050000000000 ≤ (10738896409799822443119 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10738896409799822443119 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G023082P00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G023082P00AtanMagnitude = N3.frac (10738896409799822443119) (1680500573050000000000) := rfl
  have hInt8 : (1680500573050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1680500573050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (10738896409799822443119 : Int) * 1680500573050000000000 = (10738896409799822443119 : Int) * 1680500573050000000000 := rfl
  have hBridge11 : q11EdgeS003G023082P00AtanArgument = q11EdgeS003G023082P00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G023082P00AtanReduced_exact : q11AtanPArg082 q11EdgeS003G023082P00AtanMagnitude = q11EdgeS003G023082P00AtanReduced := by
  have hBridge1 : q11EdgeS003G023082P00AtanMagnitude = N3.frac (10738896409799822443119) (1680500573050000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1680500573050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1680500573049999999999 rfl
  have hInt5 : (1 : Int) * 1680500573050000000000 < (10738896409799822443119 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9058395836749822443118 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G023082P00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1680500573050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (10738896409799822443119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (10738896409799822443119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 1680500573050000000000 * (10738896409799822443119 : Int) = (1680500573050000000000 : Int) * 1 * (10738896409799822443119 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G023082P00AtanMagnitude) = N3.frac (1680500573050000000000) (10738896409799822443119) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G023082P00AtanReduced = N3.frac (1680500573050000000000) (10738896409799822443119) := rfl
  have hInt14 : (10738896409799822443119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (10738896409799822443119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1680500573050000000000 : Int) * 10738896409799822443119 = (1680500573050000000000 : Int) * 10738896409799822443119 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G023082P00AtanMagnitude) = q11EdgeS003G023082P00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G023082P00AtanIndex_exact : atIdx q11EdgeS003G023082P00AtanReduced = q11EdgeS003G023082P00AtanIndex := by
  have hBridge1 : q11EdgeS003G023082P00AtanReduced = N3.frac (1680500573050000000000) (10738896409799822443119) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (10738896409799822443119 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10738896409799822443118 rfl
  have hInt12 : (1 : Int) * 10738896409799822443119 ≤ (1680500573050000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2705108174600177556881 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G023082P00AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (10738896409799822443119 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10738896409799822443118 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (1680500573050000000000 : Int) * 8 < (3 : Int) * 10738896409799822443119 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18772684644999467329356 rfl
  have hBridge25 : q11EdgeS003G023082P00AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS003G023082P00AtanIndex]
theorem q11EdgeS003G023082P00AtanRatio_exact : (q11EdgeS003G023082P00AtanReduced - (q11EdgeS003G023082P00AtanIndex : Rat) / 4) / (1 + q11EdgeS003G023082P00AtanReduced * ((q11EdgeS003G023082P00AtanIndex : Rat) / 4)) = q11EdgeS003G023082P00AtanRatio := by
  have hBridge1 : q11EdgeS003G023082P00AtanReduced = N3.frac (1680500573050000000000) (10738896409799822443119) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS003G023082P00AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS003G023082P00AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS003G023082P00AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G023082P00AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (10738896409799822443119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (42955585639199289772476 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1680500573050000000000 : Int) * 4 - (1 : Int) * 10738896409799822443119) * (42955585639199289772476 : Int) = (-4016894117599822443119 : Int) * 10738896409799822443119 * 4 := rfl
  have hBridge16 : (q11EdgeS003G023082P00AtanReduced - ((q11EdgeS003G023082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (-4016894117599822443119) (42955585639199289772476) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (10738896409799822443119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (10738896409799822443119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1680500573050000000000 : Int) * (1 : Int) * (10738896409799822443119 : Int) = (420125143262500000000 : Int) * 10738896409799822443119 * 4 := rfl
  have hBridge22 : (q11EdgeS003G023082P00AtanReduced * ((q11EdgeS003G023082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (420125143262500000000) (10738896409799822443119) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (10738896409799822443119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10738896409799822443119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 10738896409799822443119 + (420125143262500000000 : Int) * 1) * (10738896409799822443119 : Int) = (11159021553062322443119 : Int) * 1 * 10738896409799822443119 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G023082P00AtanReduced * ((q11EdgeS003G023082P00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (11159021553062322443119) (10738896409799822443119) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (42955585639199289772476 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (10738896409799822443119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (44636086212249289772476 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11159021553062322443119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-4016894117599822443119 : Int) * 10738896409799822443119 * (44636086212249289772476 : Int) = (-4016894117599822443119 : Int) * 42955585639199289772476 * (11159021553062322443119 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G023082P00AtanReduced - ((q11EdgeS003G023082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G023082P00AtanReduced * ((q11EdgeS003G023082P00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-4016894117599822443119) (44636086212249289772476) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G023082P00AtanRatio = N3.frac (-4016894117599822443119) (44636086212249289772476) := rfl
  have hInt35 : (44636086212249289772476 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (44636086212249289772476 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-4016894117599822443119 : Int) * 44636086212249289772476 = (-4016894117599822443119 : Int) * 44636086212249289772476 := rfl
  have hBridge38 : ((q11EdgeS003G023082P00AtanReduced - ((q11EdgeS003G023082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G023082P00AtanReduced * ((q11EdgeS003G023082P00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G023082P00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G023082P00AtanDown_exact : rdn q11EdgeS003G023082P00AtanRatio = q11EdgeS003G023082P00AtanDown := by
  have hBridge1 : q11EdgeS003G023082P00AtanRatio = N3.frac (-4016894117599822443119) (44636086212249289772476) := rfl
  have hInt2 : 0 < (44636086212249289772476 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-98947335321 : Int) * 44636086212249289772476 ≤ (-4016894117599822443119 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14475308158929707951452 rfl
  have hInt4 : (-4016894117599822443119 : Int) * 1099511627776 < ((-98947335321 : Int)+1) * 44636086212249289772476 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 30160778053319581821023 rfl
  have hBridge5 : (rdn q11EdgeS003G023082P00AtanRatio) = N3.frac (-98947335321) 1099511627776 := root129_rdn_cert (-98947335321 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G023082P00AtanDown = N3.frac (-98947335321) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-98947335321 : Int) * 1099511627776 = (-98947335321 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G023082P00AtanRatio) = q11EdgeS003G023082P00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G023082P00AtanUp_exact : rup q11EdgeS003G023082P00AtanRatio = q11EdgeS003G023082P00AtanUp := by
  have hBridge1 : q11EdgeS003G023082P00AtanRatio = N3.frac (-4016894117599822443119) (44636086212249289772476) := rfl
  have hInt2 : 0 < (44636086212249289772476 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-98947335320 : Int)-1) * 44636086212249289772476 < (-4016894117599822443119 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14475308158929707951451 rfl
  have hInt4 : (-4016894117599822443119 : Int) * 1099511627776 ≤ (-98947335320 : Int) * 44636086212249289772476 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 30160778053319581821024 rfl
  have hBridge5 : (rup q11EdgeS003G023082P00AtanRatio) = N3.frac (-98947335320) 1099511627776 := root129_rup_cert (-98947335320 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G023082P00AtanUp = N3.frac (-12368416915) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-98947335320 : Int) * 137438953472 = (-12368416915 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G023082P00AtanRatio) = q11EdgeS003G023082P00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G023082P00AtanH0 : Rat := ((991495392778015722774405663516276075882480640503969151379916554524921872792944598500779659156793945174789608432258944460877 : Rat) / (385 * 2 ^ 400))
def q11EdgeS003G023082P00AtanH1 : Rat := ((818382037782152461036492024266747156101681585681254242567882006843949235205922090439966541321026089 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS003G023082P00AtanH2 : Rat := ((135265156526515857243529460774772547836489630881635771780944787540495658477 : Rat) / (385 * 2 ^ 240))
def q11EdgeS003G023082P00AtanH3 : Rat := ((15975924765802642609858345191978429937294935631655 : Rat) / (77 * 2 ^ 160))
def q11EdgeS003G023082P00AtanH4 : Rat := ((13210068839256783194210567 : Rat) / (99 * 2 ^ 80))
def q11EdgeS003G023082P00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G023082P00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G023082P00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G023082P00AtanP1 : Rat := ((9790575167126414173041 : Rat) / (1 * 2 ^ 80))
def q11EdgeS003G023082P00AtanP2 : Rat := ((95855362103152412815680091488839639891187681 : Rat) / (1 * 2 ^ 160))
def q11EdgeS003G023082P00AtanP3 : Rat := ((938479127843034381661145674752199485087453577292422452916941507921 : Rat) / (1 * 2 ^ 240))
def q11EdgeS003G023082P00AtanP4 : Rat := ((9188250443926467753881329161408167663681843067607702820339733001263992316789800766157761 : Rat) / (1 * 2 ^ 320))
def q11EdgeS003G023082P00AtanP5 : Rat := ((89958256625644726246739374714754802023005192052778494531452418831820553530070545136478909214598068575759121201 : Rat) / (1 * 2 ^ 400))
def q11EdgeS003G023082P00AtanP6 : Rat := ((880743073397022470775380573985330458957655149582820757122284730869447959082966637502373775665511369874891439848454213532437305742241 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS003G023082P00AtanH6_exact : hsum (-q11EdgeS003G023082P00AtanDown ^ 2) 6 0 = q11EdgeS003G023082P00AtanH6 := by
  have hBridge1 : q11EdgeS003G023082P00AtanDown = N3.frac (-98947335321) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-98947335321 : Int) * (-98947335321 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9790575167126414173041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G023082P00AtanDown * q11EdgeS003G023082P00AtanDown) = N3.frac (9790575167126414173041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G023082P00AtanDown ^ 2) = (q11EdgeS003G023082P00AtanDown * q11EdgeS003G023082P00AtanDown) := pow_two q11EdgeS003G023082P00AtanDown
  have hBridge8 : (q11EdgeS003G023082P00AtanDown ^ 2) = N3.frac (9790575167126414173041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G023082P00AtanDown ^ 2)) = N3.frac (-9790575167126414173041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9790575167126414173041) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G023082P00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G023082P00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G023082P00AtanH5_exact : hsum (-q11EdgeS003G023082P00AtanDown ^ 2) 5 1 = q11EdgeS003G023082P00AtanH5 := by
  have hBridge1 : q11EdgeS003G023082P00AtanDown = N3.frac (-98947335321) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-98947335321 : Int) * (-98947335321 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9790575167126414173041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G023082P00AtanDown * q11EdgeS003G023082P00AtanDown) = N3.frac (9790575167126414173041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G023082P00AtanDown ^ 2) = (q11EdgeS003G023082P00AtanDown * q11EdgeS003G023082P00AtanDown) := pow_two q11EdgeS003G023082P00AtanDown
  have hBridge8 : (q11EdgeS003G023082P00AtanDown ^ 2) = N3.frac (9790575167126414173041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G023082P00AtanDown ^ 2)) = N3.frac (-9790575167126414173041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9790575167126414173041) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G023082P00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G023082P00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-9790575167126414173041 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G023082P00AtanDown ^ 2)) * q11EdgeS003G023082P00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G023082P00AtanDown ^ 2)) * q11EdgeS003G023082P00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G023082P00AtanDown ^ 2)) * q11EdgeS003G023082P00AtanH6)) = q11EdgeS003G023082P00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G023082P00AtanDown ^ 2) 5 0 q11EdgeS003G023082P00AtanH6 q11EdgeS003G023082P00AtanH5 q11EdgeS003G023082P00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_c7f1def5e9c3f5c3 : q11EdgeS003G023082P00AtanH4 = N3.frac (13210068839256783194210567) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G023082P00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G023082P00AtanH4_exact : hsum (-q11EdgeS003G023082P00AtanDown ^ 2) 4 2 = q11EdgeS003G023082P00AtanH4 := by
  have hBridge1 : q11EdgeS003G023082P00AtanDown = N3.frac (-98947335321) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-98947335321 : Int) * (-98947335321 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9790575167126414173041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G023082P00AtanDown * q11EdgeS003G023082P00AtanDown) = N3.frac (9790575167126414173041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G023082P00AtanDown ^ 2) = (q11EdgeS003G023082P00AtanDown * q11EdgeS003G023082P00AtanDown) := pow_two q11EdgeS003G023082P00AtanDown
  have hBridge8 : (q11EdgeS003G023082P00AtanDown ^ 2) = N3.frac (9790575167126414173041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G023082P00AtanDown ^ 2)) = N3.frac (-9790575167126414173041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9790575167126414173041) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G023082P00AtanH4 = N3.frac (13210068839256783194210567) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_c7f1def5e9c3f5c3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G023082P00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-9790575167126414173041 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-9790575167126414173041 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G023082P00AtanDown ^ 2)) * q11EdgeS003G023082P00AtanH5) = N3.frac (-9790575167126414173041) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-9790575167126414173041 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13210068839256783194210567 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G023082P00AtanDown ^ 2)) * q11EdgeS003G023082P00AtanH5)) = N3.frac (13210068839256783194210567) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13210068839256783194210567 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13210068839256783194210567 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G023082P00AtanDown ^ 2)) * q11EdgeS003G023082P00AtanH5)) = q11EdgeS003G023082P00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G023082P00AtanDown ^ 2) 4 1 q11EdgeS003G023082P00AtanH5 q11EdgeS003G023082P00AtanH4 q11EdgeS003G023082P00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_22d15c098d26bc80 : q11EdgeS003G023082P00AtanH3 = N3.frac (15975924765802642609858345191978429937294935631655) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G023082P00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G023082P00AtanH3_exact : hsum (-q11EdgeS003G023082P00AtanDown ^ 2) 3 3 = q11EdgeS003G023082P00AtanH3 := by
  have hBridge1 : q11EdgeS003G023082P00AtanDown = N3.frac (-98947335321) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-98947335321 : Int) * (-98947335321 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9790575167126414173041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G023082P00AtanDown * q11EdgeS003G023082P00AtanDown) = N3.frac (9790575167126414173041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G023082P00AtanDown ^ 2) = (q11EdgeS003G023082P00AtanDown * q11EdgeS003G023082P00AtanDown) := pow_two q11EdgeS003G023082P00AtanDown
  have hBridge8 : (q11EdgeS003G023082P00AtanDown ^ 2) = N3.frac (9790575167126414173041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G023082P00AtanDown ^ 2)) = N3.frac (-9790575167126414173041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9790575167126414173041) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G023082P00AtanH3 = N3.frac (15975924765802642609858345191978429937294935631655) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_22d15c098d26bc80
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G023082P00AtanH4 = N3.frac (13210068839256783194210567) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_c7f1def5e9c3f5c3
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-9790575167126414173041 : Int) * (13210068839256783194210567 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-14370463548184212911741138271526182702903191583 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G023082P00AtanDown ^ 2)) * q11EdgeS003G023082P00AtanH4) = N3.frac (-14370463548184212911741138271526182702903191583) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-14370463548184212911741138271526182702903191583 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (15975924765802642609858345191978429937294935631655 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G023082P00AtanDown ^ 2)) * q11EdgeS003G023082P00AtanH4)) = N3.frac (15975924765802642609858345191978429937294935631655) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (15975924765802642609858345191978429937294935631655 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (15975924765802642609858345191978429937294935631655 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G023082P00AtanDown ^ 2)) * q11EdgeS003G023082P00AtanH4)) = q11EdgeS003G023082P00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G023082P00AtanDown ^ 2) 3 2 q11EdgeS003G023082P00AtanH4 q11EdgeS003G023082P00AtanH3 q11EdgeS003G023082P00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_53b41d6cfb1685a2 : q11EdgeS003G023082P00AtanH2 = N3.frac (135265156526515857243529460774772547836489630881635771780944787540495658477) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G023082P00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G023082P00AtanH2_exact : hsum (-q11EdgeS003G023082P00AtanDown ^ 2) 2 4 = q11EdgeS003G023082P00AtanH2 := by
  have hBridge1 : q11EdgeS003G023082P00AtanDown = N3.frac (-98947335321) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-98947335321 : Int) * (-98947335321 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9790575167126414173041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G023082P00AtanDown * q11EdgeS003G023082P00AtanDown) = N3.frac (9790575167126414173041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G023082P00AtanDown ^ 2) = (q11EdgeS003G023082P00AtanDown * q11EdgeS003G023082P00AtanDown) := pow_two q11EdgeS003G023082P00AtanDown
  have hBridge8 : (q11EdgeS003G023082P00AtanDown ^ 2) = N3.frac (9790575167126414173041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G023082P00AtanDown ^ 2)) = N3.frac (-9790575167126414173041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9790575167126414173041) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G023082P00AtanH2 = N3.frac (135265156526515857243529460774772547836489630881635771780944787540495658477) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_53b41d6cfb1685a2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G023082P00AtanH3 = N3.frac (15975924765802642609858345191978429937294935631655) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_22d15c098d26bc80
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-9790575167126414173041 : Int) * (15975924765802642609858345191978429937294935631655 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-156413492283947226876889356486435576445325835557377598883777991807212855 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G023082P00AtanDown ^ 2)) * q11EdgeS003G023082P00AtanH3) = N3.frac (-156413492283947226876889356486435576445325835557377598883777991807212855) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-156413492283947226876889356486435576445325835557377598883777991807212855 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (135265156526515857243529460774772547836489630881635771780944787540495658477 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G023082P00AtanDown ^ 2)) * q11EdgeS003G023082P00AtanH3)) = N3.frac (135265156526515857243529460774772547836489630881635771780944787540495658477) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (135265156526515857243529460774772547836489630881635771780944787540495658477 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (135265156526515857243529460774772547836489630881635771780944787540495658477 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G023082P00AtanDown ^ 2)) * q11EdgeS003G023082P00AtanH3)) = q11EdgeS003G023082P00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G023082P00AtanDown ^ 2) 2 3 q11EdgeS003G023082P00AtanH3 q11EdgeS003G023082P00AtanH2 q11EdgeS003G023082P00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_f95114cf37da428b : q11EdgeS003G023082P00AtanH1 = N3.frac (818382037782152461036492024266747156101681585681254242567882006843949235205922090439966541321026089) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G023082P00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G023082P00AtanH1_exact : hsum (-q11EdgeS003G023082P00AtanDown ^ 2) 1 5 = q11EdgeS003G023082P00AtanH1 := by
  have hBridge1 : q11EdgeS003G023082P00AtanDown = N3.frac (-98947335321) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-98947335321 : Int) * (-98947335321 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9790575167126414173041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G023082P00AtanDown * q11EdgeS003G023082P00AtanDown) = N3.frac (9790575167126414173041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G023082P00AtanDown ^ 2) = (q11EdgeS003G023082P00AtanDown * q11EdgeS003G023082P00AtanDown) := pow_two q11EdgeS003G023082P00AtanDown
  have hBridge8 : (q11EdgeS003G023082P00AtanDown ^ 2) = N3.frac (9790575167126414173041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G023082P00AtanDown ^ 2)) = N3.frac (-9790575167126414173041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9790575167126414173041) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G023082P00AtanH1 = N3.frac (818382037782152461036492024266747156101681585681254242567882006843949235205922090439966541321026089) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_f95114cf37da428b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G023082P00AtanH2 = N3.frac (135265156526515857243529460774772547836489630881635771780944787540495658477) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_53b41d6cfb1685a2
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-9790575167126414173041 : Int) * (135265156526515857243529460774772547836489630881635771780944787540495658477 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-1324323682465973561863777536176802673453218475352357953909670722535119739874840439624620716518557 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G023082P00AtanDown ^ 2)) * q11EdgeS003G023082P00AtanH2) = N3.frac (-1324323682465973561863777536176802673453218475352357953909670722535119739874840439624620716518557) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-1324323682465973561863777536176802673453218475352357953909670722535119739874840439624620716518557 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (818382037782152461036492024266747156101681585681254242567882006843949235205922090439966541321026089 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G023082P00AtanDown ^ 2)) * q11EdgeS003G023082P00AtanH2)) = N3.frac (818382037782152461036492024266747156101681585681254242567882006843949235205922090439966541321026089) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (818382037782152461036492024266747156101681585681254242567882006843949235205922090439966541321026089 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (818382037782152461036492024266747156101681585681254242567882006843949235205922090439966541321026089 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G023082P00AtanDown ^ 2)) * q11EdgeS003G023082P00AtanH2)) = q11EdgeS003G023082P00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G023082P00AtanDown ^ 2) 1 4 q11EdgeS003G023082P00AtanH2 q11EdgeS003G023082P00AtanH1 q11EdgeS003G023082P00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_ce7893c1444a40ad : q11EdgeS003G023082P00AtanH0 = N3.frac (991495392778015722774405663516276075882480640503969151379916554524921872792944598500779659156793945174789608432258944460877) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G023082P00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G023082P00AtanH0_exact : hsum (-q11EdgeS003G023082P00AtanDown ^ 2) 0 6 = q11EdgeS003G023082P00AtanH0 := by
  have hBridge1 : q11EdgeS003G023082P00AtanDown = N3.frac (-98947335321) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-98947335321 : Int) * (-98947335321 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9790575167126414173041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G023082P00AtanDown * q11EdgeS003G023082P00AtanDown) = N3.frac (9790575167126414173041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G023082P00AtanDown ^ 2) = (q11EdgeS003G023082P00AtanDown * q11EdgeS003G023082P00AtanDown) := pow_two q11EdgeS003G023082P00AtanDown
  have hBridge8 : (q11EdgeS003G023082P00AtanDown ^ 2) = N3.frac (9790575167126414173041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G023082P00AtanDown ^ 2)) = N3.frac (-9790575167126414173041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9790575167126414173041) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G023082P00AtanH0 = N3.frac (991495392778015722774405663516276075882480640503969151379916554524921872792944598500779659156793945174789608432258944460877) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_ce7893c1444a40ad
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G023082P00AtanH1 = N3.frac (818382037782152461036492024266747156101681585681254242567882006843949235205922090439966541321026089) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_f95114cf37da428b
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-9790575167126414173041 : Int) * (818382037782152461036492024266747156101681585681254242567882006843949235205922090439966541321026089 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-2670810285444084243123217704883495734456089735281901059887297743227461683539261431633801856059119928033112777248840488883 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G023082P00AtanDown ^ 2)) * q11EdgeS003G023082P00AtanH1) = N3.frac (-2670810285444084243123217704883495734456089735281901059887297743227461683539261431633801856059119928033112777248840488883) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-2670810285444084243123217704883495734456089735281901059887297743227461683539261431633801856059119928033112777248840488883 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (991495392778015722774405663516276075882480640503969151379916554524921872792944598500779659156793945174789608432258944460877 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G023082P00AtanDown ^ 2)) * q11EdgeS003G023082P00AtanH1)) = N3.frac (991495392778015722774405663516276075882480640503969151379916554524921872792944598500779659156793945174789608432258944460877) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (991495392778015722774405663516276075882480640503969151379916554524921872792944598500779659156793945174789608432258944460877 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (991495392778015722774405663516276075882480640503969151379916554524921872792944598500779659156793945174789608432258944460877 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G023082P00AtanDown ^ 2)) * q11EdgeS003G023082P00AtanH1)) = q11EdgeS003G023082P00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G023082P00AtanDown ^ 2) 0 5 q11EdgeS003G023082P00AtanH1 q11EdgeS003G023082P00AtanH0 q11EdgeS003G023082P00AtanH1_exact hBridge33
theorem q11EdgeS003G023082P00AtanP0_exact : (q11EdgeS003G023082P00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G023082P00AtanP0 := by
  have hBridge1 : q11EdgeS003G023082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G023082P00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_dd6b3e6d541e397c : q11EdgeS003G023082P00AtanP1 = N3.frac (9790575167126414173041) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G023082P00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G023082P00AtanP1_exact : (q11EdgeS003G023082P00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G023082P00AtanP1 := by
  have hBridge1 : q11EdgeS003G023082P00AtanP1 = N3.frac (9790575167126414173041) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_dd6b3e6d541e397c
  have hBridge2 : q11EdgeS003G023082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G023082P00AtanDown = N3.frac (-98947335321) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-98947335321 : Int) * (-98947335321 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9790575167126414173041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G023082P00AtanDown * q11EdgeS003G023082P00AtanDown) = N3.frac (9790575167126414173041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G023082P00AtanDown ^ 2) = (q11EdgeS003G023082P00AtanDown * q11EdgeS003G023082P00AtanDown) := pow_two q11EdgeS003G023082P00AtanDown
  have hBridge10 : (q11EdgeS003G023082P00AtanDown ^ 2) = N3.frac (9790575167126414173041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (9790575167126414173041 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9790575167126414173041 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G023082P00AtanP0 * (q11EdgeS003G023082P00AtanDown ^ 2)) = N3.frac (9790575167126414173041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9790575167126414173041 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (9790575167126414173041 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G023082P00AtanP0 * (q11EdgeS003G023082P00AtanDown ^ 2)) = q11EdgeS003G023082P00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G023082P00AtanDown ^ 2) 0 q11EdgeS003G023082P00AtanP0 q11EdgeS003G023082P00AtanP1 q11EdgeS003G023082P00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_1a60f36be2bc3805 : q11EdgeS003G023082P00AtanP2 = N3.frac (95855362103152412815680091488839639891187681) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G023082P00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G023082P00AtanP2_exact : (q11EdgeS003G023082P00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G023082P00AtanP2 := by
  have hBridge1 : q11EdgeS003G023082P00AtanP2 = N3.frac (95855362103152412815680091488839639891187681) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_1a60f36be2bc3805
  have hBridge2 : q11EdgeS003G023082P00AtanP1 = N3.frac (9790575167126414173041) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_dd6b3e6d541e397c
  have hBridge3 : q11EdgeS003G023082P00AtanDown = N3.frac (-98947335321) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-98947335321 : Int) * (-98947335321 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9790575167126414173041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G023082P00AtanDown * q11EdgeS003G023082P00AtanDown) = N3.frac (9790575167126414173041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G023082P00AtanDown ^ 2) = (q11EdgeS003G023082P00AtanDown * q11EdgeS003G023082P00AtanDown) := pow_two q11EdgeS003G023082P00AtanDown
  have hBridge10 : (q11EdgeS003G023082P00AtanDown ^ 2) = N3.frac (9790575167126414173041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (9790575167126414173041 : Int) * (9790575167126414173041 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (95855362103152412815680091488839639891187681 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G023082P00AtanP1 * (q11EdgeS003G023082P00AtanDown ^ 2)) = N3.frac (95855362103152412815680091488839639891187681) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (95855362103152412815680091488839639891187681 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (95855362103152412815680091488839639891187681 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G023082P00AtanP1 * (q11EdgeS003G023082P00AtanDown ^ 2)) = q11EdgeS003G023082P00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G023082P00AtanDown ^ 2) 1 q11EdgeS003G023082P00AtanP1 q11EdgeS003G023082P00AtanP2 q11EdgeS003G023082P00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_331151816cda58cb : q11EdgeS003G023082P00AtanP3 = N3.frac (938479127843034381661145674752199485087453577292422452916941507921) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G023082P00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G023082P00AtanP3_exact : (q11EdgeS003G023082P00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G023082P00AtanP3 := by
  have hBridge1 : q11EdgeS003G023082P00AtanP3 = N3.frac (938479127843034381661145674752199485087453577292422452916941507921) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_331151816cda58cb
  have hBridge2 : q11EdgeS003G023082P00AtanP2 = N3.frac (95855362103152412815680091488839639891187681) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_1a60f36be2bc3805
  have hBridge3 : q11EdgeS003G023082P00AtanDown = N3.frac (-98947335321) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-98947335321 : Int) * (-98947335321 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9790575167126414173041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G023082P00AtanDown * q11EdgeS003G023082P00AtanDown) = N3.frac (9790575167126414173041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G023082P00AtanDown ^ 2) = (q11EdgeS003G023082P00AtanDown * q11EdgeS003G023082P00AtanDown) := pow_two q11EdgeS003G023082P00AtanDown
  have hBridge10 : (q11EdgeS003G023082P00AtanDown ^ 2) = N3.frac (9790575167126414173041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (95855362103152412815680091488839639891187681 : Int) * (9790575167126414173041 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (938479127843034381661145674752199485087453577292422452916941507921 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G023082P00AtanP2 * (q11EdgeS003G023082P00AtanDown ^ 2)) = N3.frac (938479127843034381661145674752199485087453577292422452916941507921) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (938479127843034381661145674752199485087453577292422452916941507921 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (938479127843034381661145674752199485087453577292422452916941507921 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G023082P00AtanP2 * (q11EdgeS003G023082P00AtanDown ^ 2)) = q11EdgeS003G023082P00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G023082P00AtanDown ^ 2) 2 q11EdgeS003G023082P00AtanP2 q11EdgeS003G023082P00AtanP3 q11EdgeS003G023082P00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_64523176571b47bd : q11EdgeS003G023082P00AtanP4 = N3.frac (9188250443926467753881329161408167663681843067607702820339733001263992316789800766157761) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G023082P00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G023082P00AtanP4_exact : (q11EdgeS003G023082P00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G023082P00AtanP4 := by
  have hBridge1 : q11EdgeS003G023082P00AtanP4 = N3.frac (9188250443926467753881329161408167663681843067607702820339733001263992316789800766157761) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_64523176571b47bd
  have hBridge2 : q11EdgeS003G023082P00AtanP3 = N3.frac (938479127843034381661145674752199485087453577292422452916941507921) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_331151816cda58cb
  have hBridge3 : q11EdgeS003G023082P00AtanDown = N3.frac (-98947335321) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-98947335321 : Int) * (-98947335321 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9790575167126414173041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G023082P00AtanDown * q11EdgeS003G023082P00AtanDown) = N3.frac (9790575167126414173041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G023082P00AtanDown ^ 2) = (q11EdgeS003G023082P00AtanDown * q11EdgeS003G023082P00AtanDown) := pow_two q11EdgeS003G023082P00AtanDown
  have hBridge10 : (q11EdgeS003G023082P00AtanDown ^ 2) = N3.frac (9790575167126414173041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (938479127843034381661145674752199485087453577292422452916941507921 : Int) * (9790575167126414173041 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (9188250443926467753881329161408167663681843067607702820339733001263992316789800766157761 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G023082P00AtanP3 * (q11EdgeS003G023082P00AtanDown ^ 2)) = N3.frac (9188250443926467753881329161408167663681843067607702820339733001263992316789800766157761) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9188250443926467753881329161408167663681843067607702820339733001263992316789800766157761 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (9188250443926467753881329161408167663681843067607702820339733001263992316789800766157761 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G023082P00AtanP3 * (q11EdgeS003G023082P00AtanDown ^ 2)) = q11EdgeS003G023082P00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G023082P00AtanDown ^ 2) 3 q11EdgeS003G023082P00AtanP3 q11EdgeS003G023082P00AtanP4 q11EdgeS003G023082P00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_36fb81e1c7391bf4 : q11EdgeS003G023082P00AtanP5 = N3.frac (89958256625644726246739374714754802023005192052778494531452418831820553530070545136478909214598068575759121201) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G023082P00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G023082P00AtanP5_exact : (q11EdgeS003G023082P00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G023082P00AtanP5 := by
  have hBridge1 : q11EdgeS003G023082P00AtanP5 = N3.frac (89958256625644726246739374714754802023005192052778494531452418831820553530070545136478909214598068575759121201) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_36fb81e1c7391bf4
  have hBridge2 : q11EdgeS003G023082P00AtanP4 = N3.frac (9188250443926467753881329161408167663681843067607702820339733001263992316789800766157761) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_64523176571b47bd
  have hBridge3 : q11EdgeS003G023082P00AtanDown = N3.frac (-98947335321) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-98947335321 : Int) * (-98947335321 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9790575167126414173041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G023082P00AtanDown * q11EdgeS003G023082P00AtanDown) = N3.frac (9790575167126414173041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G023082P00AtanDown ^ 2) = (q11EdgeS003G023082P00AtanDown * q11EdgeS003G023082P00AtanDown) := pow_two q11EdgeS003G023082P00AtanDown
  have hBridge10 : (q11EdgeS003G023082P00AtanDown ^ 2) = N3.frac (9790575167126414173041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (9188250443926467753881329161408167663681843067607702820339733001263992316789800766157761 : Int) * (9790575167126414173041 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (89958256625644726246739374714754802023005192052778494531452418831820553530070545136478909214598068575759121201 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G023082P00AtanP4 * (q11EdgeS003G023082P00AtanDown ^ 2)) = N3.frac (89958256625644726246739374714754802023005192052778494531452418831820553530070545136478909214598068575759121201) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (89958256625644726246739374714754802023005192052778494531452418831820553530070545136478909214598068575759121201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (89958256625644726246739374714754802023005192052778494531452418831820553530070545136478909214598068575759121201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G023082P00AtanP4 * (q11EdgeS003G023082P00AtanDown ^ 2)) = q11EdgeS003G023082P00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G023082P00AtanDown ^ 2) 4 q11EdgeS003G023082P00AtanP4 q11EdgeS003G023082P00AtanP5 q11EdgeS003G023082P00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_aa842084ffa9166e : q11EdgeS003G023082P00AtanP6 = N3.frac (880743073397022470775380573985330458957655149582820757122284730869447959082966637502373775665511369874891439848454213532437305742241) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS003G023082P00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G023082P00AtanP6_exact : (q11EdgeS003G023082P00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G023082P00AtanP6 := by
  have hBridge1 : q11EdgeS003G023082P00AtanP6 = N3.frac (880743073397022470775380573985330458957655149582820757122284730869447959082966637502373775665511369874891439848454213532437305742241) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_aa842084ffa9166e
  have hBridge2 : q11EdgeS003G023082P00AtanP5 = N3.frac (89958256625644726246739374714754802023005192052778494531452418831820553530070545136478909214598068575759121201) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_36fb81e1c7391bf4
  have hBridge3 : q11EdgeS003G023082P00AtanDown = N3.frac (-98947335321) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-98947335321 : Int) * (-98947335321 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9790575167126414173041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G023082P00AtanDown * q11EdgeS003G023082P00AtanDown) = N3.frac (9790575167126414173041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G023082P00AtanDown ^ 2) = (q11EdgeS003G023082P00AtanDown * q11EdgeS003G023082P00AtanDown) := pow_two q11EdgeS003G023082P00AtanDown
  have hBridge10 : (q11EdgeS003G023082P00AtanDown ^ 2) = N3.frac (9790575167126414173041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (89958256625644726246739374714754802023005192052778494531452418831820553530070545136478909214598068575759121201 : Int) * (9790575167126414173041 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (880743073397022470775380573985330458957655149582820757122284730869447959082966637502373775665511369874891439848454213532437305742241 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G023082P00AtanP5 * (q11EdgeS003G023082P00AtanDown ^ 2)) = N3.frac (880743073397022470775380573985330458957655149582820757122284730869447959082966637502373775665511369874891439848454213532437305742241) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (880743073397022470775380573985330458957655149582820757122284730869447959082966637502373775665511369874891439848454213532437305742241 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (880743073397022470775380573985330458957655149582820757122284730869447959082966637502373775665511369874891439848454213532437305742241 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G023082P00AtanP5 * (q11EdgeS003G023082P00AtanDown ^ 2)) = q11EdgeS003G023082P00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G023082P00AtanDown ^ 2) 5 q11EdgeS003G023082P00AtanP5 q11EdgeS003G023082P00AtanP6 q11EdgeS003G023082P00AtanP5_exact hBridge19
def q11EdgeS003G023082P00AtanSeries : QI := ⟨((-1541834676641307100324112550318143633576635691830941370347010949371422641247048160957472648318235285873979099154504725429405719500920316315949835133895167005881 : Rat) / (5005 * 2 ^ 520)), ((-1541834676625615645501015410461405076143036247195131378635159015351761226953297602724226934521127043339572347657593330954482868077951368951973698030291019017031 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS003G023082P00AtanShifted : QI := ⟨((254315569808987213100884463077462707151713506123935028943169877988134837430831038791878888282943163181007345799104227363529331995373313750124854796626212696570828137971458711 : Rat) / (477313995361328125 * 2 ^ 520)), ((254315569810483666849344799013598214645408179484303029428045123816465703087471077076797612097908746131149268034442626728247217915085695976921189316350365241654058443795455337 : Rat) / (477313995361328125 * 2 ^ 520))⟩
def q11EdgeS003G023082P00AtanPositive : QI := ⟨((2319170316685127103147651715193668280568973244285911032559486245813825091821940217657491937646523181811814823743096605984000472691551203512757007570162406329844265970887434903 : Rat) / (477313995361328125 * 2 ^ 520)), ((2319170316686623556904303711126063883092375924862590099922783638362378727114262192591071236286991462835552129384480580501988452538292804817253908274392637071043450917003844969 : Rat) / (477313995361328125 * 2 ^ 520))⟩
def q11EdgeS003G023082P00AtanValue : QI := ⟨((1556433452531 : Rat) / 1099511627776), ((1556433452533 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_8b48094e6543616f : q11EdgeS003G023082P00AtanSeries.lo = N3.frac (-1541834676641307100324112550318143633576635691830941370347010949371422641247048160957472648318235285873979099154504725429405719500920316315949835133895167005881) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G023082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_34cbcf78ad3f3490 : q11EdgeS003G023082P00AtanSeries.hi = N3.frac (-1541834676625615645501015410461405076143036247195131378635159015351761226953297602724226934521127043339572347657593330954482868077951368951973698030291019017031) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G023082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G023082P00AtanSeries_exact : atser q11EdgeS003G023082P00AtanRatio = q11EdgeS003G023082P00AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G023082P00AtanRatio q11EdgeS003G023082P00AtanDown q11EdgeS003G023082P00AtanUp q11EdgeS003G023082P00AtanH0 q11EdgeS003G023082P00AtanP6 q11EdgeS003G023082P00AtanSeries
    q11EdgeS003G023082P00AtanDown_exact q11EdgeS003G023082P00AtanUp_exact q11EdgeS003G023082P00AtanH0_exact q11EdgeS003G023082P00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G023082P00AtanDown = N3.frac (-98947335321) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G023082P00AtanUp = N3.frac (-12368416915) (137438953472) := rfl
  have hBridge6 : q11EdgeS003G023082P00AtanH0 = N3.frac (991495392778015722774405663516276075882480640503969151379916554524921872792944598500779659156793945174789608432258944460877) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_ce7893c1444a40ad
  have hBridge7 : q11EdgeS003G023082P00AtanP6 = N3.frac (880743073397022470775380573985330458957655149582820757122284730869447959082966637502373775665511369874891439848454213532437305742241) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_aa842084ffa9166e
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-98947335321 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 98947335320 rfl
  have hBridge11 : q11EdgeS003G023082P00AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (-98947335321 : Int) * (991495392778015722774405663516276075882480640503969151379916554524921872792944598500779659156793945174789608432258944460877 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (-98105827098432923438369293624426464821553852925237090053028413185576424398570795990832358814523378608512397341173014891071912084736517 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G023082P00AtanDown * q11EdgeS003G023082P00AtanH0) = N3.frac (-98105827098432923438369293624426464821553852925237090053028413185576424398570795990832358814523378608512397341173014891071912084736517) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS003G023082P00AtanDown) = N3.frac (98947335321) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-98947335321) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (98947335321 : Int) * (880743073397022470775380573985330458957655149582820757122284730869447959082966637502373775665511369874891439848454213532437305742241 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (87147180215063296978783504525515942257477932225653778716017806266977507081541387540403231914252183449948941117157500489909410001687319020994361 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS003G023082P00AtanDown) * q11EdgeS003G023082P00AtanP6) = N3.frac (87147180215063296978783504525515942257477932225653778716017806266977507081541387540403231914252183449948941117157500489909410001687319020994361) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (87147180215063296978783504525515942257477932225653778716017806266977507081541387540403231914252183449948941117157500489909410001687319020994361 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (87147180215063296978783504525515942257477932225653778716017806266977507081541387540403231914252183449948941117157500489909410001687319020994361 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS003G023082P00AtanDown) * q11EdgeS003G023082P00AtanP6) / (13 : Rat)) = N3.frac (87147180215063296978783504525515942257477932225653778716017806266977507081541387540403231914252183449948941117157500489909410001687319020994361) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt33 : ((-98105827098432923438369293624426464821553852925237090053028413185576424398570795990832358814523378608512397341173014891071912084736517 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (87147180215063296978783504525515942257477932225653778716017806266977507081541387540403231914252183449948941117157500489909410001687319020994361 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (-1541834676641307100324112550318143633576635691830941370347010949371422641247048160957472648318235285873979099154504725429405719500920316315949835133895167005881 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS003G023082P00AtanDown * q11EdgeS003G023082P00AtanH0) - (((-q11EdgeS003G023082P00AtanDown) * q11EdgeS003G023082P00AtanP6) / (13 : Rat))) = N3.frac (-1541834676641307100324112550318143633576635691830941370347010949371422641247048160957472648318235285873979099154504725429405719500920316315949835133895167005881) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt38 : ((-98105827098432923438369293624426464821553852925237090053028413185576424398570795990832358814523378608512397341173014891071912084736517 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (87147180215063296978783504525515942257477932225653778716017806266977507081541387540403231914252183449948941117157500489909410001687319020994361 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (-1541834676641239996995346951579469970278151044555403112339197195961811307536222588277019861449829175385405124973248264744745508225543086070248535898249001347911 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS003G023082P00AtanDown * q11EdgeS003G023082P00AtanH0) + (((-q11EdgeS003G023082P00AtanDown) * q11EdgeS003G023082P00AtanP6) / (13 : Rat))) = N3.frac (-1541834676641239996995346951579469970278151044555403112339197195961811307536222588277019861449829175385405124973248264744745508225543086070248535898249001347911) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-12368416915 : Int) * 1099511627776 - (-98947335321 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS003G023082P00AtanUp - q11EdgeS003G023082P00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt48 : ((-1541834676641239996995346951579469970278151044555403112339197195961811307536222588277019861449829175385405124973248264744745508225543086070248535898249001347911 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (-1541834676625615645501015410461405076143036247195131378635159015351761226953297602724226934521127043339572347657593330954482868077951368951973698030291019017031 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS003G023082P00AtanDown * q11EdgeS003G023082P00AtanH0) + (((-q11EdgeS003G023082P00AtanDown) * q11EdgeS003G023082P00AtanP6) / (13 : Rat))) + (q11EdgeS003G023082P00AtanUp - q11EdgeS003G023082P00AtanDown)) = N3.frac (-1541834676625615645501015410461405076143036247195131378635159015351761226953297602724226934521127043339572347657593330954482868077951368951973698030291019017031) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS003G023082P00AtanSeries.lo = N3.frac (-1541834676641307100324112550318143633576635691830941370347010949371422641247048160957472648318235285873979099154504725429405719500920316315949835133895167005881) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8b48094e6543616f
  have hBridge53 : q11EdgeS003G023082P00AtanSeries.hi = N3.frac (-1541834676625615645501015410461405076143036247195131378635159015351761226953297602724226934521127043339572347657593330954482868077951368951973698030291019017031) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_34cbcf78ad3f3490
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt56 : (-1541834676641307100324112550318143633576635691830941370347010949371422641247048160957472648318235285873979099154504725429405719500920316315949835133895167005881 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (-1541834676641307100324112550318143633576635691830941370347010949371422641247048160957472648318235285873979099154504725429405719500920316315949835133895167005881 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS003G023082P00AtanDown * q11EdgeS003G023082P00AtanH0) - (((-q11EdgeS003G023082P00AtanDown) * q11EdgeS003G023082P00AtanP6) / (13 : Rat))) = q11EdgeS003G023082P00AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt60 : (-1541834676625615645501015410461405076143036247195131378635159015351761226953297602724226934521127043339572347657593330954482868077951368951973698030291019017031 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (-1541834676625615645501015410461405076143036247195131378635159015351761226953297602724226934521127043339572347657593330954482868077951368951973698030291019017031 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS003G023082P00AtanDown * q11EdgeS003G023082P00AtanH0) + (((-q11EdgeS003G023082P00AtanDown) * q11EdgeS003G023082P00AtanP6) / (13 : Rat))) + (q11EdgeS003G023082P00AtanUp - q11EdgeS003G023082P00AtanDown)) = q11EdgeS003G023082P00AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_22e0dde8b06a18ca : q11EdgeS003G023082P00AtanShifted.lo = N3.frac (254315569808987213100884463077462707151713506123935028943169877988134837430831038791878888282943163181007345799104227363529331995373313750124854796626212696570828137971458711) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G023082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_bb859973c37a36e6 : q11EdgeS003G023082P00AtanShifted.hi = N3.frac (254315569810483666849344799013598214645408179484303029428045123816465703087471077076797612097908746131149268034442626728247217915085695976921189316350365241654058443795455337) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G023082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G023082P00AtanShifted_exact : atanS q11EdgeS003G023082P00AtanReduced = q11EdgeS003G023082P00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G023082P00AtanReduced q11EdgeS003G023082P00AtanRatio q11EdgeS003G023082P00AtanIndex q11EdgeS003G023082P00AtanSeries q11EdgeS003G023082P00AtanShifted
    q11EdgeS003G023082P00AtanIndex_exact q11EdgeS003G023082P00AtanRatio_exact q11EdgeS003G023082P00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G023082P00AtanSeries.lo = N3.frac (-1541834676641307100324112550318143633576635691830941370347010949371422641247048160957472648318235285873979099154504725429405719500920316315949835133895167005881) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8b48094e6543616f
  have hBridge9 : q11EdgeS003G023082P00AtanSeries.hi = N3.frac (-1541834676625615645501015410461405076143036247195131378635159015351761226953297602724226934521127043339572347657593330954482868077951368951973698030291019017031) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_34cbcf78ad3f3490
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt12 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((244978663126864154172 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (-1541834676641307100324112550318143633576635691830941370347010949371422641247048160957472648318235285873979099154504725429405719500920316315949835133895167005881 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (254315569808987213100884463077462707151713506123935028943169877988134837430831038791878888282943163181007345799104227363529331995373313750124854796626212696570828137971458711 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS003G023082P00AtanSeries.lo) = N3.frac (254315569808987213100884463077462707151713506123935028943169877988134837430831038791878888282943163181007345799104227363529331995373313750124854796626212696570828137971458711) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt17 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((244978663126864154174 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (-1541834676625615645501015410461405076143036247195131378635159015351761226953297602724226934521127043339572347657593330954482868077951368951973698030291019017031 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (254315569810483666849344799013598214645408179484303029428045123816465703087471077076797612097908746131149268034442626728247217915085695976921189316350365241654058443795455337 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS003G023082P00AtanSeries.hi) = N3.frac (254315569810483666849344799013598214645408179484303029428045123816465703087471077076797612097908746131149268034442626728247217915085695976921189316350365241654058443795455337) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G023082P00AtanShifted.lo = N3.frac (254315569808987213100884463077462707151713506123935028943169877988134837430831038791878888282943163181007345799104227363529331995373313750124854796626212696570828137971458711) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_22e0dde8b06a18ca
  have hBridge21 : q11EdgeS003G023082P00AtanShifted.hi = N3.frac (254315569810483666849344799013598214645408179484303029428045123816465703087471077076797612097908746131149268034442626728247217915085695976921189316350365241654058443795455337) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bb859973c37a36e6
  have hInt22 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (254315569808987213100884463077462707151713506123935028943169877988134837430831038791878888282943163181007345799104227363529331995373313750124854796626212696570828137971458711 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (254315569808987213100884463077462707151713506123935028943169877988134837430831038791878888282943163181007345799104227363529331995373313750124854796626212696570828137971458711 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS003G023082P00AtanSeries.lo) = q11EdgeS003G023082P00AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt27 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt28 : (254315569810483666849344799013598214645408179484303029428045123816465703087471077076797612097908746131149268034442626728247217915085695976921189316350365241654058443795455337 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (254315569810483666849344799013598214645408179484303029428045123816465703087471077076797612097908746131149268034442626728247217915085695976921189316350365241654058443795455337 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS003G023082P00AtanSeries.hi) = q11EdgeS003G023082P00AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G023082P00AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_1ed0d2c6c7f232a4 : q11EdgeS003G023082P00AtanPositive.lo = N3.frac (2319170316685127103147651715193668280568973244285911032559486245813825091821940217657491937646523181811814823743096605984000472691551203512757007570162406329844265970887434903) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G023082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8a275f3a6e42e12a : q11EdgeS003G023082P00AtanPositive.hi = N3.frac (2319170316686623556904303711126063883092375924862590099922783638362378727114262192591071236286991462835552129384480580501988452538292804817253908274392637071043450917003844969) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G023082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G023082P00AtanPositive_exact : atanP q11EdgeS003G023082P00AtanMagnitude = q11EdgeS003G023082P00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G023082P00AtanMagnitude q11EdgeS003G023082P00AtanReduced q11EdgeS003G023082P00AtanShifted q11EdgeS003G023082P00AtanPositive
    q11EdgeS003G023082P00AtanReduced_exact q11EdgeS003G023082P00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G023082P00AtanMagnitude = N3.frac (10738896409799822443119) (1680500573050000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1680500573050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1680500573049999999999 rfl
  have hInt7 : (1 : Int) * 1680500573050000000000 < (10738896409799822443119 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9058395836749822443118 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G023082P00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G023082P00AtanShifted.lo = N3.frac (254315569808987213100884463077462707151713506123935028943169877988134837430831038791878888282943163181007345799104227363529331995373313750124854796626212696570828137971458711) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_22e0dde8b06a18ca
  have hBridge24 : q11EdgeS003G023082P00AtanShifted.hi = N3.frac (254315569810483666849344799013598214645408179484303029428045123816465703087471077076797612097908746131149268034442626728247217915085695976921189316350365241654058443795455337) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bb859973c37a36e6
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt32 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt33 : ((157079632679489661923 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) - (254315569810483666849344799013598214645408179484303029428045123816465703087471077076797612097908746131149268034442626728247217915085695976921189316350365241654058443795455337 : Int) * 100000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (2319170316685127103147651715193668280568973244285911032559486245813825091821940217657491937646523181811814823743096605984000472691551203512757007570162406329844265970887434903 : Int) * 100000000000000000000 * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G023082P00AtanShifted.hi) = N3.frac (2319170316685127103147651715193668280568973244285911032559486245813825091821940217657491937646523181811814823743096605984000472691551203512757007570162406329844265970887434903) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt42 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt43 : ((314159265358979323847 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) - (254315569808987213100884463077462707151713506123935028943169877988134837430831038791878888282943163181007345799104227363529331995373313750124854796626212696570828137971458711 : Int) * 200000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (2319170316686623556904303711126063883092375924862590099922783638362378727114262192591071236286991462835552129384480580501988452538292804817253908274392637071043450917003844969 : Int) * 200000000000000000000 * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G023082P00AtanShifted.lo) = N3.frac (2319170316686623556904303711126063883092375924862590099922783638362378727114262192591071236286991462835552129384480580501988452538292804817253908274392637071043450917003844969) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G023082P00AtanPositive.lo = N3.frac (2319170316685127103147651715193668280568973244285911032559486245813825091821940217657491937646523181811814823743096605984000472691551203512757007570162406329844265970887434903) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1ed0d2c6c7f232a4
  have hBridge46 : q11EdgeS003G023082P00AtanPositive.hi = N3.frac (2319170316686623556904303711126063883092375924862590099922783638362378727114262192591071236286991462835552129384480580501988452538292804817253908274392637071043450917003844969) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8a275f3a6e42e12a
  have hInt47 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt48 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt49 : (2319170316685127103147651715193668280568973244285911032559486245813825091821940217657491937646523181811814823743096605984000472691551203512757007570162406329844265970887434903 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (2319170316685127103147651715193668280568973244285911032559486245813825091821940217657491937646523181811814823743096605984000472691551203512757007570162406329844265970887434903 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G023082P00AtanShifted.hi) = q11EdgeS003G023082P00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt52 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt53 : (2319170316686623556904303711126063883092375924862590099922783638362378727114262192591071236286991462835552129384480580501988452538292804817253908274392637071043450917003844969 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (2319170316686623556904303711126063883092375924862590099922783638362378727114262192591071236286991462835552129384480580501988452538292804817253908274392637071043450917003844969 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G023082P00AtanShifted.lo) = q11EdgeS003G023082P00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G023082P00AtanValue_exact : atanI q11EdgeS003G023082P00AtanArgument = q11EdgeS003G023082P00AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G023082P00AtanArgument q11EdgeS003G023082P00AtanMagnitude q11EdgeS003G023082P00AtanPositive q11EdgeS003G023082P00AtanValue
    q11EdgeS003G023082P00AtanMagnitude_exact q11EdgeS003G023082P00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G023082P00AtanArgument = N3.frac (10738896409799822443119) (1680500573050000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1680500573050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1680500573049999999999 rfl
  have hInt7 : (0 : Int) * 1680500573050000000000 ≤ (10738896409799822443119 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10738896409799822443119 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G023082P00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G023082P00AtanPositive.lo = N3.frac (2319170316685127103147651715193668280568973244285911032559486245813825091821940217657491937646523181811814823743096605984000472691551203512757007570162406329844265970887434903) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1ed0d2c6c7f232a4
  have hBridge10 : q11EdgeS003G023082P00AtanPositive.hi = N3.frac (2319170316686623556904303711126063883092375924862590099922783638362378727114262192591071236286991462835552129384480580501988452538292804817253908274392637071043450917003844969) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8a275f3a6e42e12a
  have hInt11 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt12 : (1556433452531 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) ≤ (2319170316685127103147651715193668280568973244285911032559486245813825091821940217657491937646523181811814823743096605984000472691551203512757007570162406329844265970887434903 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 409862641212653744729290407646314176001037851895715951602490074048708198799633400488839392866956643109996643836506108587930589680147534357771147274911518230328577462766665728 rfl
  have hInt13 : (2319170316685127103147651715193668280568973244285911032559486245813825091821940217657491937646523181811814823743096605984000472691551203512757007570162406329844265970887434903 : Int) * 1099511627776 < ((1556433452531 : Int)+1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1228469358039365261212311035615899199683391492148837975533897255683406766300906214230237288342158387544022141569337706952182647221068104865419780783571169769671422537233334271 rfl
  have hBridge14 : (rdn q11EdgeS003G023082P00AtanPositive.lo) = N3.frac (1556433452531) 1099511627776 := root129_rdn_cert (1556433452531 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt16 : ((1556433452533 : Int)-1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) < (2319170316686623556904303711126063883092375924862590099922783638362378727114262192591071236286991462835552129384480580501988452538292804817253908274392637071043450917003844969 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 416898947828580974375308746074875255502788248815834464302763399019769487613937915927466166963858233230499390144131006740558412743124217189801950540419656579257458715938258943 rfl
  have hInt17 : (2319170316686623556904303711126063883092375924862590099922783638362378727114262192591071236286991462835552129384480580501988452538292804817253908274392637071043450917003844969 : Int) * 1099511627776 ≤ (1556433452533 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1221433051423438031566292697187338120181641095228719462833623930712345477486601698791610514245256797423519395261712808799554824158091422033388977518063031420742541284061741056 rfl
  have hBridge18 : (rup q11EdgeS003G023082P00AtanPositive.hi) = N3.frac (1556433452533) 1099511627776 := root129_rup_cert (1556433452533 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G023082P00AtanValue.lo = N3.frac (1556433452531) (1099511627776) := rfl
  have hBridge20 : q11EdgeS003G023082P00AtanValue.hi = N3.frac (1556433452533) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1556433452531 : Int) * 1099511627776 = (1556433452531 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G023082P00AtanPositive.lo) = q11EdgeS003G023082P00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1556433452533 : Int) * 1099511627776 = (1556433452533 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G023082P00AtanPositive.hi) = q11EdgeS003G023082P00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G023082P00 : EV := ⟨⟨((-13444276223 : Rat) / 274877906944), ((-6722138111 : Rat) / 137438953472)⟩, ⟨((1660743567817 : Rat) / 2199023255552), ((1660743567819 : Rat) / 2199023255552)⟩, ⟨((1556433452531 : Rat) / 1099511627776), ((1556433452533 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS003G023082P00AtU_exact : edge q11EdgeS003G023082P00U q11EdgeS003G023082Y = q11EdgeS003G023082P00 := by
  refine q11Edge082_exact q11EdgeS003G023082P00U q11EdgeS003G023082Y q11EdgeS003G023082P00LogArgument q11EdgeS003G023082P00AtanArgument q11EdgeS003G023082P00LogValue q11EdgeS003G023082P00AtanValue q11EdgeS003G023082P00
    q11EdgeS003G023082P00LogArgument_exact q11EdgeS003G023082P00AtanArgument_exact q11EdgeS003G023082P00LogValue_exact q11EdgeS003G023082P00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G023082P00U = N3.frac (10738896409799822443119) (5107705122938974405000) := rfl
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
  have hInt18 : (0 : Int) * 5107705122938974405000 ≤ (10738896409799822443119 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10738896409799822443119 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G023082P00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1021541024587794881 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1021541024587794880 rfl
  have hInt22 : (0 : Int) * 1021541024587794881 ≤ (336100114610000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 336100114610000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G023082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G023082P00LogValue.lo = N3.frac (1660743567817) (1099511627776) := rfl
  have hBridge25 : q11EdgeS003G023082P00LogValue.hi = N3.frac (1660743567819) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1660743567817 : Int) * (2199023255552 : Int) = (1660743567817 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G023082P00LogValue.lo) = N3.frac (1660743567817) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1660743567819 : Int) * (2199023255552 : Int) = (1660743567819 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G023082P00LogValue.hi) = N3.frac (1660743567819) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G023082P00AtanValue.lo = N3.frac (1556433452531) (1099511627776) := rfl
  have hBridge37 : q11EdgeS003G023082P00AtanValue.hi = N3.frac (1556433452533) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1660743567817 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-538279687735 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G023082P00LogValue.lo) - (1 : Rat)) = N3.frac (-538279687735) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5107705122938974405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2246392469568978378061420429312000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (10738896409799822443119 : Int) * (-538279687735 : Int) * (2246392469568978378061420429312000 : Int) = (-1156105961217112203708108023889093 : Int) * 5107705122938974405000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS003G023082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G023082P00LogValue.lo) - (1 : Rat))) = N3.frac (-1156105961217112203708108023889093) (2246392469568978378061420429312000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1021541024587794881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8774970584253821789302423552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (336100114610000000 : Int) * (1556433452531 : Int) * (8774970584253821789302423552 : Int) = (4086855170144586676389921875 : Int) * 1021541024587794881 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS003G023082Y * q11EdgeS003G023082P00AtanValue.lo) = N3.frac (4086855170144586676389921875) (8774970584253821789302423552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2246392469568978378061420429312000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8774970584253821789302423552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (2246392469568978378061420429312000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-1156105961217112203708108023889093 : Int) * 8774970584253821789302423552 + (4086855170144586676389921875 : Int) * 2246392469568978378061420429312000) * (2246392469568978378061420429312000 : Int) = (-109871037660098014552288023889093 : Int) * 2246392469568978378061420429312000 * 8774970584253821789302423552 := rfl
  have hBridge57 : ((q11EdgeS003G023082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G023082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS003G023082Y * q11EdgeS003G023082P00AtanValue.lo)) = N3.frac (-109871037660098014552288023889093) (2246392469568978378061420429312000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1660743567819 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-538279687733 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G023082P00LogValue.hi) - (1 : Rat)) = N3.frac (-538279687733) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5107705122938974405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (11231962347844891890307102146560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (10738896409799822443119 : Int) * (-538279687733 : Int) * (11231962347844891890307102146560000 : Int) = (-5780529806064083225720940474559227 : Int) * 5107705122938974405000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS003G023082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G023082P00LogValue.hi) - (1 : Rat))) = N3.frac (-5780529806064083225720940474559227) (11231962347844891890307102146560000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1021541024587794881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8774970584253821789302423552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (336100114610000000 : Int) * (1556433452533 : Int) * (8774970584253821789302423552 : Int) = (4086855170149838240680703125 : Int) * 1021541024587794881 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS003G023082Y * q11EdgeS003G023082P00AtanValue.hi) = N3.frac (4086855170149838240680703125) (8774970584253821789302423552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (11231962347844891890307102146560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8774970584253821789302423552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (11231962347844891890307102146560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-5780529806064083225720940474559227 : Int) * 8774970584253821789302423552 + (4086855170149838240680703125 : Int) * 11231962347844891890307102146560000) * (11231962347844891890307102146560000 : Int) = (-549355188272290277649640474559227 : Int) * 11231962347844891890307102146560000 * 8774970584253821789302423552 := rfl
  have hBridge77 : ((q11EdgeS003G023082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G023082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS003G023082Y * q11EdgeS003G023082P00AtanValue.hi)) = N3.frac (-549355188272290277649640474559227) (11231962347844891890307102146560000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2246392469568978378061420429312000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-53777104892 : Int) * 2246392469568978378061420429312000 ≤ (-109871037660098014552288023889093 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1517302082197097034136076872056832 rfl
  have hInt80 : (-109871037660098014552288023889093 : Int) * 1099511627776 < ((-53777104892 : Int)+1) * 2246392469568978378061420429312000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 729090387371881343925343557255167 rfl
  have hBridge81 : (rdn ((q11EdgeS003G023082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G023082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS003G023082Y * q11EdgeS003G023082P00AtanValue.lo))) = N3.frac (-53777104892) 1099511627776 := root129_rdn_cert (-53777104892 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (11231962347844891890307102146560000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-53777104888 : Int)-1) * 11231962347844891890307102146560000 < (-549355188272290277649640474559227 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4896625993775324953405375641550847 rfl
  have hInt84 : (-549355188272290277649640474559227 : Int) * 1099511627776 ≤ (-53777104888 : Int) * 11231962347844891890307102146560000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6335336354069566936901726505009152 rfl
  have hBridge85 : (rup ((q11EdgeS003G023082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G023082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS003G023082Y * q11EdgeS003G023082P00AtanValue.hi))) = N3.frac (-53777104888) 1099511627776 := root129_rup_cert (-53777104888 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G023082P00.g.lo = N3.frac (-13444276223) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-53777104892 : Int) * 274877906944 = (-13444276223 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G023082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G023082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS003G023082Y * q11EdgeS003G023082P00AtanValue.lo))) = q11EdgeS003G023082P00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G023082P00.g.hi = N3.frac (-6722138111) (137438953472) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-53777104888 : Int) * 137438953472 = (-6722138111 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G023082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G023082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS003G023082Y * q11EdgeS003G023082P00AtanValue.hi))) = q11EdgeS003G023082P00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G023082P00.l.lo = N3.frac (1660743567817) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1660743567817 : Int) * 2199023255552 = (1660743567817 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G023082P00LogValue.lo) = q11EdgeS003G023082P00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G023082P00.l.hi = N3.frac (1660743567819) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1660743567819 : Int) * 2199023255552 = (1660743567819 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G023082P00LogValue.hi) = q11EdgeS003G023082P00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G023082P00.a.lo = N3.frac (1556433452531) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1556433452531 : Int) * 1099511627776 = (1556433452531 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS003G023082P00AtanValue.lo = q11EdgeS003G023082P00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G023082P00.a.hi = N3.frac (1556433452533) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1556433452533 : Int) * 1099511627776 = (1556433452533 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS003G023082P00AtanValue.hi = q11EdgeS003G023082P00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G023082P00_exact : edge (q11EdgeS003G023082X - pinnedEdge 0) q11EdgeS003G023082Y = q11EdgeS003G023082P00 := by
  rw [q11EdgeS003G023082P00U_exact]
  exact q11EdgeS003G023082P00AtU_exact

end Li2Lean.P0.Q11Data
end
