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
def q11EdgeS000G000082P02U : Rat := ((381279980875223310149 : Rat) / 200000029413683005000)
def q11EdgeS000G000082P02LogArgument : Rat := ((145374454665869662448404876668172646402201 : Rat) / 40000011765474067164747918625830025000000)
def q11EdgeS000G000082P02AtanArgument : Rat := ((381279980875223310149 : Rat) / 175640710000000000)
theorem q11EdgeS000G000082P02U_exact : q11EdgeS000G000082X - pinnedEdge 2 = q11EdgeS000G000082P02U := by
  have hBridge1 : q11EdgeS000G000082X = N3.frac (481279995582064812649) (200000029413683005000) := rfl
  have hBridge2 : pinnedEdge 2 = N3.frac (16) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200000029413683005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (200000029413683005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((481279995582064812649 : Int) * 32 - (16 : Int) * 200000029413683005000) * (200000029413683005000 : Int) = (381279980875223310149 : Int) * 200000029413683005000 * 32 := rfl
  have hBridge7 : (q11EdgeS000G000082X - pinnedEdge 2) = N3.frac (381279980875223310149) (200000029413683005000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G000082P02U = N3.frac (381279980875223310149) (200000029413683005000) := rfl
  have hInt9 : (200000029413683005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (200000029413683005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (381279980875223310149 : Int) * 200000029413683005000 = (381279980875223310149 : Int) * 200000029413683005000 := rfl
  have hBridge12 : (q11EdgeS000G000082X - pinnedEdge 2) = q11EdgeS000G000082P02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G000082P02LogArgument_exact : q11EdgeS000G000082P02U ^ 2 + q11EdgeS000G000082Y ^ 2 = q11EdgeS000G000082P02LogArgument := by
  have hBridge1 : q11EdgeS000G000082P02U = N3.frac (381279980875223310149) (200000029413683005000) := rfl
  have hInt2 : (200000029413683005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (200000029413683005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (40000011765474067164747918625830025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (381279980875223310149 : Int) * (381279980875223310149 : Int) * (40000011765474067164747918625830025000000 : Int) = (145374423816210653144304876668172646402201 : Int) * 200000029413683005000 * 200000029413683005000 := rfl
  have hBridge6 : (q11EdgeS000G000082P02U * q11EdgeS000G000082P02U) = N3.frac (145374423816210653144304876668172646402201) (40000011765474067164747918625830025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G000082P02U ^ 2) = (q11EdgeS000G000082P02U * q11EdgeS000G000082P02U) := pow_two q11EdgeS000G000082P02U
  have hBridge8 : (q11EdgeS000G000082P02U ^ 2) = N3.frac (145374423816210653144304876668172646402201) (40000011765474067164747918625830025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G000082Y = N3.frac (35128142000000) (40000005882736601) := rfl
  have hInt10 : (40000005882736601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (40000005882736601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1600000470618962686589916745033201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (35128142000000 : Int) * (35128142000000 : Int) * (1600000470618962686589916745033201 : Int) = (1233986360372164000000000000 : Int) * 40000005882736601 * 40000005882736601 := rfl
  have hBridge14 : (q11EdgeS000G000082Y * q11EdgeS000G000082Y) = N3.frac (1233986360372164000000000000) (1600000470618962686589916745033201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS000G000082Y ^ 2) = (q11EdgeS000G000082Y * q11EdgeS000G000082Y) := pow_two q11EdgeS000G000082Y
  have hBridge16 : (q11EdgeS000G000082Y ^ 2) = N3.frac (1233986360372164000000000000) (1600000470618962686589916745033201) := hBridge15.trans hBridge14
  have hInt17 : (40000011765474067164747918625830025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1600000470618962686589916745033201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (40000011765474067164747918625830025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((145374423816210653144304876668172646402201 : Int) * 1600000470618962686589916745033201 + (1233986360372164000000000000 : Int) * 40000011765474067164747918625830025000000) * (40000011765474067164747918625830025000000 : Int) = (145374454665869662448404876668172646402201 : Int) * 40000011765474067164747918625830025000000 * 1600000470618962686589916745033201 := rfl
  have hBridge21 : ((q11EdgeS000G000082P02U ^ 2) + (q11EdgeS000G000082Y ^ 2)) = N3.frac (145374454665869662448404876668172646402201) (40000011765474067164747918625830025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G000082P02LogArgument = N3.frac (145374454665869662448404876668172646402201) (40000011765474067164747918625830025000000) := rfl
  have hInt23 : (40000011765474067164747918625830025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (40000011765474067164747918625830025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (145374454665869662448404876668172646402201 : Int) * 40000011765474067164747918625830025000000 = (145374454665869662448404876668172646402201 : Int) * 40000011765474067164747918625830025000000 := rfl
  have hBridge26 : ((q11EdgeS000G000082P02U ^ 2) + (q11EdgeS000G000082Y ^ 2)) = q11EdgeS000G000082P02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G000082P02AtanArgument_exact : q11EdgeS000G000082P02U / q11EdgeS000G000082Y = q11EdgeS000G000082P02AtanArgument := by
  have hBridge1 : q11EdgeS000G000082P02U = N3.frac (381279980875223310149) (200000029413683005000) := rfl
  have hBridge2 : q11EdgeS000G000082Y = N3.frac (35128142000000) (40000005882736601) := rfl
  have hInt3 : (200000029413683005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (40000005882736601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (175640710000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (35128142000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (381279980875223310149 : Int) * 40000005882736601 * (175640710000000000 : Int) = (381279980875223310149 : Int) * 200000029413683005000 * (35128142000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G000082P02U / q11EdgeS000G000082Y) = N3.frac (381279980875223310149) (175640710000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G000082P02AtanArgument = N3.frac (381279980875223310149) (175640710000000000) := rfl
  have hInt10 : (175640710000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (175640710000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (381279980875223310149 : Int) * 175640710000000000 = (381279980875223310149 : Int) * 175640710000000000 := rfl
  have hBridge13 : (q11EdgeS000G000082P02U / q11EdgeS000G000082Y) = q11EdgeS000G000082P02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G000082P02LogK : Int := 2
def q11EdgeS000G000082P02LogDown : Rat := ((999005351697 : Rat) / 1099511627776)
def q11EdgeS000G000082P02LogUp : Rat := ((499502675849 : Rat) / 549755813888)
def q11EdgeS000G000082P02LogY : Rat := ((-100506276079 : Rat) / 2098516979473)
theorem q11EdgeS000G000082P02LogK_exact : logRed q11EdgeS000G000082P02LogArgument = q11EdgeS000G000082P02LogK := by
  have hBridge1 : q11EdgeS000G000082P02LogArgument = N3.frac (145374454665869662448404876668172646402201) (40000011765474067164747918625830025000000) := rfl
  have hInt2 : (40000011765474067164747918625830025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-9362849991887108095706072410814679562199 : Int) * 145374454665869662448404876668172646402201 + (34027970283343215144447297632198104630526 : Int) * 40000011765474067164747918625830025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G000082P02LogArgument.num = (145374454665869662448404876668172646402201 : Int) ∧ q11EdgeS000G000082P02LogArgument.den = (40000011765474067164747918625830025000000 : Nat) := N3.canonical hInt2 (-9362849991887108095706072410814679562199) (34027970283343215144447297632198104630526) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 136 ≤ 145374454665869662448404876668172646402201 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (145374454665869662448404876668172646402201 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 145374454665869662448404876668172646402201 = 136 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 134 ≤ 40000011765474067164747918625830025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (40000011765474067164747918625830025000000 : Nat) < 2 ^ (134 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 40000011765474067164747918625830025000000 = 134 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (40000011765474067164747918625830025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (160000047061896268658991674503320100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (145374454665869662448404876668172646402201 : Int) * 1 * (160000047061896268658991674503320100000000 : Int) = (145374454665869662448404876668172646402201 : Int) * 40000011765474067164747918625830025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS000G000082P02LogArgument / pow2z (2 : Int)) = N3.frac (145374454665869662448404876668172646402201) (160000047061896268658991674503320100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (160000047061896268658991674503320100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 160000047061896268658991674503320099999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (145374454665869662448404876668172646402201 : Int) * 3 ≤ (4 : Int) * 160000047061896268658991674503320100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 203876824249976087290752068008762460793397 rfl
  have hBridge42 : (q11EdgeS000G000082P02LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (160000047061896268658991674503320100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 160000047061896268658991674503320099999999 rfl
  have hInt45 : (2 : Int) * 160000047061896268658991674503320100000000 ≤ (145374454665869662448404876668172646402201 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 116123269873816450027231280997877739206603 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G000082P02LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (136 : Int) - 134 = 2 := rfl
  have he : (Nat.log2 q11EdgeS000G000082P02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G000082P02LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 145374454665869662448404876668172646402201 : Int) - (Nat.log2 40000011765474067164747918625830025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS000G000082P02LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS000G000082P02LogDown_exact : rdn (q11EdgeS000G000082P02LogArgument / pow2z q11EdgeS000G000082P02LogK) = q11EdgeS000G000082P02LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G000082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G000082P02LogK]
  have hBridge8 : pow2z q11EdgeS000G000082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G000082P02LogArgument = N3.frac (145374454665869662448404876668172646402201) (40000011765474067164747918625830025000000) := rfl
  have hInt10 : (40000011765474067164747918625830025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (160000047061896268658991674503320100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (145374454665869662448404876668172646402201 : Int) * 1 * (160000047061896268658991674503320100000000 : Int) = (145374454665869662448404876668172646402201 : Int) * 40000011765474067164747918625830025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G000082P02LogArgument / pow2z q11EdgeS000G000082P02LogK) = N3.frac (145374454665869662448404876668172646402201) (160000047061896268658991674503320100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (160000047061896268658991674503320100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (999005351697 : Int) * 160000047061896268658991674503320100000000 ≤ (145374454665869662448404876668172646402201 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 112437349893331211534785562412481799134976 rfl
  have hInt18 : (145374454665869662448404876668172646402201 : Int) * 1099511627776 < ((999005351697 : Int)+1) * 160000047061896268658991674503320100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 47562697168565057124206112090838300865023 rfl
  have hBridge19 : (rdn (q11EdgeS000G000082P02LogArgument / pow2z q11EdgeS000G000082P02LogK)) = N3.frac (999005351697) 1099511627776 := root129_rdn_cert (999005351697 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G000082P02LogDown = N3.frac (999005351697) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (999005351697 : Int) * 1099511627776 = (999005351697 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G000082P02LogArgument / pow2z q11EdgeS000G000082P02LogK)) = q11EdgeS000G000082P02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G000082P02LogUp_exact : rup (q11EdgeS000G000082P02LogArgument / pow2z q11EdgeS000G000082P02LogK) = q11EdgeS000G000082P02LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G000082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G000082P02LogK]
  have hBridge8 : pow2z q11EdgeS000G000082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G000082P02LogArgument = N3.frac (145374454665869662448404876668172646402201) (40000011765474067164747918625830025000000) := rfl
  have hInt10 : (40000011765474067164747918625830025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (160000047061896268658991674503320100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (145374454665869662448404876668172646402201 : Int) * 1 * (160000047061896268658991674503320100000000 : Int) = (145374454665869662448404876668172646402201 : Int) * 40000011765474067164747918625830025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G000082P02LogArgument / pow2z q11EdgeS000G000082P02LogK) = N3.frac (145374454665869662448404876668172646402201) (160000047061896268658991674503320100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (160000047061896268658991674503320100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((999005351698 : Int)-1) * 160000047061896268658991674503320100000000 < (145374454665869662448404876668172646402201 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 112437349893331211534785562412481799134975 rfl
  have hInt18 : (145374454665869662448404876668172646402201 : Int) * 1099511627776 ≤ (999005351698 : Int) * 160000047061896268658991674503320100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 47562697168565057124206112090838300865024 rfl
  have hBridge19 : (rup (q11EdgeS000G000082P02LogArgument / pow2z q11EdgeS000G000082P02LogK)) = N3.frac (999005351698) 1099511627776 := root129_rup_cert (999005351698 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G000082P02LogUp = N3.frac (499502675849) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (999005351698 : Int) * 549755813888 = (499502675849 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G000082P02LogArgument / pow2z q11EdgeS000G000082P02LogK)) = q11EdgeS000G000082P02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G000082P02LogY_exact : logCoordinate q11EdgeS000G000082P02LogDown = q11EdgeS000G000082P02LogY := by
  have hBridge1 : q11EdgeS000G000082P02LogDown = N3.frac (999005351697) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((999005351697 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-100506276079 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS000G000082P02LogDown - (1 : Rat)) = N3.frac (-100506276079) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((999005351697 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2098516979473 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS000G000082P02LogDown + (1 : Rat)) = N3.frac (2098516979473) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2098516979473 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2098516979473 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-100506276079 : Int) * 1099511627776 * (2098516979473 : Int) = (-100506276079 : Int) * 1099511627776 * (2098516979473 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G000082P02LogDown - (1 : Rat)) / (q11EdgeS000G000082P02LogDown + (1 : Rat))) = N3.frac (-100506276079) (2098516979473) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G000082P02LogDown = ((q11EdgeS000G000082P02LogDown - (1 : Rat)) / (q11EdgeS000G000082P02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G000082P02LogDown = N3.frac (-100506276079) (2098516979473) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G000082P02LogY = N3.frac (-100506276079) (2098516979473) := rfl
  have hInt23 : (2098516979473 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2098516979473 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-100506276079 : Int) * 2098516979473 = (-100506276079 : Int) * 2098516979473 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G000082P02LogDown = q11EdgeS000G000082P02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G000082P02LogH0 : Rat := ((522116989834964783405773933248969350061120205272222389393205860087555346546758634031738215936481093027458307908477914918091332 : Rat) / 521717529326228055353999669524105044942537002403518667801480567017074183526811749189059683813699211025025443924839433839089435)
def q11EdgeS000G000082P02LogH1 : Rat := ((39544627306541205928503044728831421442622083923410097130757064693841987209209190169106787758211287817 : Rat) / 118470563431552838310578503458127030961610053612972067599948464952077005155514133721718603765095971515)
def q11EdgeS000G000082P02LogH2 : Rat := ((5389242575735464750825639724839267266296338439472566461283167743716605017632 : Rat) / 26902056401891336641344922924825229376911696483028882657821339851812710419035)
def q11EdgeS000G000082P02LogH3 : Rat := ((174850968191464725888594731417866527298366664557165 : Rat) / 1221772932765154100716248453329423453062692674358783)
def q11EdgeS000G000082P02LogH4 : Rat := ((4412038386207521095042108 : Rat) / 39633961618228351530219561)
def q11EdgeS000G000082P02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G000082P02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G000082P02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G000082P02LogP1 : Rat := ((10101511531268167614241 : Rat) / 4403773513136483503357729)
def q11EdgeS000G000082P02LogP2 : Rat := ((102040535216343760456064356495269709786006081 : Rat) / 19393221155002446043115054814752753223217344037441)
def q11EdgeS000G000082P02LogP3 : Rat := ((1030763643144672042791677565047490896940057359932765712389688199521 : Rat) / 85403353656797894099507691824841998021941893596917087802607428100992731489)
def q11EdgeS000G000082P02LogP4 : Rat := ((10412270827237891168501924550687047892046431760857830617824727718212359636006417368978561 : Rat) / 376097026766834407335169852248022320513047789247530373333169730006593667160362329275297154809828481)
def q11EdgeS000G000082P02LogP5 : Rat := ((105179673828030700345316803598870373086631005130339410162107594266822409851126220051722543740091575906447287201 : Rat) / 1656246124845168429695237046108269983944561912392122754925335133387537090561307140282729154964124479444525218809014075679649)
def q11EdgeS000G000082P02LogP6 : Rat := ((1062473688028876812757332914024959354387312190979503121554371393618727608455241280418729506421417731192195175998264140749918704629441 : Rat) / 7293732815828094230257218755812511517202673668126829538674941364616699727169355217628683674617988975268647077610467174064322030361332397609252157121)
theorem q11EdgeS000G000082P02LogH6_exact : hsum (q11EdgeS000G000082P02LogY ^ 2) 6 0 = q11EdgeS000G000082P02LogH6 := by
  have hBridge1 : q11EdgeS000G000082P02LogY = N3.frac (-100506276079) (2098516979473) := rfl
  have hInt2 : (2098516979473 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2098516979473 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4403773513136483503357729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-100506276079 : Int) * (-100506276079 : Int) * (4403773513136483503357729 : Int) = (10101511531268167614241 : Int) * 2098516979473 * 2098516979473 := rfl
  have hBridge6 : (q11EdgeS000G000082P02LogY * q11EdgeS000G000082P02LogY) = N3.frac (10101511531268167614241) (4403773513136483503357729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G000082P02LogY ^ 2) = (q11EdgeS000G000082P02LogY * q11EdgeS000G000082P02LogY) := pow_two q11EdgeS000G000082P02LogY
  have hBridge8 : (q11EdgeS000G000082P02LogY ^ 2) = N3.frac (10101511531268167614241) (4403773513136483503357729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G000082P02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G000082P02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G000082P02LogH5_exact : hsum (q11EdgeS000G000082P02LogY ^ 2) 5 1 = q11EdgeS000G000082P02LogH5 := by
  have hBridge1 : q11EdgeS000G000082P02LogY = N3.frac (-100506276079) (2098516979473) := rfl
  have hInt2 : (2098516979473 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2098516979473 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4403773513136483503357729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-100506276079 : Int) * (-100506276079 : Int) * (4403773513136483503357729 : Int) = (10101511531268167614241 : Int) * 2098516979473 * 2098516979473 := rfl
  have hBridge6 : (q11EdgeS000G000082P02LogY * q11EdgeS000G000082P02LogY) = N3.frac (10101511531268167614241) (4403773513136483503357729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G000082P02LogY ^ 2) = (q11EdgeS000G000082P02LogY * q11EdgeS000G000082P02LogY) := pow_two q11EdgeS000G000082P02LogY
  have hBridge8 : (q11EdgeS000G000082P02LogY ^ 2) = N3.frac (10101511531268167614241) (4403773513136483503357729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G000082P02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G000082P02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4403773513136483503357729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10101511531268167614241 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4403773513136483503357729 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G000082P02LogY ^ 2) * q11EdgeS000G000082P02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G000082P02LogY ^ 2) * q11EdgeS000G000082P02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G000082P02LogY ^ 2) * q11EdgeS000G000082P02LogH6)) = q11EdgeS000G000082P02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G000082P02LogY ^ 2) 5 0 q11EdgeS000G000082P02LogH6 q11EdgeS000G000082P02LogH5 q11EdgeS000G000082P02LogH6_exact hBridge32
theorem q11EdgeS000G000082P02LogH4_exact : hsum (q11EdgeS000G000082P02LogY ^ 2) 4 2 = q11EdgeS000G000082P02LogH4 := by
  have hBridge1 : q11EdgeS000G000082P02LogY = N3.frac (-100506276079) (2098516979473) := rfl
  have hInt2 : (2098516979473 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2098516979473 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4403773513136483503357729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-100506276079 : Int) * (-100506276079 : Int) * (4403773513136483503357729 : Int) = (10101511531268167614241 : Int) * 2098516979473 * 2098516979473 := rfl
  have hBridge6 : (q11EdgeS000G000082P02LogY * q11EdgeS000G000082P02LogY) = N3.frac (10101511531268167614241) (4403773513136483503357729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G000082P02LogY ^ 2) = (q11EdgeS000G000082P02LogY * q11EdgeS000G000082P02LogY) := pow_two q11EdgeS000G000082P02LogY
  have hBridge8 : (q11EdgeS000G000082P02LogY ^ 2) = N3.frac (10101511531268167614241) (4403773513136483503357729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G000082P02LogH4 = N3.frac (4412038386207521095042108) (39633961618228351530219561) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G000082P02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4403773513136483503357729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4403773513136483503357729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10101511531268167614241 : Int) * (1 : Int) * (4403773513136483503357729 : Int) = (918319230115287964931 : Int) * 4403773513136483503357729 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G000082P02LogY ^ 2) * q11EdgeS000G000082P02LogH5) = N3.frac (918319230115287964931) (4403773513136483503357729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4403773513136483503357729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (39633961618228351530219561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4403773513136483503357729 + (918319230115287964931 : Int) * 9) * (39633961618228351530219561 : Int) = (4412038386207521095042108 : Int) * 9 * 4403773513136483503357729 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G000082P02LogY ^ 2) * q11EdgeS000G000082P02LogH5)) = N3.frac (4412038386207521095042108) (39633961618228351530219561) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (39633961618228351530219561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (39633961618228351530219561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4412038386207521095042108 : Int) * 39633961618228351530219561 = (4412038386207521095042108 : Int) * 39633961618228351530219561 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G000082P02LogY ^ 2) * q11EdgeS000G000082P02LogH5)) = q11EdgeS000G000082P02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G000082P02LogY ^ 2) 4 1 q11EdgeS000G000082P02LogH5 q11EdgeS000G000082P02LogH4 q11EdgeS000G000082P02LogH5_exact hBridge32
theorem q11EdgeS000G000082P02LogH3_exact : hsum (q11EdgeS000G000082P02LogY ^ 2) 3 3 = q11EdgeS000G000082P02LogH3 := by
  have hBridge1 : q11EdgeS000G000082P02LogY = N3.frac (-100506276079) (2098516979473) := rfl
  have hInt2 : (2098516979473 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2098516979473 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4403773513136483503357729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-100506276079 : Int) * (-100506276079 : Int) * (4403773513136483503357729 : Int) = (10101511531268167614241 : Int) * 2098516979473 * 2098516979473 := rfl
  have hBridge6 : (q11EdgeS000G000082P02LogY * q11EdgeS000G000082P02LogY) = N3.frac (10101511531268167614241) (4403773513136483503357729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G000082P02LogY ^ 2) = (q11EdgeS000G000082P02LogY * q11EdgeS000G000082P02LogY) := pow_two q11EdgeS000G000082P02LogY
  have hBridge8 : (q11EdgeS000G000082P02LogY ^ 2) = N3.frac (10101511531268167614241) (4403773513136483503357729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G000082P02LogH3 = N3.frac (174850968191464725888594731417866527298366664557165) (1221772932765154100716248453329423453062692674358783) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G000082P02LogH4 = N3.frac (4412038386207521095042108) (39633961618228351530219561) := rfl
  have hInt19 : (4403773513136483503357729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (39633961618228351530219561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (174538990395022014388035493332774779008956096336969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10101511531268167614241 : Int) * (4412038386207521095042108 : Int) * (174538990395022014388035493332774779008956096336969 : Int) = (44568256634673071508462583584535469915795460028 : Int) * 4403773513136483503357729 * 39633961618228351530219561 := rfl
  have hBridge23 : ((q11EdgeS000G000082P02LogY ^ 2) * q11EdgeS000G000082P02LogH4) = N3.frac (44568256634673071508462583584535469915795460028) (174538990395022014388035493332774779008956096336969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (174538990395022014388035493332774779008956096336969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1221772932765154100716248453329423453062692674358783 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 174538990395022014388035493332774779008956096336969 + (44568256634673071508462583584535469915795460028 : Int) * 7) * (1221772932765154100716248453329423453062692674358783 : Int) = (174850968191464725888594731417866527298366664557165 : Int) * 7 * 174538990395022014388035493332774779008956096336969 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G000082P02LogY ^ 2) * q11EdgeS000G000082P02LogH4)) = N3.frac (174850968191464725888594731417866527298366664557165) (1221772932765154100716248453329423453062692674358783) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1221772932765154100716248453329423453062692674358783 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1221772932765154100716248453329423453062692674358783 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (174850968191464725888594731417866527298366664557165 : Int) * 1221772932765154100716248453329423453062692674358783 = (174850968191464725888594731417866527298366664557165 : Int) * 1221772932765154100716248453329423453062692674358783 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G000082P02LogY ^ 2) * q11EdgeS000G000082P02LogH4)) = q11EdgeS000G000082P02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G000082P02LogY ^ 2) 3 2 q11EdgeS000G000082P02LogH4 q11EdgeS000G000082P02LogH3 q11EdgeS000G000082P02LogH4_exact hBridge32
theorem q11EdgeS000G000082P02LogH2_exact : hsum (q11EdgeS000G000082P02LogY ^ 2) 2 4 = q11EdgeS000G000082P02LogH2 := by
  have hBridge1 : q11EdgeS000G000082P02LogY = N3.frac (-100506276079) (2098516979473) := rfl
  have hInt2 : (2098516979473 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2098516979473 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4403773513136483503357729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-100506276079 : Int) * (-100506276079 : Int) * (4403773513136483503357729 : Int) = (10101511531268167614241 : Int) * 2098516979473 * 2098516979473 := rfl
  have hBridge6 : (q11EdgeS000G000082P02LogY * q11EdgeS000G000082P02LogY) = N3.frac (10101511531268167614241) (4403773513136483503357729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G000082P02LogY ^ 2) = (q11EdgeS000G000082P02LogY * q11EdgeS000G000082P02LogY) := pow_two q11EdgeS000G000082P02LogY
  have hBridge8 : (q11EdgeS000G000082P02LogY ^ 2) = N3.frac (10101511531268167614241) (4403773513136483503357729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G000082P02LogH2 = N3.frac (5389242575735464750825639724839267266296338439472566461283167743716605017632) (26902056401891336641344922924825229376911696483028882657821339851812710419035) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G000082P02LogH3 = N3.frac (174850968191464725888594731417866527298366664557165) (1221772932765154100716248453329423453062692674358783) := rfl
  have hInt19 : (4403773513136483503357729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1221772932765154100716248453329423453062692674358783 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5380411280378267328268984584965045875382339296605776531564267970362542083807 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10101511531268167614241 : Int) * (174850968191464725888594731417866527298366664557165 : Int) * (5380411280378267328268984584965045875382339296605776531564267970362542083807 : Int) = (1766259071439484511331027974844278182799828573357985943779954670812586765 : Int) * 4403773513136483503357729 * 1221772932765154100716248453329423453062692674358783 := rfl
  have hBridge23 : ((q11EdgeS000G000082P02LogY ^ 2) * q11EdgeS000G000082P02LogH3) = N3.frac (1766259071439484511331027974844278182799828573357985943779954670812586765) (5380411280378267328268984584965045875382339296605776531564267970362542083807) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5380411280378267328268984584965045875382339296605776531564267970362542083807 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (26902056401891336641344922924825229376911696483028882657821339851812710419035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 5380411280378267328268984584965045875382339296605776531564267970362542083807 + (1766259071439484511331027974844278182799828573357985943779954670812586765 : Int) * 5) * (26902056401891336641344922924825229376911696483028882657821339851812710419035 : Int) = (5389242575735464750825639724839267266296338439472566461283167743716605017632 : Int) * 5 * 5380411280378267328268984584965045875382339296605776531564267970362542083807 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G000082P02LogY ^ 2) * q11EdgeS000G000082P02LogH3)) = N3.frac (5389242575735464750825639724839267266296338439472566461283167743716605017632) (26902056401891336641344922924825229376911696483028882657821339851812710419035) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (26902056401891336641344922924825229376911696483028882657821339851812710419035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (26902056401891336641344922924825229376911696483028882657821339851812710419035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5389242575735464750825639724839267266296338439472566461283167743716605017632 : Int) * 26902056401891336641344922924825229376911696483028882657821339851812710419035 = (5389242575735464750825639724839267266296338439472566461283167743716605017632 : Int) * 26902056401891336641344922924825229376911696483028882657821339851812710419035 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G000082P02LogY ^ 2) * q11EdgeS000G000082P02LogH3)) = q11EdgeS000G000082P02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G000082P02LogY ^ 2) 2 3 q11EdgeS000G000082P02LogH3 q11EdgeS000G000082P02LogH2 q11EdgeS000G000082P02LogH3_exact hBridge32
theorem q11EdgeS000G000082P02LogH1_exact : hsum (q11EdgeS000G000082P02LogY ^ 2) 1 5 = q11EdgeS000G000082P02LogH1 := by
  have hBridge1 : q11EdgeS000G000082P02LogY = N3.frac (-100506276079) (2098516979473) := rfl
  have hInt2 : (2098516979473 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2098516979473 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4403773513136483503357729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-100506276079 : Int) * (-100506276079 : Int) * (4403773513136483503357729 : Int) = (10101511531268167614241 : Int) * 2098516979473 * 2098516979473 := rfl
  have hBridge6 : (q11EdgeS000G000082P02LogY * q11EdgeS000G000082P02LogY) = N3.frac (10101511531268167614241) (4403773513136483503357729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G000082P02LogY ^ 2) = (q11EdgeS000G000082P02LogY * q11EdgeS000G000082P02LogY) := pow_two q11EdgeS000G000082P02LogY
  have hBridge8 : (q11EdgeS000G000082P02LogY ^ 2) = N3.frac (10101511531268167614241) (4403773513136483503357729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G000082P02LogH1 = N3.frac (39544627306541205928503044728831421442622083923410097130757064693841987209209190169106787758211287817) (118470563431552838310578503458127030961610053612972067599948464952077005155514133721718603765095971515) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G000082P02LogH2 = N3.frac (5389242575735464750825639724839267266296338439472566461283167743716605017632) (26902056401891336641344922924825229376911696483028882657821339851812710419035) := rfl
  have hInt19 : (4403773513136483503357729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (26902056401891336641344922924825229376911696483028882657821339851812710419035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (118470563431552838310578503458127030961610053612972067599948464952077005155514133721718603765095971515 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10101511531268167614241 : Int) * (5389242575735464750825639724839267266296338439472566461283167743716605017632 : Int) * (118470563431552838310578503458127030961610053612972067599948464952077005155514133721718603765095971515 : Int) = (54439496023593158310210242789077788752066052419407930774243043149652157371145595200586503179297312 : Int) * 4403773513136483503357729 * 26902056401891336641344922924825229376911696483028882657821339851812710419035 := rfl
  have hBridge23 : ((q11EdgeS000G000082P02LogY ^ 2) * q11EdgeS000G000082P02LogH2) = N3.frac (54439496023593158310210242789077788752066052419407930774243043149652157371145595200586503179297312) (118470563431552838310578503458127030961610053612972067599948464952077005155514133721718603765095971515) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (118470563431552838310578503458127030961610053612972067599948464952077005155514133721718603765095971515 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (118470563431552838310578503458127030961610053612972067599948464952077005155514133721718603765095971515 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 118470563431552838310578503458127030961610053612972067599948464952077005155514133721718603765095971515 + (54439496023593158310210242789077788752066052419407930774243043149652157371145595200586503179297312 : Int) * 3) * (118470563431552838310578503458127030961610053612972067599948464952077005155514133721718603765095971515 : Int) = (39544627306541205928503044728831421442622083923410097130757064693841987209209190169106787758211287817 : Int) * 3 * 118470563431552838310578503458127030961610053612972067599948464952077005155514133721718603765095971515 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G000082P02LogY ^ 2) * q11EdgeS000G000082P02LogH2)) = N3.frac (39544627306541205928503044728831421442622083923410097130757064693841987209209190169106787758211287817) (118470563431552838310578503458127030961610053612972067599948464952077005155514133721718603765095971515) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (118470563431552838310578503458127030961610053612972067599948464952077005155514133721718603765095971515 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (118470563431552838310578503458127030961610053612972067599948464952077005155514133721718603765095971515 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (39544627306541205928503044728831421442622083923410097130757064693841987209209190169106787758211287817 : Int) * 118470563431552838310578503458127030961610053612972067599948464952077005155514133721718603765095971515 = (39544627306541205928503044728831421442622083923410097130757064693841987209209190169106787758211287817 : Int) * 118470563431552838310578503458127030961610053612972067599948464952077005155514133721718603765095971515 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G000082P02LogY ^ 2) * q11EdgeS000G000082P02LogH2)) = q11EdgeS000G000082P02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G000082P02LogY ^ 2) 1 4 q11EdgeS000G000082P02LogH2 q11EdgeS000G000082P02LogH1 q11EdgeS000G000082P02LogH2_exact hBridge32
theorem q11EdgeS000G000082P02LogH0_exact : hsum (q11EdgeS000G000082P02LogY ^ 2) 0 6 = q11EdgeS000G000082P02LogH0 := by
  have hBridge1 : q11EdgeS000G000082P02LogY = N3.frac (-100506276079) (2098516979473) := rfl
  have hInt2 : (2098516979473 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2098516979473 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4403773513136483503357729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-100506276079 : Int) * (-100506276079 : Int) * (4403773513136483503357729 : Int) = (10101511531268167614241 : Int) * 2098516979473 * 2098516979473 := rfl
  have hBridge6 : (q11EdgeS000G000082P02LogY * q11EdgeS000G000082P02LogY) = N3.frac (10101511531268167614241) (4403773513136483503357729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G000082P02LogY ^ 2) = (q11EdgeS000G000082P02LogY * q11EdgeS000G000082P02LogY) := pow_two q11EdgeS000G000082P02LogY
  have hBridge8 : (q11EdgeS000G000082P02LogY ^ 2) = N3.frac (10101511531268167614241) (4403773513136483503357729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G000082P02LogH0 = N3.frac (522116989834964783405773933248969350061120205272222389393205860087555346546758634031738215936481093027458307908477914918091332) (521717529326228055353999669524105044942537002403518667801480567017074183526811749189059683813699211025025443924839433839089435) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G000082P02LogH1 = N3.frac (39544627306541205928503044728831421442622083923410097130757064693841987209209190169106787758211287817) (118470563431552838310578503458127030961610053612972067599948464952077005155514133721718603765095971515) := rfl
  have hInt19 : (4403773513136483503357729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (118470563431552838310578503458127030961610053612972067599948464952077005155514133721718603765095971515 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (521717529326228055353999669524105044942537002403518667801480567017074183526811749189059683813699211025025443924839433839089435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10101511531268167614241 : Int) * (39544627306541205928503044728831421442622083923410097130757064693841987209209190169106787758211287817 : Int) * (521717529326228055353999669524105044942537002403518667801480567017074183526811749189059683813699211025025443924839433839089435 : Int) = (399460508736728051774263724864305118583202868703721591725293070481163019946884842678532122781882002432863983638481079001897 : Int) * 4403773513136483503357729 * 118470563431552838310578503458127030961610053612972067599948464952077005155514133721718603765095971515 := rfl
  have hBridge23 : ((q11EdgeS000G000082P02LogY ^ 2) * q11EdgeS000G000082P02LogH1) = N3.frac (399460508736728051774263724864305118583202868703721591725293070481163019946884842678532122781882002432863983638481079001897) (521717529326228055353999669524105044942537002403518667801480567017074183526811749189059683813699211025025443924839433839089435) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (521717529326228055353999669524105044942537002403518667801480567017074183526811749189059683813699211025025443924839433839089435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (521717529326228055353999669524105044942537002403518667801480567017074183526811749189059683813699211025025443924839433839089435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 521717529326228055353999669524105044942537002403518667801480567017074183526811749189059683813699211025025443924839433839089435 + (399460508736728051774263724864305118583202868703721591725293070481163019946884842678532122781882002432863983638481079001897 : Int) * 1) * (521717529326228055353999669524105044942537002403518667801480567017074183526811749189059683813699211025025443924839433839089435 : Int) = (522116989834964783405773933248969350061120205272222389393205860087555346546758634031738215936481093027458307908477914918091332 : Int) * 1 * 521717529326228055353999669524105044942537002403518667801480567017074183526811749189059683813699211025025443924839433839089435 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G000082P02LogY ^ 2) * q11EdgeS000G000082P02LogH1)) = N3.frac (522116989834964783405773933248969350061120205272222389393205860087555346546758634031738215936481093027458307908477914918091332) (521717529326228055353999669524105044942537002403518667801480567017074183526811749189059683813699211025025443924839433839089435) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (521717529326228055353999669524105044942537002403518667801480567017074183526811749189059683813699211025025443924839433839089435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (521717529326228055353999669524105044942537002403518667801480567017074183526811749189059683813699211025025443924839433839089435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (522116989834964783405773933248969350061120205272222389393205860087555346546758634031738215936481093027458307908477914918091332 : Int) * 521717529326228055353999669524105044942537002403518667801480567017074183526811749189059683813699211025025443924839433839089435 = (522116989834964783405773933248969350061120205272222389393205860087555346546758634031738215936481093027458307908477914918091332 : Int) * 521717529326228055353999669524105044942537002403518667801480567017074183526811749189059683813699211025025443924839433839089435 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G000082P02LogY ^ 2) * q11EdgeS000G000082P02LogH1)) = q11EdgeS000G000082P02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G000082P02LogY ^ 2) 0 5 q11EdgeS000G000082P02LogH1 q11EdgeS000G000082P02LogH0 q11EdgeS000G000082P02LogH1_exact hBridge32
theorem q11EdgeS000G000082P02LogP0_exact : (q11EdgeS000G000082P02LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G000082P02LogP0 := by
  have hBridge1 : q11EdgeS000G000082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G000082P02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G000082P02LogP1_exact : (q11EdgeS000G000082P02LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G000082P02LogP1 := by
  have hBridge1 : q11EdgeS000G000082P02LogP1 = N3.frac (10101511531268167614241) (4403773513136483503357729) := rfl
  have hBridge2 : q11EdgeS000G000082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G000082P02LogY = N3.frac (-100506276079) (2098516979473) := rfl
  have hInt4 : (2098516979473 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2098516979473 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4403773513136483503357729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-100506276079 : Int) * (-100506276079 : Int) * (4403773513136483503357729 : Int) = (10101511531268167614241 : Int) * 2098516979473 * 2098516979473 := rfl
  have hBridge8 : (q11EdgeS000G000082P02LogY * q11EdgeS000G000082P02LogY) = N3.frac (10101511531268167614241) (4403773513136483503357729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G000082P02LogY ^ 2) = (q11EdgeS000G000082P02LogY * q11EdgeS000G000082P02LogY) := pow_two q11EdgeS000G000082P02LogY
  have hBridge10 : (q11EdgeS000G000082P02LogY ^ 2) = N3.frac (10101511531268167614241) (4403773513136483503357729) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4403773513136483503357729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4403773513136483503357729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (10101511531268167614241 : Int) * (4403773513136483503357729 : Int) = (10101511531268167614241 : Int) * 1 * 4403773513136483503357729 := rfl
  have hBridge15 : (q11EdgeS000G000082P02LogP0 * (q11EdgeS000G000082P02LogY ^ 2)) = N3.frac (10101511531268167614241) (4403773513136483503357729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4403773513136483503357729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4403773513136483503357729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (10101511531268167614241 : Int) * 4403773513136483503357729 = (10101511531268167614241 : Int) * 4403773513136483503357729 := rfl
  have hBridge19 : (q11EdgeS000G000082P02LogP0 * (q11EdgeS000G000082P02LogY ^ 2)) = q11EdgeS000G000082P02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G000082P02LogY ^ 2) 0 q11EdgeS000G000082P02LogP0 q11EdgeS000G000082P02LogP1 q11EdgeS000G000082P02LogP0_exact hBridge19
theorem q11EdgeS000G000082P02LogP2_exact : (q11EdgeS000G000082P02LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G000082P02LogP2 := by
  have hBridge1 : q11EdgeS000G000082P02LogP2 = N3.frac (102040535216343760456064356495269709786006081) (19393221155002446043115054814752753223217344037441) := rfl
  have hBridge2 : q11EdgeS000G000082P02LogP1 = N3.frac (10101511531268167614241) (4403773513136483503357729) := rfl
  have hBridge3 : q11EdgeS000G000082P02LogY = N3.frac (-100506276079) (2098516979473) := rfl
  have hInt4 : (2098516979473 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2098516979473 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4403773513136483503357729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-100506276079 : Int) * (-100506276079 : Int) * (4403773513136483503357729 : Int) = (10101511531268167614241 : Int) * 2098516979473 * 2098516979473 := rfl
  have hBridge8 : (q11EdgeS000G000082P02LogY * q11EdgeS000G000082P02LogY) = N3.frac (10101511531268167614241) (4403773513136483503357729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G000082P02LogY ^ 2) = (q11EdgeS000G000082P02LogY * q11EdgeS000G000082P02LogY) := pow_two q11EdgeS000G000082P02LogY
  have hBridge10 : (q11EdgeS000G000082P02LogY ^ 2) = N3.frac (10101511531268167614241) (4403773513136483503357729) := hBridge9.trans hBridge8
  have hInt11 : (4403773513136483503357729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4403773513136483503357729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (19393221155002446043115054814752753223217344037441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (10101511531268167614241 : Int) * (10101511531268167614241 : Int) * (19393221155002446043115054814752753223217344037441 : Int) = (102040535216343760456064356495269709786006081 : Int) * 4403773513136483503357729 * 4403773513136483503357729 := rfl
  have hBridge15 : (q11EdgeS000G000082P02LogP1 * (q11EdgeS000G000082P02LogY ^ 2)) = N3.frac (102040535216343760456064356495269709786006081) (19393221155002446043115054814752753223217344037441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (19393221155002446043115054814752753223217344037441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (19393221155002446043115054814752753223217344037441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (102040535216343760456064356495269709786006081 : Int) * 19393221155002446043115054814752753223217344037441 = (102040535216343760456064356495269709786006081 : Int) * 19393221155002446043115054814752753223217344037441 := rfl
  have hBridge19 : (q11EdgeS000G000082P02LogP1 * (q11EdgeS000G000082P02LogY ^ 2)) = q11EdgeS000G000082P02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G000082P02LogY ^ 2) 1 q11EdgeS000G000082P02LogP1 q11EdgeS000G000082P02LogP2 q11EdgeS000G000082P02LogP1_exact hBridge19
theorem q11EdgeS000G000082P02LogP3_exact : (q11EdgeS000G000082P02LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G000082P02LogP3 := by
  have hBridge1 : q11EdgeS000G000082P02LogP3 = N3.frac (1030763643144672042791677565047490896940057359932765712389688199521) (85403353656797894099507691824841998021941893596917087802607428100992731489) := rfl
  have hBridge2 : q11EdgeS000G000082P02LogP2 = N3.frac (102040535216343760456064356495269709786006081) (19393221155002446043115054814752753223217344037441) := rfl
  have hBridge3 : q11EdgeS000G000082P02LogY = N3.frac (-100506276079) (2098516979473) := rfl
  have hInt4 : (2098516979473 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2098516979473 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4403773513136483503357729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-100506276079 : Int) * (-100506276079 : Int) * (4403773513136483503357729 : Int) = (10101511531268167614241 : Int) * 2098516979473 * 2098516979473 := rfl
  have hBridge8 : (q11EdgeS000G000082P02LogY * q11EdgeS000G000082P02LogY) = N3.frac (10101511531268167614241) (4403773513136483503357729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G000082P02LogY ^ 2) = (q11EdgeS000G000082P02LogY * q11EdgeS000G000082P02LogY) := pow_two q11EdgeS000G000082P02LogY
  have hBridge10 : (q11EdgeS000G000082P02LogY ^ 2) = N3.frac (10101511531268167614241) (4403773513136483503357729) := hBridge9.trans hBridge8
  have hInt11 : (19393221155002446043115054814752753223217344037441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4403773513136483503357729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (85403353656797894099507691824841998021941893596917087802607428100992731489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (102040535216343760456064356495269709786006081 : Int) * (10101511531268167614241 : Int) * (85403353656797894099507691824841998021941893596917087802607428100992731489 : Int) = (1030763643144672042791677565047490896940057359932765712389688199521 : Int) * 19393221155002446043115054814752753223217344037441 * 4403773513136483503357729 := rfl
  have hBridge15 : (q11EdgeS000G000082P02LogP2 * (q11EdgeS000G000082P02LogY ^ 2)) = N3.frac (1030763643144672042791677565047490896940057359932765712389688199521) (85403353656797894099507691824841998021941893596917087802607428100992731489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (85403353656797894099507691824841998021941893596917087802607428100992731489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (85403353656797894099507691824841998021941893596917087802607428100992731489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1030763643144672042791677565047490896940057359932765712389688199521 : Int) * 85403353656797894099507691824841998021941893596917087802607428100992731489 = (1030763643144672042791677565047490896940057359932765712389688199521 : Int) * 85403353656797894099507691824841998021941893596917087802607428100992731489 := rfl
  have hBridge19 : (q11EdgeS000G000082P02LogP2 * (q11EdgeS000G000082P02LogY ^ 2)) = q11EdgeS000G000082P02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G000082P02LogY ^ 2) 2 q11EdgeS000G000082P02LogP2 q11EdgeS000G000082P02LogP3 q11EdgeS000G000082P02LogP2_exact hBridge19
theorem q11EdgeS000G000082P02LogP4_exact : (q11EdgeS000G000082P02LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G000082P02LogP4 := by
  have hBridge1 : q11EdgeS000G000082P02LogP4 = N3.frac (10412270827237891168501924550687047892046431760857830617824727718212359636006417368978561) (376097026766834407335169852248022320513047789247530373333169730006593667160362329275297154809828481) := rfl
  have hBridge2 : q11EdgeS000G000082P02LogP3 = N3.frac (1030763643144672042791677565047490896940057359932765712389688199521) (85403353656797894099507691824841998021941893596917087802607428100992731489) := rfl
  have hBridge3 : q11EdgeS000G000082P02LogY = N3.frac (-100506276079) (2098516979473) := rfl
  have hInt4 : (2098516979473 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2098516979473 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4403773513136483503357729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-100506276079 : Int) * (-100506276079 : Int) * (4403773513136483503357729 : Int) = (10101511531268167614241 : Int) * 2098516979473 * 2098516979473 := rfl
  have hBridge8 : (q11EdgeS000G000082P02LogY * q11EdgeS000G000082P02LogY) = N3.frac (10101511531268167614241) (4403773513136483503357729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G000082P02LogY ^ 2) = (q11EdgeS000G000082P02LogY * q11EdgeS000G000082P02LogY) := pow_two q11EdgeS000G000082P02LogY
  have hBridge10 : (q11EdgeS000G000082P02LogY ^ 2) = N3.frac (10101511531268167614241) (4403773513136483503357729) := hBridge9.trans hBridge8
  have hInt11 : (85403353656797894099507691824841998021941893596917087802607428100992731489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4403773513136483503357729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (376097026766834407335169852248022320513047789247530373333169730006593667160362329275297154809828481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1030763643144672042791677565047490896940057359932765712389688199521 : Int) * (10101511531268167614241 : Int) * (376097026766834407335169852248022320513047789247530373333169730006593667160362329275297154809828481 : Int) = (10412270827237891168501924550687047892046431760857830617824727718212359636006417368978561 : Int) * 85403353656797894099507691824841998021941893596917087802607428100992731489 * 4403773513136483503357729 := rfl
  have hBridge15 : (q11EdgeS000G000082P02LogP3 * (q11EdgeS000G000082P02LogY ^ 2)) = N3.frac (10412270827237891168501924550687047892046431760857830617824727718212359636006417368978561) (376097026766834407335169852248022320513047789247530373333169730006593667160362329275297154809828481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (376097026766834407335169852248022320513047789247530373333169730006593667160362329275297154809828481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (376097026766834407335169852248022320513047789247530373333169730006593667160362329275297154809828481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (10412270827237891168501924550687047892046431760857830617824727718212359636006417368978561 : Int) * 376097026766834407335169852248022320513047789247530373333169730006593667160362329275297154809828481 = (10412270827237891168501924550687047892046431760857830617824727718212359636006417368978561 : Int) * 376097026766834407335169852248022320513047789247530373333169730006593667160362329275297154809828481 := rfl
  have hBridge19 : (q11EdgeS000G000082P02LogP3 * (q11EdgeS000G000082P02LogY ^ 2)) = q11EdgeS000G000082P02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G000082P02LogY ^ 2) 3 q11EdgeS000G000082P02LogP3 q11EdgeS000G000082P02LogP4 q11EdgeS000G000082P02LogP3_exact hBridge19
theorem q11EdgeS000G000082P02LogP5_exact : (q11EdgeS000G000082P02LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G000082P02LogP5 := by
  have hBridge1 : q11EdgeS000G000082P02LogP5 = N3.frac (105179673828030700345316803598870373086631005130339410162107594266822409851126220051722543740091575906447287201) (1656246124845168429695237046108269983944561912392122754925335133387537090561307140282729154964124479444525218809014075679649) := rfl
  have hBridge2 : q11EdgeS000G000082P02LogP4 = N3.frac (10412270827237891168501924550687047892046431760857830617824727718212359636006417368978561) (376097026766834407335169852248022320513047789247530373333169730006593667160362329275297154809828481) := rfl
  have hBridge3 : q11EdgeS000G000082P02LogY = N3.frac (-100506276079) (2098516979473) := rfl
  have hInt4 : (2098516979473 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2098516979473 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4403773513136483503357729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-100506276079 : Int) * (-100506276079 : Int) * (4403773513136483503357729 : Int) = (10101511531268167614241 : Int) * 2098516979473 * 2098516979473 := rfl
  have hBridge8 : (q11EdgeS000G000082P02LogY * q11EdgeS000G000082P02LogY) = N3.frac (10101511531268167614241) (4403773513136483503357729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G000082P02LogY ^ 2) = (q11EdgeS000G000082P02LogY * q11EdgeS000G000082P02LogY) := pow_two q11EdgeS000G000082P02LogY
  have hBridge10 : (q11EdgeS000G000082P02LogY ^ 2) = N3.frac (10101511531268167614241) (4403773513136483503357729) := hBridge9.trans hBridge8
  have hInt11 : (376097026766834407335169852248022320513047789247530373333169730006593667160362329275297154809828481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4403773513136483503357729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1656246124845168429695237046108269983944561912392122754925335133387537090561307140282729154964124479444525218809014075679649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (10412270827237891168501924550687047892046431760857830617824727718212359636006417368978561 : Int) * (10101511531268167614241 : Int) * (1656246124845168429695237046108269983944561912392122754925335133387537090561307140282729154964124479444525218809014075679649 : Int) = (105179673828030700345316803598870373086631005130339410162107594266822409851126220051722543740091575906447287201 : Int) * 376097026766834407335169852248022320513047789247530373333169730006593667160362329275297154809828481 * 4403773513136483503357729 := rfl
  have hBridge15 : (q11EdgeS000G000082P02LogP4 * (q11EdgeS000G000082P02LogY ^ 2)) = N3.frac (105179673828030700345316803598870373086631005130339410162107594266822409851126220051722543740091575906447287201) (1656246124845168429695237046108269983944561912392122754925335133387537090561307140282729154964124479444525218809014075679649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1656246124845168429695237046108269983944561912392122754925335133387537090561307140282729154964124479444525218809014075679649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1656246124845168429695237046108269983944561912392122754925335133387537090561307140282729154964124479444525218809014075679649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (105179673828030700345316803598870373086631005130339410162107594266822409851126220051722543740091575906447287201 : Int) * 1656246124845168429695237046108269983944561912392122754925335133387537090561307140282729154964124479444525218809014075679649 = (105179673828030700345316803598870373086631005130339410162107594266822409851126220051722543740091575906447287201 : Int) * 1656246124845168429695237046108269983944561912392122754925335133387537090561307140282729154964124479444525218809014075679649 := rfl
  have hBridge19 : (q11EdgeS000G000082P02LogP4 * (q11EdgeS000G000082P02LogY ^ 2)) = q11EdgeS000G000082P02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G000082P02LogY ^ 2) 4 q11EdgeS000G000082P02LogP4 q11EdgeS000G000082P02LogP5 q11EdgeS000G000082P02LogP4_exact hBridge19
theorem q11EdgeS000G000082P02LogP6_exact : (q11EdgeS000G000082P02LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G000082P02LogP6 := by
  have hBridge1 : q11EdgeS000G000082P02LogP6 = N3.frac (1062473688028876812757332914024959354387312190979503121554371393618727608455241280418729506421417731192195175998264140749918704629441) (7293732815828094230257218755812511517202673668126829538674941364616699727169355217628683674617988975268647077610467174064322030361332397609252157121) := rfl
  have hBridge2 : q11EdgeS000G000082P02LogP5 = N3.frac (105179673828030700345316803598870373086631005130339410162107594266822409851126220051722543740091575906447287201) (1656246124845168429695237046108269983944561912392122754925335133387537090561307140282729154964124479444525218809014075679649) := rfl
  have hBridge3 : q11EdgeS000G000082P02LogY = N3.frac (-100506276079) (2098516979473) := rfl
  have hInt4 : (2098516979473 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2098516979473 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4403773513136483503357729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-100506276079 : Int) * (-100506276079 : Int) * (4403773513136483503357729 : Int) = (10101511531268167614241 : Int) * 2098516979473 * 2098516979473 := rfl
  have hBridge8 : (q11EdgeS000G000082P02LogY * q11EdgeS000G000082P02LogY) = N3.frac (10101511531268167614241) (4403773513136483503357729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G000082P02LogY ^ 2) = (q11EdgeS000G000082P02LogY * q11EdgeS000G000082P02LogY) := pow_two q11EdgeS000G000082P02LogY
  have hBridge10 : (q11EdgeS000G000082P02LogY ^ 2) = N3.frac (10101511531268167614241) (4403773513136483503357729) := hBridge9.trans hBridge8
  have hInt11 : (1656246124845168429695237046108269983944561912392122754925335133387537090561307140282729154964124479444525218809014075679649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4403773513136483503357729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (7293732815828094230257218755812511517202673668126829538674941364616699727169355217628683674617988975268647077610467174064322030361332397609252157121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (105179673828030700345316803598870373086631005130339410162107594266822409851126220051722543740091575906447287201 : Int) * (10101511531268167614241 : Int) * (7293732815828094230257218755812511517202673668126829538674941364616699727169355217628683674617988975268647077610467174064322030361332397609252157121 : Int) = (1062473688028876812757332914024959354387312190979503121554371393618727608455241280418729506421417731192195175998264140749918704629441 : Int) * 1656246124845168429695237046108269983944561912392122754925335133387537090561307140282729154964124479444525218809014075679649 * 4403773513136483503357729 := rfl
  have hBridge15 : (q11EdgeS000G000082P02LogP5 * (q11EdgeS000G000082P02LogY ^ 2)) = N3.frac (1062473688028876812757332914024959354387312190979503121554371393618727608455241280418729506421417731192195175998264140749918704629441) (7293732815828094230257218755812511517202673668126829538674941364616699727169355217628683674617988975268647077610467174064322030361332397609252157121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (7293732815828094230257218755812511517202673668126829538674941364616699727169355217628683674617988975268647077610467174064322030361332397609252157121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (7293732815828094230257218755812511517202673668126829538674941364616699727169355217628683674617988975268647077610467174064322030361332397609252157121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1062473688028876812757332914024959354387312190979503121554371393618727608455241280418729506421417731192195175998264140749918704629441 : Int) * 7293732815828094230257218755812511517202673668126829538674941364616699727169355217628683674617988975268647077610467174064322030361332397609252157121 = (1062473688028876812757332914024959354387312190979503121554371393618727608455241280418729506421417731192195175998264140749918704629441 : Int) * 7293732815828094230257218755812511517202673668126829538674941364616699727169355217628683674617988975268647077610467174064322030361332397609252157121 := rfl
  have hBridge19 : (q11EdgeS000G000082P02LogP5 * (q11EdgeS000G000082P02LogY ^ 2)) = q11EdgeS000G000082P02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G000082P02LogY ^ 2) 5 q11EdgeS000G000082P02LogP5 q11EdgeS000G000082P02LogP6 q11EdgeS000G000082P02LogP5_exact hBridge19
def q11EdgeS000G000082P02LogPositive : QI := ⟨((1418846210803 : Rat) / 1099511627776), ((709423105403 : Rat) / 549755813888)⟩
theorem q11EdgeS000G000082P02LogPositive_exact : logPos q11EdgeS000G000082P02LogArgument q11EdgeS000G000082P02LogK = q11EdgeS000G000082P02LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G000082P02LogArgument q11EdgeS000G000082P02LogK q11EdgeS000G000082P02LogDown q11EdgeS000G000082P02LogUp q11EdgeS000G000082P02LogY q11EdgeS000G000082P02LogH0 q11EdgeS000G000082P02LogP6 q11EdgeS000G000082P02LogPositive
    q11EdgeS000G000082P02LogDown_exact q11EdgeS000G000082P02LogUp_exact q11EdgeS000G000082P02LogY_exact q11EdgeS000G000082P02LogH0_exact q11EdgeS000G000082P02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G000082P02LogDown = N3.frac (999005351697) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G000082P02LogUp = N3.frac (499502675849) (549755813888) := rfl
  have hBridge6 : q11EdgeS000G000082P02LogY = N3.frac (-100506276079) (2098516979473) := rfl
  have hBridge7 : q11EdgeS000G000082P02LogH0 = N3.frac (522116989834964783405773933248969350061120205272222389393205860087555346546758634031738215936481093027458307908477914918091332) (521717529326228055353999669524105044942537002403518667801480567017074183526811749189059683813699211025025443924839433839089435) := rfl
  have hBridge8 : q11EdgeS000G000082P02LogP6 = N3.frac (1062473688028876812757332914024959354387312190979503121554371393618727608455241280418729506421417731192195175998264140749918704629441) (7293732815828094230257218755812511517202673668126829538674941364616699727169355217628683674617988975268647077610467174064322030361332397609252157121) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (999005351697 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 999005351696 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G000082P02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2098516979473 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2098516979472 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-100506276079 : Int) * 1 < (0 : Int) * 2098516979473 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 100506276078 rfl
  have hBridge16 : q11EdgeS000G000082P02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G000082P02LogY) = N3.frac (100506276079) (2098516979473) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-100506276079) (2098516979473))
  have hInt18 : (2098516979473 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (521717529326228055353999669524105044942537002403518667801480567017074183526811749189059683813699211025025443924839433839089435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1094833093779792395557826032239165130276373665137367735861731901093977865232652646218113184893844497578799614798124986736525385452906167755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-100506276079 : Int) * (522116989834964783405773933248969350061120205272222389393205860087555346546758634031738215936481093027458307908477914918091332 : Int) * (1094833093779792395557826032239165130276373665137367735861731901093977865232652646218113184893844497578799614798124986736525385452906167755 : Int) = (-52476034325889407168223152817782630939452142875095134818238589460840484772221042554570805979166886263581406622311670381431960085728847228 : Int) * 2098516979473 * 521717529326228055353999669524105044942537002403518667801480567017074183526811749189059683813699211025025443924839433839089435 := rfl
  have hBridge22 : (q11EdgeS000G000082P02LogY * q11EdgeS000G000082P02LogH0) = N3.frac (-52476034325889407168223152817782630939452142875095134818238589460840484772221042554570805979166886263581406622311670381431960085728847228) (1094833093779792395557826032239165130276373665137367735861731901093977865232652646218113184893844497578799614798124986736525385452906167755) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1094833093779792395557826032239165130276373665137367735861731901093977865232652646218113184893844497578799614798124986736525385452906167755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1094833093779792395557826032239165130276373665137367735861731901093977865232652646218113184893844497578799614798124986736525385452906167755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-52476034325889407168223152817782630939452142875095134818238589460840484772221042554570805979166886263581406622311670381431960085728847228 : Int) * (1094833093779792395557826032239165130276373665137367735861731901093977865232652646218113184893844497578799614798124986736525385452906167755 : Int) = (-104952068651778814336446305635565261878904285750190269636477178921680969544442085109141611958333772527162813244623340762863920171457694456 : Int) * 1 * 1094833093779792395557826032239165130276373665137367735861731901093977865232652646218113184893844497578799614798124986736525385452906167755 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G000082P02LogY * q11EdgeS000G000082P02LogH0)) = N3.frac (-104952068651778814336446305635565261878904285750190269636477178921680969544442085109141611958333772527162813244623340762863920171457694456) (1094833093779792395557826032239165130276373665137367735861731901093977865232652646218113184893844497578799614798124986736525385452906167755) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2098516979473 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (7293732815828094230257218755812511517202673668126829538674941364616699727169355217628683674617988975268647077610467174064322030361332397609252157121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (15306022157754671309293397667301474830982179224397227557372091987270821469873258503627137826544328581530375764026366180605879192169433861806704883279970527777233 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (100506276079 : Int) * (1062473688028876812757332914024959354387312190979503121554371393618727608455241280418729506421417731192195175998264140749918704629441 : Int) * (15306022157754671309293397667301474830982179224397227557372091987270821469873258503627137826544328581530375764026366180605879192169433861806704883279970527777233 : Int) = (106785273815703610267270091088706135968804798961348314165185946896343815880101894844322284494814413809788578168933530154977043424292652537441839 : Int) * 2098516979473 * 7293732815828094230257218755812511517202673668126829538674941364616699727169355217628683674617988975268647077610467174064322030361332397609252157121 := rfl
  have hBridge32 : ((-q11EdgeS000G000082P02LogY) * q11EdgeS000G000082P02LogP6) = N3.frac (106785273815703610267270091088706135968804798961348314165185946896343815880101894844322284494814413809788578168933530154977043424292652537441839) (15306022157754671309293397667301474830982179224397227557372091987270821469873258503627137826544328581530375764026366180605879192169433861806704883279970527777233) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2098516979473 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2098516979473 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4403773513136483503357729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-100506276079 : Int) * (-100506276079 : Int) * (4403773513136483503357729 : Int) = (10101511531268167614241 : Int) * 2098516979473 * 2098516979473 := rfl
  have hBridge37 : (q11EdgeS000G000082P02LogY * q11EdgeS000G000082P02LogY) = N3.frac (10101511531268167614241) (4403773513136483503357729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G000082P02LogY ^ 2) = (q11EdgeS000G000082P02LogY * q11EdgeS000G000082P02LogY) := pow_two q11EdgeS000G000082P02LogY
  have hBridge39 : (q11EdgeS000G000082P02LogY ^ 2) = N3.frac (10101511531268167614241) (4403773513136483503357729) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4403773513136483503357729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4403773513136483503357729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4403773513136483503357729 - (10101511531268167614241 : Int) * 1) * (4403773513136483503357729 : Int) = (4393672001605215335743488 : Int) * 1 * 4403773513136483503357729 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G000082P02LogY ^ 2)) = N3.frac (4393672001605215335743488) (4403773513136483503357729) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (15306022157754671309293397667301474830982179224397227557372091987270821469873258503627137826544328581530375764026366180605879192169433861806704883279970527777233 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4403773513136483503357729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (15270912731971717099651288102902462384357664920081806268592588571519087827262232668307957393024276289380132480566735165417627585132735401196835068495297853259776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4393672001605215335743488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (106785273815703610267270091088706135968804798961348314165185946896343815880101894844322284494814413809788578168933530154977043424292652537441839 : Int) * 4403773513136483503357729 * (15270912731971717099651288102902462384357664920081806268592588571519087827262232668307957393024276289380132480566735165417627585132735401196835068495297853259776 : Int) = (106785273815703610267270091088706135968804798961348314165185946896343815880101894844322284494814413809788578168933530154977043424292652537441839 : Int) * 15306022157754671309293397667301474830982179224397227557372091987270821469873258503627137826544328581530375764026366180605879192169433861806704883279970527777233 * (4393672001605215335743488 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G000082P02LogY) * q11EdgeS000G000082P02LogP6) / ((1 : Rat) - (q11EdgeS000G000082P02LogY ^ 2))) = N3.frac (106785273815703610267270091088706135968804798961348314165185946896343815880101894844322284494814413809788578168933530154977043424292652537441839) (15270912731971717099651288102902462384357664920081806268592588571519087827262232668307957393024276289380132480566735165417627585132735401196835068495297853259776) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (15270912731971717099651288102902462384357664920081806268592588571519087827262232668307957393024276289380132480566735165417627585132735401196835068495297853259776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (7635456365985858549825644051451231192178832460040903134296294285759543913631116334153978696512138144690066240283367582708813792566367700598417534247648926629888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (106785273815703610267270091088706135968804798961348314165185946896343815880101894844322284494814413809788578168933530154977043424292652537441839 : Int) * (7635456365985858549825644051451231192178832460040903134296294285759543913631116334153978696512138144690066240283367582708813792566367700598417534247648926629888 : Int) = (106785273815703610267270091088706135968804798961348314165185946896343815880101894844322284494814413809788578168933530154977043424292652537441839 : Int) * 1 * 15270912731971717099651288102902462384357664920081806268592588571519087827262232668307957393024276289380132480566735165417627585132735401196835068495297853259776 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G000082P02LogY) * q11EdgeS000G000082P02LogP6) / ((1 : Rat) - (q11EdgeS000G000082P02LogY ^ 2)))) = N3.frac (106785273815703610267270091088706135968804798961348314165185946896343815880101894844322284494814413809788578168933530154977043424292652537441839) (7635456365985858549825644051451231192178832460040903134296294285759543913631116334153978696512138144690066240283367582708813792566367700598417534247648926629888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS000G000082P02LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS000G000082P02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS000G000082P02LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G000082P02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((499502675849 : Int) * 1099511627776 - (999005351697 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS000G000082P02LogUp - q11EdgeS000G000082P02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (999005351697 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (999005351697 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (999005351697 : Int) = (1 : Int) * 1099511627776 * (999005351697 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G000082P02LogUp - q11EdgeS000G000082P02LogDown) / q11EdgeS000G000082P02LogDown) = N3.frac (1) (999005351697) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (1094833093779792395557826032239165130276373665137367735861731901093977865232652646218113184893844497578799614798124986736525385452906167755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (7635456365985858549825644051451231192178832460040903134296294285759543913631116334153978696512138144690066240283367582708813792566367700598417534247648926629888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (267240972809505049243897541800793091726259136101431609700370300001584036977089071695389254377924835064152318409917865394808482739822869520944613698667712432046080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-104952068651778814336446305635565261878904285750190269636477178921680969544442085109141611958333772527162813244623340762863920171457694456 : Int) * 7635456365985858549825644051451231192178832460040903134296294285759543913631116334153978696512138144690066240283367582708813792566367700598417534247648926629888 - (106785273815703610267270091088706135968804798961348314165185946896343815880101894844322284494814413809788578168933530154977043424292652537441839 : Int) * 1094833093779792395557826032239165130276373665137367735861731901093977865232652646218113184893844497578799614798124986736525385452906167755) * (267240972809505049243897541800793091726259136101431609700370300001584036977089071695389254377924835064152318409917865394808482739822869520944613698667712432046080 : Int) = (-25618053641437170229766885993691941666324922639508825590472971939372961058973371708599199371200968672542553068216251930763545048932841694775537779406862204670061 : Int) * 1094833093779792395557826032239165130276373665137367735861731901093977865232652646218113184893844497578799614798124986736525385452906167755 * 7635456365985858549825644051451231192178832460040903134296294285759543913631116334153978696512138144690066240283367582708813792566367700598417534247648926629888 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G000082P02LogY * q11EdgeS000G000082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS000G000082P02LogY) * q11EdgeS000G000082P02LogP6) / ((1 : Rat) - (q11EdgeS000G000082P02LogY ^ 2))))) = N3.frac (-25618053641437170229766885993691941666324922639508825590472971939372961058973371708599199371200968672542553068216251930763545048932841694775537779406862204670061) (267240972809505049243897541800793091726259136101431609700370300001584036977089071695389254377924835064152318409917865394808482739822869520944613698667712432046080) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G000082P02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (267240972809505049243897541800793091726259136101431609700370300001584036977089071695389254377924835064152318409917865394808482739822869520944613698667712432046080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (25486085205984597134008173160628613636613763437407647104298620224150088975628764314211774289886935717025024262420450725060318254453932716459714288584491008000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-25618053641437170229766885993691941666324922639508825590472971939372961058973371708599199371200968672542553068216251930763545048932841694775537779406862204670061 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 267240972809505049243897541800793091726259136101431609700370300001584036977089071695389254377924835064152318409917865394808482739822869520944613698667712432046080) * (25486085205984597134008173160628613636613763437407647104298620224150088975628764314211774289886935717025024262420450725060318254453932716459714288584491008000000000000000000000 : Int) = (32888088228661889299965602666626722984898790348214213573393835110188239389049991221512106052247009688437474381743237961103187276224645155671951601676104317971931556793979616547 : Int) * 267240972809505049243897541800793091726259136101431609700370300001584036977089071695389254377924835064152318409917865394808482739822869520944613698667712432046080 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G000082P02LogY * q11EdgeS000G000082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS000G000082P02LogY) * q11EdgeS000G000082P02LogP6) / ((1 : Rat) - (q11EdgeS000G000082P02LogY ^ 2))))) + ((q11EdgeS000G000082P02LogK : Rat) * L2.lo)) = N3.frac (32888088228661889299965602666626722984898790348214213573393835110188239389049991221512106052247009688437474381743237961103187276224645155671951601676104317971931556793979616547) (25486085205984597134008173160628613636613763437407647104298620224150088975628764314211774289886935717025024262420450725060318254453932716459714288584491008000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (1094833093779792395557826032239165130276373665137367735861731901093977865232652646218113184893844497578799614798124986736525385452906167755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (7635456365985858549825644051451231192178832460040903134296294285759543913631116334153978696512138144690066240283367582708813792566367700598417534247648926629888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (267240972809505049243897541800793091726259136101431609700370300001584036977089071695389254377924835064152318409917865394808482739822869520944613698667712432046080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-104952068651778814336446305635565261878904285750190269636477178921680969544442085109141611958333772527162813244623340762863920171457694456 : Int) * 7635456365985858549825644051451231192178832460040903134296294285759543913631116334153978696512138144690066240283367582708813792566367700598417534247648926629888 + (106785273815703610267270091088706135968804798961348314165185946896343815880101894844322284494814413809788578168933530154977043424292652537441839 : Int) * 1094833093779792395557826032239165130276373665137367735861731901093977865232652646218113184893844497578799614798124986736525385452906167755) * (267240972809505049243897541800793091726259136101431609700370300001584036977089071695389254377924835064152318409917865394808482739822869520944613698667712432046080 : Int) = (-25618053641437162754797718894439222957418546430079307774137044644990969495957088964532087764068329569982638431207285245563073223585730846382498078921184583741331 : Int) * 1094833093779792395557826032239165130276373665137367735861731901093977865232652646218113184893844497578799614798124986736525385452906167755 * 7635456365985858549825644051451231192178832460040903134296294285759543913631116334153978696512138144690066240283367582708813792566367700598417534247648926629888 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G000082P02LogY * q11EdgeS000G000082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G000082P02LogY) * q11EdgeS000G000082P02LogP6) / ((1 : Rat) - (q11EdgeS000G000082P02LogY ^ 2))))) = N3.frac (-25618053641437162754797718894439222957418546430079307774137044644990969495957088964532087764068329569982638431207285245563073223585730846382498078921184583741331) (267240972809505049243897541800793091726259136101431609700370300001584036977089071695389254377924835064152318409917865394808482739822869520944613698667712432046080) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (267240972809505049243897541800793091726259136101431609700370300001584036977089071695389254377924835064152318409917865394808482739822869520944613698667712432046080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (999005351697 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (89080324269835016414632513933597697242086378700477203233456766667194678992363023898463084792641611688050772803305955131602827579940956506981537899555904144015360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-25618053641437162754797718894439222957418546430079307774137044644990969495957088964532087764068329569982638431207285245563073223585730846382498078921184583741331 : Int) * 999005351697 + (1 : Int) * 267240972809505049243897541800793091726259136101431609700370300001584036977089071695389254377924835064152318409917865394808482739822869520944613698667712432046080) * (89080324269835016414632513933597697242086378700477203233456766667194678992363023898463084792641611688050772803305955131602827579940956506981537899555904144015360 : Int) = (-8539351213723218568852213439084546039714099779913144464763488485967268613271744718714187220023541599012135875787947907388075653654549138676116345455351144686897 : Int) * 267240972809505049243897541800793091726259136101431609700370300001584036977089071695389254377924835064152318409917865394808482739822869520944613698667712432046080 * 999005351697 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G000082P02LogY * q11EdgeS000G000082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G000082P02LogY) * q11EdgeS000G000082P02LogP6) / ((1 : Rat) - (q11EdgeS000G000082P02LogY ^ 2))))) + ((q11EdgeS000G000082P02LogUp - q11EdgeS000G000082P02LogDown) / q11EdgeS000G000082P02LogDown)) = N3.frac (-8539351213723218568852213439084546039714099779913144464763488485967268613271744718714187220023541599012135875787947907388075653654549138676116345455351144686897) (89080324269835016414632513933597697242086378700477203233456766667194678992363023898463084792641611688050772803305955131602827579940956506981537899555904144015360) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G000082P02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (89080324269835016414632513933597697242086378700477203233456766667194678992363023898463084792641611688050772803305955131602827579940956506981537899555904144015360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (8495361735328199044669391053542871212204587812469215701432873408050029658542921438070591429962311905675008087473483575020106084817977572153238096194830336000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-8539351213723218568852213439084546039714099779913144464763488485967268613271744718714187220023541599012135875787947907388075653654549138676116345455351144686897 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 89080324269835016414632513933597697242086378700477203233456766667194678992363023898463084792641611688050772803305955131602827579940956506981537899555904144015360) * (8495361735328199044669391053542871212204587812469215701432873408050029658542921438070591429962311905675008087473483575020106084817977572153238096194830336000000000000000000000 : Int) = (10962696076229133824340567443837011351642696325463029559421067721007075357268133611785335125716340584104126463658530958866913469261626090910451537301117010843551008490415418271 : Int) * 89080324269835016414632513933597697242086378700477203233456766667194678992363023898463084792641611688050772803305955131602827579940956506981537899555904144015360 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G000082P02LogY * q11EdgeS000G000082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G000082P02LogY) * q11EdgeS000G000082P02LogP6) / ((1 : Rat) - (q11EdgeS000G000082P02LogY ^ 2))))) + ((q11EdgeS000G000082P02LogUp - q11EdgeS000G000082P02LogDown) / q11EdgeS000G000082P02LogDown)) + ((q11EdgeS000G000082P02LogK : Rat) * L2.hi)) = N3.frac (10962696076229133824340567443837011351642696325463029559421067721007075357268133611785335125716340584104126463658530958866913469261626090910451537301117010843551008490415418271) (8495361735328199044669391053542871212204587812469215701432873408050029658542921438070591429962311905675008087473483575020106084817977572153238096194830336000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (25486085205984597134008173160628613636613763437407647104298620224150088975628764314211774289886935717025024262420450725060318254453932716459714288584491008000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1418846210803 : Int) * 25486085205984597134008173160628613636613763437407647104298620224150088975628764314211774289886935717025024262420450725060318254453932716459714288584491008000000000000000000000 ≤ (32888088228661889299965602666626722984898790348214213573393835110188239389049991221512106052247009688437474381743237961103187276224645155671951601676104317971931556793979616547 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 23097020170706832201401736258170205175103461632056648709915158199739536570763480702476099568532532804410366626274305834317726290482217267481923362474797665410320066556274409472 rfl
  have hInt115 : (32888088228661889299965602666626722984898790348214213573393835110188239389049991221512106052247009688437474381743237961103187276224645155671951601676104317971931556793979616547 : Int) * 1099511627776 < ((1418846210803 : Int)+1) * 25486085205984597134008173160628613636613763437407647104298620224150088975628764314211774289886935717025024262420450725060318254453932716459714288584491008000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2389065035277764932606436902458408461510301805350998394383462024410552404865283611735674721354402912614657636146144890742591963971715448977790926109693342589679933443725590527 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G000082P02LogY * q11EdgeS000G000082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS000G000082P02LogY) * q11EdgeS000G000082P02LogP6) / ((1 : Rat) - (q11EdgeS000G000082P02LogY ^ 2))))) + ((q11EdgeS000G000082P02LogK : Rat) * L2.lo))) = N3.frac (1418846210803) 1099511627776 := root129_rdn_cert (1418846210803 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (8495361735328199044669391053542871212204587812469215701432873408050029658542921438070591429962311905675008087473483575020106084817977572153238096194830336000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1418846210806 : Int)-1) * 8495361735328199044669391053542871212204587812469215701432873408050029658542921438070591429962311905675008087473483575020106084817977572153238096194830336000000000000000000000 < (10962696076229133824340567443837011351642696325463029559421067721007075357268133611785335125716340584104126463658530958866913469261626090910451537301117010843551008490415418271 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 58593561250929678674120423054480192678879099219642037388891191490260126291761054710442345814918036267726481967659003678427636526970032105635192171231737383053037595101495295 rfl
  have hInt119 : (10962696076229133824340567443837011351642696325463029559421067721007075357268133611785335125716340584104126463658530958866913469261626090910451537301117010843551008490415418271 : Int) * 1099511627776 ≤ (1418846210806 : Int) * 8495361735328199044669391053542871212204587812469215701432873408050029658542921438070591429962311905675008087473483575020106084817977572153238096194830336000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8436768174077269365995270630488391019525708713249573664043982216559769532251160383360149084147393869407281605505824571341678448291007540047602904023598598616946962404898504704 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G000082P02LogY * q11EdgeS000G000082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G000082P02LogY) * q11EdgeS000G000082P02LogP6) / ((1 : Rat) - (q11EdgeS000G000082P02LogY ^ 2))))) + ((q11EdgeS000G000082P02LogUp - q11EdgeS000G000082P02LogDown) / q11EdgeS000G000082P02LogDown)) + ((q11EdgeS000G000082P02LogK : Rat) * L2.hi))) = N3.frac (1418846210806) 1099511627776 := root129_rup_cert (1418846210806 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G000082P02LogPositive.lo = N3.frac (1418846210803) (1099511627776) := rfl
  have hBridge122 : q11EdgeS000G000082P02LogPositive.hi = N3.frac (709423105403) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1418846210803 : Int) * 1099511627776 = (1418846210803 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G000082P02LogY * q11EdgeS000G000082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS000G000082P02LogY) * q11EdgeS000G000082P02LogP6) / ((1 : Rat) - (q11EdgeS000G000082P02LogY ^ 2))))) + ((q11EdgeS000G000082P02LogK : Rat) * L2.lo))) = q11EdgeS000G000082P02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1418846210806 : Int) * 549755813888 = (709423105403 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G000082P02LogY * q11EdgeS000G000082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G000082P02LogY) * q11EdgeS000G000082P02LogP6) / ((1 : Rat) - (q11EdgeS000G000082P02LogY ^ 2))))) + ((q11EdgeS000G000082P02LogUp - q11EdgeS000G000082P02LogDown) / q11EdgeS000G000082P02LogDown)) + ((q11EdgeS000G000082P02LogK : Rat) * L2.hi))) = q11EdgeS000G000082P02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G000082P02LogValue : QI := ⟨((1418846210803 : Rat) / 1099511627776), ((709423105403 : Rat) / 549755813888)⟩
theorem q11EdgeS000G000082P02LogValue_exact : logI q11EdgeS000G000082P02LogArgument = q11EdgeS000G000082P02LogValue := by
  refine q11LogI082_exact q11EdgeS000G000082P02LogArgument q11EdgeS000G000082P02LogK q11EdgeS000G000082P02LogPositive q11EdgeS000G000082P02LogValue q11EdgeS000G000082P02LogK_exact q11EdgeS000G000082P02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G000082P02LogArgument = N3.frac (145374454665869662448404876668172646402201) (40000011765474067164747918625830025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (40000011765474067164747918625830025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40000011765474067164747918625830024999999 rfl
  have hInt7 : (0 : Int) * 40000011765474067164747918625830025000000 < (145374454665869662448404876668172646402201 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 145374454665869662448404876668172646402200 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G000082P02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G000082P02LogPositive.lo = N3.frac (1418846210803) (1099511627776) := rfl
  have hBridge10 : q11EdgeS000G000082P02LogPositive.hi = N3.frac (709423105403) (549755813888) := rfl
  have hBridge11 : q11EdgeS000G000082P02LogValue.lo = N3.frac (1418846210803) (1099511627776) := rfl
  have hBridge12 : q11EdgeS000G000082P02LogValue.hi = N3.frac (709423105403) (549755813888) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1418846210803 : Int) * 1099511627776 = (1418846210803 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS000G000082P02LogPositive.lo = q11EdgeS000G000082P02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (709423105403 : Int) * 549755813888 = (709423105403 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS000G000082P02LogPositive.hi = q11EdgeS000G000082P02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G000082P02AtanMagnitude : Rat := ((381279980875223310149 : Rat) / 175640710000000000)
def q11EdgeS000G000082P02AtanReduced : Rat := ((175640710000000000 : Rat) / 381279980875223310149)
def q11EdgeS000G000082P02AtanRatio : Rat := ((175640710000000000 : Rat) / 381279980875223310149)
def q11EdgeS000G000082P02AtanDown : Rat := ((63312727 : Rat) / 137438953472)
def q11EdgeS000G000082P02AtanUp : Rat := ((506501817 : Rat) / 1099511627776)
def q11EdgeS000G000082P02AtanIndex : Nat := 0
theorem q11EdgeS000G000082P02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G000082P02AtanArgument = q11EdgeS000G000082P02AtanMagnitude := by
  have hBridge1 : q11EdgeS000G000082P02AtanArgument = N3.frac (381279980875223310149) (175640710000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (175640710000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 175640709999999999 rfl
  have hInt5 : (0 : Int) * 175640710000000000 ≤ (381279980875223310149 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 381279980875223310149 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G000082P02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G000082P02AtanMagnitude = N3.frac (381279980875223310149) (175640710000000000) := rfl
  have hInt8 : (175640710000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (175640710000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (381279980875223310149 : Int) * 175640710000000000 = (381279980875223310149 : Int) * 175640710000000000 := rfl
  have hBridge11 : q11EdgeS000G000082P02AtanArgument = q11EdgeS000G000082P02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G000082P02AtanReduced_exact : q11AtanPArg082 q11EdgeS000G000082P02AtanMagnitude = q11EdgeS000G000082P02AtanReduced := by
  have hBridge1 : q11EdgeS000G000082P02AtanMagnitude = N3.frac (381279980875223310149) (175640710000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (175640710000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 175640709999999999 rfl
  have hInt5 : (1 : Int) * 175640710000000000 < (381279980875223310149 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 381104340165223310148 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G000082P02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (175640710000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (381279980875223310149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (381279980875223310149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 175640710000000000 * (381279980875223310149 : Int) = (175640710000000000 : Int) * 1 * (381279980875223310149 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G000082P02AtanMagnitude) = N3.frac (175640710000000000) (381279980875223310149) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G000082P02AtanReduced = N3.frac (175640710000000000) (381279980875223310149) := rfl
  have hInt14 : (381279980875223310149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (381279980875223310149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (175640710000000000 : Int) * 381279980875223310149 = (175640710000000000 : Int) * 381279980875223310149 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G000082P02AtanMagnitude) = q11EdgeS000G000082P02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G000082P02AtanIndex_exact : atIdx q11EdgeS000G000082P02AtanReduced = q11EdgeS000G000082P02AtanIndex := by
  have hBridge1 : q11EdgeS000G000082P02AtanReduced = N3.frac (175640710000000000) (381279980875223310149) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (381279980875223310149 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 381279980875223310148 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (175640710000000000 : Int) * 8 < (1 : Int) * 381279980875223310149 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 379874855195223310148 rfl
  have hBridge13 : q11EdgeS000G000082P02AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G000082P02AtanIndex]
theorem q11EdgeS000G000082P02AtanRatio_exact : (q11EdgeS000G000082P02AtanReduced - (q11EdgeS000G000082P02AtanIndex : Rat) / 4) / (1 + q11EdgeS000G000082P02AtanReduced * ((q11EdgeS000G000082P02AtanIndex : Rat) / 4)) = q11EdgeS000G000082P02AtanRatio := by
  have hBridge1 : q11EdgeS000G000082P02AtanReduced = N3.frac (175640710000000000) (381279980875223310149) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G000082P02AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G000082P02AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G000082P02AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G000082P02AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (381279980875223310149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (381279980875223310149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((175640710000000000 : Int) * 1 - (0 : Int) * 381279980875223310149) * (381279980875223310149 : Int) = (175640710000000000 : Int) * 381279980875223310149 * 1 := rfl
  have hBridge16 : (q11EdgeS000G000082P02AtanReduced - ((q11EdgeS000G000082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (175640710000000000) (381279980875223310149) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (381279980875223310149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (175640710000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 381279980875223310149 * 1 := rfl
  have hBridge22 : (q11EdgeS000G000082P02AtanReduced * ((q11EdgeS000G000082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G000082P02AtanReduced * ((q11EdgeS000G000082P02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (381279980875223310149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (381279980875223310149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (175640710000000000 : Int) * 1 * (381279980875223310149 : Int) = (175640710000000000 : Int) * 381279980875223310149 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G000082P02AtanReduced - ((q11EdgeS000G000082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G000082P02AtanReduced * ((q11EdgeS000G000082P02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (175640710000000000) (381279980875223310149) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G000082P02AtanRatio = N3.frac (175640710000000000) (381279980875223310149) := rfl
  have hInt35 : (381279980875223310149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (381279980875223310149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (175640710000000000 : Int) * 381279980875223310149 = (175640710000000000 : Int) * 381279980875223310149 := rfl
  have hBridge38 : ((q11EdgeS000G000082P02AtanReduced - ((q11EdgeS000G000082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G000082P02AtanReduced * ((q11EdgeS000G000082P02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G000082P02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G000082P02AtanDown_exact : rdn q11EdgeS000G000082P02AtanRatio = q11EdgeS000G000082P02AtanDown := by
  have hBridge1 : q11EdgeS000G000082P02AtanRatio = N3.frac (175640710000000000) (381279980875223310149) := rfl
  have hInt2 : 0 < (381279980875223310149 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (506501816 : Int) * 381279980875223310149 ≤ (175640710000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 238086484964000269416 rfl
  have hInt4 : (175640710000000000 : Int) * 1099511627776 < ((506501816 : Int)+1) * 381279980875223310149 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 143193495911223040732 rfl
  have hBridge5 : (rdn q11EdgeS000G000082P02AtanRatio) = N3.frac (506501816) 1099511627776 := root129_rdn_cert (506501816 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G000082P02AtanDown = N3.frac (63312727) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (506501816 : Int) * 137438953472 = (63312727 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G000082P02AtanRatio) = q11EdgeS000G000082P02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G000082P02AtanUp_exact : rup q11EdgeS000G000082P02AtanRatio = q11EdgeS000G000082P02AtanUp := by
  have hBridge1 : q11EdgeS000G000082P02AtanRatio = N3.frac (175640710000000000) (381279980875223310149) := rfl
  have hInt2 : 0 < (381279980875223310149 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((506501817 : Int)-1) * 381279980875223310149 < (175640710000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 238086484964000269415 rfl
  have hInt4 : (175640710000000000 : Int) * 1099511627776 ≤ (506501817 : Int) * 381279980875223310149 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 143193495911223040733 rfl
  have hBridge5 : (rup q11EdgeS000G000082P02AtanRatio) = N3.frac (506501817) 1099511627776 := root129_rup_cert (506501817 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G000082P02AtanUp = N3.frac (506501817) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (506501817 : Int) * 1099511627776 = (506501817 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G000082P02AtanRatio) = q11EdgeS000G000082P02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G000082P02AtanH0 : Rat := ((8333004261050622552740618377389422474176524135380325217913700558373562906283850927295207558181972319765924578306517 : Rat) / (3465 * 2 ^ 370))
def q11EdgeS000G000082P02AtanH1 : Rat := ((147048515818697080571795697678094425747721552032317000841378095072322829779339199896951503867 : Rat) / (3465 * 2 ^ 296))
def q11EdgeS000G000082P02AtanH2 : Rat := ((4670810052094823840592324703316121789325993776353299998415760781542197 : Rat) / (3465 * 2 ^ 222))
def q11EdgeS000G000082P02AtanH3 : Rat := ((35324374564152820456709001673935786811119028255 : Rat) / (693 * 2 ^ 148))
def q11EdgeS000G000082P02AtanH4 : Rat := ((207784089169751787813863 : Rat) / (99 * 2 ^ 74))
def q11EdgeS000G000082P02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G000082P02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G000082P02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G000082P02AtanP1 : Rat := ((4008501400176529 : Rat) / (1 * 2 ^ 74))
def q11EdgeS000G000082P02AtanP2 : Rat := ((16068083475217193487312362487841 : Rat) / (1 * 2 ^ 148))
def q11EdgeS000G000082P02AtanP3 : Rat := ((64408935108561468105759103218939895515016083889 : Rat) / (1 * 2 ^ 222))
def q11EdgeS000G000082P02AtanP4 : Rat := ((258183306566547841793769960719106626419931934106944218872841281 : Rat) / (1 * 2 ^ 296))
def q11EdgeS000G000082P02AtanP5 : Rat := ((1034928145874213057922191522784496336149357319427677815469655452879697198493649 : Rat) / (1 * 2 ^ 370))
def q11EdgeS000G000082P02AtanP6 : Rat := ((4148510921818882097242414767051732009075193777750203620300304077472943059179269974361485364321 : Rat) / (1 * 2 ^ 444))
theorem q11EdgeS000G000082P02AtanH6_exact : hsum (-q11EdgeS000G000082P02AtanDown ^ 2) 6 0 = q11EdgeS000G000082P02AtanH6 := by
  have hBridge1 : q11EdgeS000G000082P02AtanDown = N3.frac (63312727) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (63312727 : Int) * (63312727 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (4008501400176529 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS000G000082P02AtanDown * q11EdgeS000G000082P02AtanDown) = N3.frac (4008501400176529) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G000082P02AtanDown ^ 2) = (q11EdgeS000G000082P02AtanDown * q11EdgeS000G000082P02AtanDown) := pow_two q11EdgeS000G000082P02AtanDown
  have hBridge8 : (q11EdgeS000G000082P02AtanDown ^ 2) = N3.frac (4008501400176529) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G000082P02AtanDown ^ 2)) = N3.frac (-4008501400176529) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4008501400176529) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G000082P02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G000082P02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G000082P02AtanH5_exact : hsum (-q11EdgeS000G000082P02AtanDown ^ 2) 5 1 = q11EdgeS000G000082P02AtanH5 := by
  have hBridge1 : q11EdgeS000G000082P02AtanDown = N3.frac (63312727) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (63312727 : Int) * (63312727 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (4008501400176529 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS000G000082P02AtanDown * q11EdgeS000G000082P02AtanDown) = N3.frac (4008501400176529) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G000082P02AtanDown ^ 2) = (q11EdgeS000G000082P02AtanDown * q11EdgeS000G000082P02AtanDown) := pow_two q11EdgeS000G000082P02AtanDown
  have hBridge8 : (q11EdgeS000G000082P02AtanDown ^ 2) = N3.frac (4008501400176529) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G000082P02AtanDown ^ 2)) = N3.frac (-4008501400176529) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4008501400176529) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G000082P02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G000082P02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-4008501400176529 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G000082P02AtanDown ^ 2)) * q11EdgeS000G000082P02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G000082P02AtanDown ^ 2)) * q11EdgeS000G000082P02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G000082P02AtanDown ^ 2)) * q11EdgeS000G000082P02AtanH6)) = q11EdgeS000G000082P02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G000082P02AtanDown ^ 2) 5 0 q11EdgeS000G000082P02AtanH6 q11EdgeS000G000082P02AtanH5 q11EdgeS000G000082P02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_0cdbb3ac96a73878 : q11EdgeS000G000082P02AtanH4 = N3.frac (207784089169751787813863) (((99 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS000G000082P02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G000082P02AtanH4_exact : hsum (-q11EdgeS000G000082P02AtanDown ^ 2) 4 2 = q11EdgeS000G000082P02AtanH4 := by
  have hBridge1 : q11EdgeS000G000082P02AtanDown = N3.frac (63312727) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (63312727 : Int) * (63312727 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (4008501400176529 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS000G000082P02AtanDown * q11EdgeS000G000082P02AtanDown) = N3.frac (4008501400176529) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G000082P02AtanDown ^ 2) = (q11EdgeS000G000082P02AtanDown * q11EdgeS000G000082P02AtanDown) := pow_two q11EdgeS000G000082P02AtanDown
  have hBridge8 : (q11EdgeS000G000082P02AtanDown ^ 2) = N3.frac (4008501400176529) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G000082P02AtanDown ^ 2)) = N3.frac (-4008501400176529) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4008501400176529) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G000082P02AtanH4 = N3.frac (207784089169751787813863) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_0cdbb3ac96a73878
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G000082P02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-4008501400176529 : Int) * (1 : Int) * (((11 * 2 ^ 74 : Nat) : Int) : Int) = (-4008501400176529 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G000082P02AtanDown ^ 2)) * q11EdgeS000G000082P02AtanH5) = N3.frac (-4008501400176529) (((11 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 74 : Nat) : Int) + (-4008501400176529 : Int) * 9) * (((99 * 2 ^ 74 : Nat) : Int) : Int) = (207784089169751787813863 : Int) * 9 * ((11 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G000082P02AtanDown ^ 2)) * q11EdgeS000G000082P02AtanH5)) = N3.frac (207784089169751787813863) (((99 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (207784089169751787813863 : Int) * ((99 * 2 ^ 74 : Nat) : Int) = (207784089169751787813863 : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G000082P02AtanDown ^ 2)) * q11EdgeS000G000082P02AtanH5)) = q11EdgeS000G000082P02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G000082P02AtanDown ^ 2) 4 1 q11EdgeS000G000082P02AtanH5 q11EdgeS000G000082P02AtanH4 q11EdgeS000G000082P02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_fa41abe3d0e6b04b : q11EdgeS000G000082P02AtanH3 = N3.frac (35324374564152820456709001673935786811119028255) (((693 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS000G000082P02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G000082P02AtanH3_exact : hsum (-q11EdgeS000G000082P02AtanDown ^ 2) 3 3 = q11EdgeS000G000082P02AtanH3 := by
  have hBridge1 : q11EdgeS000G000082P02AtanDown = N3.frac (63312727) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (63312727 : Int) * (63312727 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (4008501400176529 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS000G000082P02AtanDown * q11EdgeS000G000082P02AtanDown) = N3.frac (4008501400176529) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G000082P02AtanDown ^ 2) = (q11EdgeS000G000082P02AtanDown * q11EdgeS000G000082P02AtanDown) := pow_two q11EdgeS000G000082P02AtanDown
  have hBridge8 : (q11EdgeS000G000082P02AtanDown ^ 2) = N3.frac (4008501400176529) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G000082P02AtanDown ^ 2)) = N3.frac (-4008501400176529) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4008501400176529) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G000082P02AtanH3 = N3.frac (35324374564152820456709001673935786811119028255) (((693 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_fa41abe3d0e6b04b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G000082P02AtanH4 = N3.frac (207784089169751787813863) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_0cdbb3ac96a73878
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-4008501400176529 : Int) * (207784089169751787813863 : Int) * (((99 * 2 ^ 148 : Nat) : Int) : Int) = (-832902812371354796581419888259193421527 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G000082P02AtanDown ^ 2)) * q11EdgeS000G000082P02AtanH4) = N3.frac (-832902812371354796581419888259193421527) (((99 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 148 : Nat) : Int) + (-832902812371354796581419888259193421527 : Int) * 7) * (((693 * 2 ^ 148 : Nat) : Int) : Int) = (35324374564152820456709001673935786811119028255 : Int) * 7 * ((99 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G000082P02AtanDown ^ 2)) * q11EdgeS000G000082P02AtanH4)) = N3.frac (35324374564152820456709001673935786811119028255) (((693 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (35324374564152820456709001673935786811119028255 : Int) * ((693 * 2 ^ 148 : Nat) : Int) = (35324374564152820456709001673935786811119028255 : Int) * ((693 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G000082P02AtanDown ^ 2)) * q11EdgeS000G000082P02AtanH4)) = q11EdgeS000G000082P02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G000082P02AtanDown ^ 2) 3 2 q11EdgeS000G000082P02AtanH4 q11EdgeS000G000082P02AtanH3 q11EdgeS000G000082P02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_f3ffbdd66e856a38 : q11EdgeS000G000082P02AtanH2 = N3.frac (4670810052094823840592324703316121789325993776353299998415760781542197) (((3465 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS000G000082P02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G000082P02AtanH2_exact : hsum (-q11EdgeS000G000082P02AtanDown ^ 2) 2 4 = q11EdgeS000G000082P02AtanH2 := by
  have hBridge1 : q11EdgeS000G000082P02AtanDown = N3.frac (63312727) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (63312727 : Int) * (63312727 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (4008501400176529 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS000G000082P02AtanDown * q11EdgeS000G000082P02AtanDown) = N3.frac (4008501400176529) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G000082P02AtanDown ^ 2) = (q11EdgeS000G000082P02AtanDown * q11EdgeS000G000082P02AtanDown) := pow_two q11EdgeS000G000082P02AtanDown
  have hBridge8 : (q11EdgeS000G000082P02AtanDown ^ 2) = N3.frac (4008501400176529) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G000082P02AtanDown ^ 2)) = N3.frac (-4008501400176529) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4008501400176529) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G000082P02AtanH2 = N3.frac (4670810052094823840592324703316121789325993776353299998415760781542197) (((3465 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_f3ffbdd66e856a38
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G000082P02AtanH3 = N3.frac (35324374564152820456709001673935786811119028255) (((693 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_fa41abe3d0e6b04b
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-4008501400176529 : Int) * (35324374564152820456709001673935786811119028255 : Int) * (((693 * 2 ^ 222 : Nat) : Int) : Int) = (-141597804900766747132102005844976328298970370836787087938826895 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((693 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G000082P02AtanDown ^ 2)) * q11EdgeS000G000082P02AtanH3) = N3.frac (-141597804900766747132102005844976328298970370836787087938826895) (((693 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 222 : Nat) : Int) + (-141597804900766747132102005844976328298970370836787087938826895 : Int) * 5) * (((3465 * 2 ^ 222 : Nat) : Int) : Int) = (4670810052094823840592324703316121789325993776353299998415760781542197 : Int) * 5 * ((693 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G000082P02AtanDown ^ 2)) * q11EdgeS000G000082P02AtanH3)) = N3.frac (4670810052094823840592324703316121789325993776353299998415760781542197) (((3465 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (4670810052094823840592324703316121789325993776353299998415760781542197 : Int) * ((3465 * 2 ^ 222 : Nat) : Int) = (4670810052094823840592324703316121789325993776353299998415760781542197 : Int) * ((3465 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G000082P02AtanDown ^ 2)) * q11EdgeS000G000082P02AtanH3)) = q11EdgeS000G000082P02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G000082P02AtanDown ^ 2) 2 3 q11EdgeS000G000082P02AtanH3 q11EdgeS000G000082P02AtanH2 q11EdgeS000G000082P02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_a9538ed2fb023b21 : q11EdgeS000G000082P02AtanH1 = N3.frac (147048515818697080571795697678094425747721552032317000841378095072322829779339199896951503867) (((3465 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS000G000082P02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G000082P02AtanH1_exact : hsum (-q11EdgeS000G000082P02AtanDown ^ 2) 1 5 = q11EdgeS000G000082P02AtanH1 := by
  have hBridge1 : q11EdgeS000G000082P02AtanDown = N3.frac (63312727) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (63312727 : Int) * (63312727 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (4008501400176529 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS000G000082P02AtanDown * q11EdgeS000G000082P02AtanDown) = N3.frac (4008501400176529) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G000082P02AtanDown ^ 2) = (q11EdgeS000G000082P02AtanDown * q11EdgeS000G000082P02AtanDown) := pow_two q11EdgeS000G000082P02AtanDown
  have hBridge8 : (q11EdgeS000G000082P02AtanDown ^ 2) = N3.frac (4008501400176529) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G000082P02AtanDown ^ 2)) = N3.frac (-4008501400176529) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4008501400176529) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G000082P02AtanH1 = N3.frac (147048515818697080571795697678094425747721552032317000841378095072322829779339199896951503867) (((3465 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_a9538ed2fb023b21
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G000082P02AtanH2 = N3.frac (4670810052094823840592324703316121789325993776353299998415760781542197) (((3465 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_f3ffbdd66e856a38
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-4008501400176529 : Int) * (4670810052094823840592324703316121789325993776353299998415760781542197 : Int) * (((3465 * 2 ^ 296 : Nat) : Int) : Int) = (-18722948633780707725453957560253181322635442772251418293615446570297326668580662494213 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((3465 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G000082P02AtanDown ^ 2)) * q11EdgeS000G000082P02AtanH2) = N3.frac (-18722948633780707725453957560253181322635442772251418293615446570297326668580662494213) (((3465 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 296 : Nat) : Int) + (-18722948633780707725453957560253181322635442772251418293615446570297326668580662494213 : Int) * 3) * (((3465 * 2 ^ 296 : Nat) : Int) : Int) = (147048515818697080571795697678094425747721552032317000841378095072322829779339199896951503867 : Int) * 3 * ((3465 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G000082P02AtanDown ^ 2)) * q11EdgeS000G000082P02AtanH2)) = N3.frac (147048515818697080571795697678094425747721552032317000841378095072322829779339199896951503867) (((3465 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (147048515818697080571795697678094425747721552032317000841378095072322829779339199896951503867 : Int) * ((3465 * 2 ^ 296 : Nat) : Int) = (147048515818697080571795697678094425747721552032317000841378095072322829779339199896951503867 : Int) * ((3465 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G000082P02AtanDown ^ 2)) * q11EdgeS000G000082P02AtanH2)) = q11EdgeS000G000082P02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G000082P02AtanDown ^ 2) 1 4 q11EdgeS000G000082P02AtanH2 q11EdgeS000G000082P02AtanH1 q11EdgeS000G000082P02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_85ad41a2ba3d192b : q11EdgeS000G000082P02AtanH0 = N3.frac (8333004261050622552740618377389422474176524135380325217913700558373562906283850927295207558181972319765924578306517) (((3465 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS000G000082P02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G000082P02AtanH0_exact : hsum (-q11EdgeS000G000082P02AtanDown ^ 2) 0 6 = q11EdgeS000G000082P02AtanH0 := by
  have hBridge1 : q11EdgeS000G000082P02AtanDown = N3.frac (63312727) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (63312727 : Int) * (63312727 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (4008501400176529 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS000G000082P02AtanDown * q11EdgeS000G000082P02AtanDown) = N3.frac (4008501400176529) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G000082P02AtanDown ^ 2) = (q11EdgeS000G000082P02AtanDown * q11EdgeS000G000082P02AtanDown) := pow_two q11EdgeS000G000082P02AtanDown
  have hBridge8 : (q11EdgeS000G000082P02AtanDown ^ 2) = N3.frac (4008501400176529) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G000082P02AtanDown ^ 2)) = N3.frac (-4008501400176529) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4008501400176529) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G000082P02AtanH0 = N3.frac (8333004261050622552740618377389422474176524135380325217913700558373562906283850927295207558181972319765924578306517) (((3465 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_85ad41a2ba3d192b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G000082P02AtanH1 = N3.frac (147048515818697080571795697678094425747721552032317000841378095072322829779339199896951503867) (((3465 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_a9538ed2fb023b21
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-4008501400176529 : Int) * (147048515818697080571795697678094425747721552032317000841378095072322829779339199896951503867 : Int) * (((3465 * 2 ^ 370 : Nat) : Int) : Int) = (-589444181553127721096914631592876777657354219014535080975178159868266798167464950679926928601583865826137643 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((3465 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G000082P02AtanDown ^ 2)) * q11EdgeS000G000082P02AtanH1) = N3.frac (-589444181553127721096914631592876777657354219014535080975178159868266798167464950679926928601583865826137643) (((3465 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 370 : Nat) : Int) + (-589444181553127721096914631592876777657354219014535080975178159868266798167464950679926928601583865826137643 : Int) * 1) * (((3465 * 2 ^ 370 : Nat) : Int) : Int) = (8333004261050622552740618377389422474176524135380325217913700558373562906283850927295207558181972319765924578306517 : Int) * 1 * ((3465 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G000082P02AtanDown ^ 2)) * q11EdgeS000G000082P02AtanH1)) = N3.frac (8333004261050622552740618377389422474176524135380325217913700558373562906283850927295207558181972319765924578306517) (((3465 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8333004261050622552740618377389422474176524135380325217913700558373562906283850927295207558181972319765924578306517 : Int) * ((3465 * 2 ^ 370 : Nat) : Int) = (8333004261050622552740618377389422474176524135380325217913700558373562906283850927295207558181972319765924578306517 : Int) * ((3465 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G000082P02AtanDown ^ 2)) * q11EdgeS000G000082P02AtanH1)) = q11EdgeS000G000082P02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G000082P02AtanDown ^ 2) 0 5 q11EdgeS000G000082P02AtanH1 q11EdgeS000G000082P02AtanH0 q11EdgeS000G000082P02AtanH1_exact hBridge33
theorem q11EdgeS000G000082P02AtanP0_exact : (q11EdgeS000G000082P02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G000082P02AtanP0 := by
  have hBridge1 : q11EdgeS000G000082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G000082P02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_ebafec1d9b6f1f94 : q11EdgeS000G000082P02AtanP1 = N3.frac (4008501400176529) (((1 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS000G000082P02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G000082P02AtanP1_exact : (q11EdgeS000G000082P02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G000082P02AtanP1 := by
  have hBridge1 : q11EdgeS000G000082P02AtanP1 = N3.frac (4008501400176529) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_ebafec1d9b6f1f94
  have hBridge2 : q11EdgeS000G000082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G000082P02AtanDown = N3.frac (63312727) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (63312727 : Int) * (63312727 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (4008501400176529 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS000G000082P02AtanDown * q11EdgeS000G000082P02AtanDown) = N3.frac (4008501400176529) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G000082P02AtanDown ^ 2) = (q11EdgeS000G000082P02AtanDown * q11EdgeS000G000082P02AtanDown) := pow_two q11EdgeS000G000082P02AtanDown
  have hBridge10 : (q11EdgeS000G000082P02AtanDown ^ 2) = N3.frac (4008501400176529) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (4008501400176529 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (4008501400176529 : Int) * 1 * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G000082P02AtanP0 * (q11EdgeS000G000082P02AtanDown ^ 2)) = N3.frac (4008501400176529) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4008501400176529 : Int) * ((1 * 2 ^ 74 : Nat) : Int) = (4008501400176529 : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G000082P02AtanP0 * (q11EdgeS000G000082P02AtanDown ^ 2)) = q11EdgeS000G000082P02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G000082P02AtanDown ^ 2) 0 q11EdgeS000G000082P02AtanP0 q11EdgeS000G000082P02AtanP1 q11EdgeS000G000082P02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_efa21cccc683c09b : q11EdgeS000G000082P02AtanP2 = N3.frac (16068083475217193487312362487841) (((1 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS000G000082P02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G000082P02AtanP2_exact : (q11EdgeS000G000082P02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G000082P02AtanP2 := by
  have hBridge1 : q11EdgeS000G000082P02AtanP2 = N3.frac (16068083475217193487312362487841) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_efa21cccc683c09b
  have hBridge2 : q11EdgeS000G000082P02AtanP1 = N3.frac (4008501400176529) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_ebafec1d9b6f1f94
  have hBridge3 : q11EdgeS000G000082P02AtanDown = N3.frac (63312727) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (63312727 : Int) * (63312727 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (4008501400176529 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS000G000082P02AtanDown * q11EdgeS000G000082P02AtanDown) = N3.frac (4008501400176529) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G000082P02AtanDown ^ 2) = (q11EdgeS000G000082P02AtanDown * q11EdgeS000G000082P02AtanDown) := pow_two q11EdgeS000G000082P02AtanDown
  have hBridge10 : (q11EdgeS000G000082P02AtanDown ^ 2) = N3.frac (4008501400176529) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4008501400176529 : Int) * (4008501400176529 : Int) * (((1 * 2 ^ 148 : Nat) : Int) : Int) = (16068083475217193487312362487841 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G000082P02AtanP1 * (q11EdgeS000G000082P02AtanDown ^ 2)) = N3.frac (16068083475217193487312362487841) (((1 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (16068083475217193487312362487841 : Int) * ((1 * 2 ^ 148 : Nat) : Int) = (16068083475217193487312362487841 : Int) * ((1 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G000082P02AtanP1 * (q11EdgeS000G000082P02AtanDown ^ 2)) = q11EdgeS000G000082P02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G000082P02AtanDown ^ 2) 1 q11EdgeS000G000082P02AtanP1 q11EdgeS000G000082P02AtanP2 q11EdgeS000G000082P02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_2a6d5d1e92ac3353 : q11EdgeS000G000082P02AtanP3 = N3.frac (64408935108561468105759103218939895515016083889) (((1 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS000G000082P02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G000082P02AtanP3_exact : (q11EdgeS000G000082P02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G000082P02AtanP3 := by
  have hBridge1 : q11EdgeS000G000082P02AtanP3 = N3.frac (64408935108561468105759103218939895515016083889) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_2a6d5d1e92ac3353
  have hBridge2 : q11EdgeS000G000082P02AtanP2 = N3.frac (16068083475217193487312362487841) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_efa21cccc683c09b
  have hBridge3 : q11EdgeS000G000082P02AtanDown = N3.frac (63312727) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (63312727 : Int) * (63312727 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (4008501400176529 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS000G000082P02AtanDown * q11EdgeS000G000082P02AtanDown) = N3.frac (4008501400176529) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G000082P02AtanDown ^ 2) = (q11EdgeS000G000082P02AtanDown * q11EdgeS000G000082P02AtanDown) := pow_two q11EdgeS000G000082P02AtanDown
  have hBridge10 : (q11EdgeS000G000082P02AtanDown ^ 2) = N3.frac (4008501400176529) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (16068083475217193487312362487841 : Int) * (4008501400176529 : Int) * (((1 * 2 ^ 222 : Nat) : Int) : Int) = (64408935108561468105759103218939895515016083889 : Int) * ((1 * 2 ^ 148 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G000082P02AtanP2 * (q11EdgeS000G000082P02AtanDown ^ 2)) = N3.frac (64408935108561468105759103218939895515016083889) (((1 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (64408935108561468105759103218939895515016083889 : Int) * ((1 * 2 ^ 222 : Nat) : Int) = (64408935108561468105759103218939895515016083889 : Int) * ((1 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G000082P02AtanP2 * (q11EdgeS000G000082P02AtanDown ^ 2)) = q11EdgeS000G000082P02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G000082P02AtanDown ^ 2) 2 q11EdgeS000G000082P02AtanP2 q11EdgeS000G000082P02AtanP3 q11EdgeS000G000082P02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_1382e3af58d26111 : q11EdgeS000G000082P02AtanP4 = N3.frac (258183306566547841793769960719106626419931934106944218872841281) (((1 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS000G000082P02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G000082P02AtanP4_exact : (q11EdgeS000G000082P02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G000082P02AtanP4 := by
  have hBridge1 : q11EdgeS000G000082P02AtanP4 = N3.frac (258183306566547841793769960719106626419931934106944218872841281) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_1382e3af58d26111
  have hBridge2 : q11EdgeS000G000082P02AtanP3 = N3.frac (64408935108561468105759103218939895515016083889) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_2a6d5d1e92ac3353
  have hBridge3 : q11EdgeS000G000082P02AtanDown = N3.frac (63312727) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (63312727 : Int) * (63312727 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (4008501400176529 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS000G000082P02AtanDown * q11EdgeS000G000082P02AtanDown) = N3.frac (4008501400176529) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G000082P02AtanDown ^ 2) = (q11EdgeS000G000082P02AtanDown * q11EdgeS000G000082P02AtanDown) := pow_two q11EdgeS000G000082P02AtanDown
  have hBridge10 : (q11EdgeS000G000082P02AtanDown ^ 2) = N3.frac (4008501400176529) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (64408935108561468105759103218939895515016083889 : Int) * (4008501400176529 : Int) * (((1 * 2 ^ 296 : Nat) : Int) : Int) = (258183306566547841793769960719106626419931934106944218872841281 : Int) * ((1 * 2 ^ 222 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G000082P02AtanP3 * (q11EdgeS000G000082P02AtanDown ^ 2)) = N3.frac (258183306566547841793769960719106626419931934106944218872841281) (((1 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (258183306566547841793769960719106626419931934106944218872841281 : Int) * ((1 * 2 ^ 296 : Nat) : Int) = (258183306566547841793769960719106626419931934106944218872841281 : Int) * ((1 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G000082P02AtanP3 * (q11EdgeS000G000082P02AtanDown ^ 2)) = q11EdgeS000G000082P02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G000082P02AtanDown ^ 2) 3 q11EdgeS000G000082P02AtanP3 q11EdgeS000G000082P02AtanP4 q11EdgeS000G000082P02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_eb71d709fa42d891 : q11EdgeS000G000082P02AtanP5 = N3.frac (1034928145874213057922191522784496336149357319427677815469655452879697198493649) (((1 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS000G000082P02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G000082P02AtanP5_exact : (q11EdgeS000G000082P02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G000082P02AtanP5 := by
  have hBridge1 : q11EdgeS000G000082P02AtanP5 = N3.frac (1034928145874213057922191522784496336149357319427677815469655452879697198493649) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_eb71d709fa42d891
  have hBridge2 : q11EdgeS000G000082P02AtanP4 = N3.frac (258183306566547841793769960719106626419931934106944218872841281) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_1382e3af58d26111
  have hBridge3 : q11EdgeS000G000082P02AtanDown = N3.frac (63312727) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (63312727 : Int) * (63312727 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (4008501400176529 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS000G000082P02AtanDown * q11EdgeS000G000082P02AtanDown) = N3.frac (4008501400176529) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G000082P02AtanDown ^ 2) = (q11EdgeS000G000082P02AtanDown * q11EdgeS000G000082P02AtanDown) := pow_two q11EdgeS000G000082P02AtanDown
  have hBridge10 : (q11EdgeS000G000082P02AtanDown ^ 2) = N3.frac (4008501400176529) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (258183306566547841793769960719106626419931934106944218872841281 : Int) * (4008501400176529 : Int) * (((1 * 2 ^ 370 : Nat) : Int) : Int) = (1034928145874213057922191522784496336149357319427677815469655452879697198493649 : Int) * ((1 * 2 ^ 296 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G000082P02AtanP4 * (q11EdgeS000G000082P02AtanDown ^ 2)) = N3.frac (1034928145874213057922191522784496336149357319427677815469655452879697198493649) (((1 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1034928145874213057922191522784496336149357319427677815469655452879697198493649 : Int) * ((1 * 2 ^ 370 : Nat) : Int) = (1034928145874213057922191522784496336149357319427677815469655452879697198493649 : Int) * ((1 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G000082P02AtanP4 * (q11EdgeS000G000082P02AtanDown ^ 2)) = q11EdgeS000G000082P02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G000082P02AtanDown ^ 2) 4 q11EdgeS000G000082P02AtanP4 q11EdgeS000G000082P02AtanP5 q11EdgeS000G000082P02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_38664c473a2b831c : q11EdgeS000G000082P02AtanP6 = N3.frac (4148510921818882097242414767051732009075193777750203620300304077472943059179269974361485364321) (((1 * 2 ^ 444 : Nat) : Int)) := by simp only [q11EdgeS000G000082P02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G000082P02AtanP6_exact : (q11EdgeS000G000082P02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G000082P02AtanP6 := by
  have hBridge1 : q11EdgeS000G000082P02AtanP6 = N3.frac (4148510921818882097242414767051732009075193777750203620300304077472943059179269974361485364321) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_38664c473a2b831c
  have hBridge2 : q11EdgeS000G000082P02AtanP5 = N3.frac (1034928145874213057922191522784496336149357319427677815469655452879697198493649) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_eb71d709fa42d891
  have hBridge3 : q11EdgeS000G000082P02AtanDown = N3.frac (63312727) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (63312727 : Int) * (63312727 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (4008501400176529 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS000G000082P02AtanDown * q11EdgeS000G000082P02AtanDown) = N3.frac (4008501400176529) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G000082P02AtanDown ^ 2) = (q11EdgeS000G000082P02AtanDown * q11EdgeS000G000082P02AtanDown) := pow_two q11EdgeS000G000082P02AtanDown
  have hBridge10 : (q11EdgeS000G000082P02AtanDown ^ 2) = N3.frac (4008501400176529) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1034928145874213057922191522784496336149357319427677815469655452879697198493649 : Int) * (4008501400176529 : Int) * (((1 * 2 ^ 444 : Nat) : Int) : Int) = (4148510921818882097242414767051732009075193777750203620300304077472943059179269974361485364321 : Int) * ((1 * 2 ^ 370 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G000082P02AtanP5 * (q11EdgeS000G000082P02AtanDown ^ 2)) = N3.frac (4148510921818882097242414767051732009075193777750203620300304077472943059179269974361485364321) (((1 * 2 ^ 444 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4148510921818882097242414767051732009075193777750203620300304077472943059179269974361485364321 : Int) * ((1 * 2 ^ 444 : Nat) : Int) = (4148510921818882097242414767051732009075193777750203620300304077472943059179269974361485364321 : Int) * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G000082P02AtanP5 * (q11EdgeS000G000082P02AtanDown ^ 2)) = q11EdgeS000G000082P02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G000082P02AtanDown ^ 2) 5 q11EdgeS000G000082P02AtanP5 q11EdgeS000G000082P02AtanP6 q11EdgeS000G000082P02AtanP5_exact hBridge19
def q11EdgeS000G000082P02AtanSeries : QI := ⟨((129555440459105123482687094821797881009802955099168474000713265001309921597901236916251529888070058538766805870546946446454658624171411129499128273 : Rat) / (45045 * 2 ^ 481)), ((129555440714889891731871566578003278871641995991007602894189034347049673251775904576459584750253388786324679928385957091069960853964175027466661423 : Rat) / (45045 * 2 ^ 481))⟩
def q11EdgeS000G000082P02AtanShifted : QI := ⟨((129555440459105123482687094821797881009802955099168474000713265001309921597901236916251529888070058538766805870546946446454658624171411129499128273 : Rat) / (45045 * 2 ^ 481)), ((129555440714889891731871566578003278871641995991007602894189034347049673251775904576459584750253388786324679928385957091069960853964175027466661423 : Rat) / (45045 * 2 ^ 481))⟩
def q11EdgeS000G000082P02AtanPositive : QI := ⟨((8423587329951385658502599355370182325213000611275679409473801013019926379011201404523580154426939140327404444767607395167248951728147141136077599323544113483325389 : Rat) / (859165191650390625 * 2 ^ 481)), ((8423587329956264365809563773900571044742871207456636648459204680521550982407776987411677092648175307354510725250524970413174079584467148025062700523547459127631923 : Rat) / (859165191650390625 * 2 ^ 481))⟩
def q11EdgeS000G000082P02AtanValue : QI := ⟨((1726602324397 : Rat) / 1099511627776), ((1726602324399 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_8e20e458a8a56691 : q11EdgeS000G000082P02AtanSeries.lo = N3.frac (129555440459105123482687094821797881009802955099168474000713265001309921597901236916251529888070058538766805870546946446454658624171411129499128273) (((45045 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS000G000082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_2f92b1878e0cddc9 : q11EdgeS000G000082P02AtanSeries.hi = N3.frac (129555440714889891731871566578003278871641995991007602894189034347049673251775904576459584750253388786324679928385957091069960853964175027466661423) (((45045 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS000G000082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G000082P02AtanSeries_exact : atser q11EdgeS000G000082P02AtanRatio = q11EdgeS000G000082P02AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G000082P02AtanRatio q11EdgeS000G000082P02AtanDown q11EdgeS000G000082P02AtanUp q11EdgeS000G000082P02AtanH0 q11EdgeS000G000082P02AtanP6 q11EdgeS000G000082P02AtanSeries
    q11EdgeS000G000082P02AtanDown_exact q11EdgeS000G000082P02AtanUp_exact q11EdgeS000G000082P02AtanH0_exact q11EdgeS000G000082P02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G000082P02AtanDown = N3.frac (63312727) (137438953472) := rfl
  have hBridge5 : q11EdgeS000G000082P02AtanUp = N3.frac (506501817) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G000082P02AtanH0 = N3.frac (8333004261050622552740618377389422474176524135380325217913700558373562906283850927295207558181972319765924578306517) (((3465 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_85ad41a2ba3d192b
  have hBridge7 : q11EdgeS000G000082P02AtanP6 = N3.frac (4148510921818882097242414767051732009075193777750203620300304077472943059179269974361485364321) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_38664c473a2b831c
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt10 : (0 : Int) * 137438953472 ≤ (63312727 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 63312727 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G000082P02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (63312727 : Int) * (8333004261050622552740618377389422474176524135380325217913700558373562906283850927295207558181972319765924578306517 : Int) * (((3465 * 2 ^ 407 : Nat) : Int) : Int) = (527585223869734798861709873138839477795202822392245571692985633012052952302876038268538324539511829802896686728910633141859 : Int) * 137438953472 * ((3465 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G000082P02AtanDown * q11EdgeS000G000082P02AtanH0) = N3.frac (527585223869734798861709873138839477795202822392245571692985633012052952302876038268538324539511829802896686728910633141859) (((3465 * 2 ^ 407 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (63312727 : Int) * (4148510921818882097242414767051732009075193777750203620300304077472943059179269974361485364321 : Int) * (((1 * 2 ^ 481 : Nat) : Int) : Int) = (262653539449637225667896458967114903567739266122797316006484810074031293792361963946045722185751013367 : Int) * 137438953472 * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G000082P02AtanDown * q11EdgeS000G000082P02AtanP6) = N3.frac (262653539449637225667896458967114903567739266122797316006484810074031293792361963946045722185751013367) (((1 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (262653539449637225667896458967114903567739266122797316006484810074031293792361963946045722185751013367 : Int) * 1 * (((13 * 2 ^ 481 : Nat) : Int) : Int) = (262653539449637225667896458967114903567739266122797316006484810074031293792361963946045722185751013367 : Int) * ((1 * 2 ^ 481 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G000082P02AtanDown * q11EdgeS000G000082P02AtanP6) / (13 : Rat)) = N3.frac (262653539449637225667896458967114903567739266122797316006484810074031293792361963946045722185751013367) (((13 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((527585223869734798861709873138839477795202822392245571692985633012052952302876038268538324539511829802896686728910633141859 : Int) * ((13 * 2 ^ 481 : Nat) : Int) - (262653539449637225667896458967114903567739266122797316006484810074031293792361963946045722185751013367 : Int) * ((3465 * 2 ^ 407 : Nat) : Int)) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (129555440459105123482687094821797881009802955099168474000713265001309921597901236916251529888070058538766805870546946446454658624171411129499128273 : Int) * ((3465 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G000082P02AtanDown * q11EdgeS000G000082P02AtanH0) - ((q11EdgeS000G000082P02AtanDown * q11EdgeS000G000082P02AtanP6) / (13 : Rat))) = N3.frac (129555440459105123482687094821797881009802955099168474000713265001309921597901236916251529888070058538766805870546946446454658624171411129499128273) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((527585223869734798861709873138839477795202822392245571692985633012052952302876038268538324539511829802896686728910633141859 : Int) * ((13 * 2 ^ 481 : Nat) : Int) + (262653539449637225667896458967114903567739266122797316006484810074031293792361963946045722185751013367 : Int) * ((3465 * 2 ^ 407 : Nat) : Int)) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (129555440459105123482687094821797881009804775288196859986687143523770563704182961349365760873469983478500618907412927514864804721026158384021761583 : Int) * ((3465 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G000082P02AtanDown * q11EdgeS000G000082P02AtanH0) + ((q11EdgeS000G000082P02AtanDown * q11EdgeS000G000082P02AtanP6) / (13 : Rat))) = N3.frac (129555440459105123482687094821797881009804775288196859986687143523770563704182961349365760873469983478500618907412927514864804721026158384021761583) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((506501817 : Int) * 137438953472 - (63312727 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge43 : (q11EdgeS000G000082P02AtanUp - q11EdgeS000G000082P02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((129555440459105123482687094821797881009804775288196859986687143523770563704182961349365760873469983478500618907412927514864804721026158384021761583 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 481 : Nat) : Int)) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (129555440714889891731871566578003278871641995991007602894189034347049673251775904576459584750253388786324679928385957091069960853964175027466661423 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G000082P02AtanDown * q11EdgeS000G000082P02AtanH0) + ((q11EdgeS000G000082P02AtanDown * q11EdgeS000G000082P02AtanP6) / (13 : Rat))) + (q11EdgeS000G000082P02AtanUp - q11EdgeS000G000082P02AtanDown)) = N3.frac (129555440714889891731871566578003278871641995991007602894189034347049673251775904576459584750253388786324679928385957091069960853964175027466661423) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G000082P02AtanSeries.lo = N3.frac (129555440459105123482687094821797881009802955099168474000713265001309921597901236916251529888070058538766805870546946446454658624171411129499128273) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_8e20e458a8a56691
  have hBridge52 : q11EdgeS000G000082P02AtanSeries.hi = N3.frac (129555440714889891731871566578003278871641995991007602894189034347049673251775904576459584750253388786324679928385957091069960853964175027466661423) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_2f92b1878e0cddc9
  have hInt53 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (129555440459105123482687094821797881009802955099168474000713265001309921597901236916251529888070058538766805870546946446454658624171411129499128273 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) = (129555440459105123482687094821797881009802955099168474000713265001309921597901236916251529888070058538766805870546946446454658624171411129499128273 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G000082P02AtanDown * q11EdgeS000G000082P02AtanH0) - ((q11EdgeS000G000082P02AtanDown * q11EdgeS000G000082P02AtanP6) / (13 : Rat))) = q11EdgeS000G000082P02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (129555440714889891731871566578003278871641995991007602894189034347049673251775904576459584750253388786324679928385957091069960853964175027466661423 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) = (129555440714889891731871566578003278871641995991007602894189034347049673251775904576459584750253388786324679928385957091069960853964175027466661423 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G000082P02AtanDown * q11EdgeS000G000082P02AtanH0) + ((q11EdgeS000G000082P02AtanDown * q11EdgeS000G000082P02AtanP6) / (13 : Rat))) + (q11EdgeS000G000082P02AtanUp - q11EdgeS000G000082P02AtanDown)) = q11EdgeS000G000082P02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_7fe031b22ba35116 : q11EdgeS000G000082P02AtanShifted.lo = N3.frac (129555440459105123482687094821797881009802955099168474000713265001309921597901236916251529888070058538766805870546946446454658624171411129499128273) (((45045 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS000G000082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_6e16bf14c951c209 : q11EdgeS000G000082P02AtanShifted.hi = N3.frac (129555440714889891731871566578003278871641995991007602894189034347049673251775904576459584750253388786324679928385957091069960853964175027466661423) (((45045 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS000G000082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G000082P02AtanShifted_exact : atanS q11EdgeS000G000082P02AtanReduced = q11EdgeS000G000082P02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G000082P02AtanReduced q11EdgeS000G000082P02AtanRatio q11EdgeS000G000082P02AtanIndex q11EdgeS000G000082P02AtanSeries q11EdgeS000G000082P02AtanShifted
    q11EdgeS000G000082P02AtanIndex_exact q11EdgeS000G000082P02AtanRatio_exact q11EdgeS000G000082P02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G000082P02AtanSeries.lo = N3.frac (129555440459105123482687094821797881009802955099168474000713265001309921597901236916251529888070058538766805870546946446454658624171411129499128273) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_8e20e458a8a56691
  have hBridge5 : q11EdgeS000G000082P02AtanSeries.hi = N3.frac (129555440714889891731871566578003278871641995991007602894189034347049673251775904576459584750253388786324679928385957091069960853964175027466661423) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_2f92b1878e0cddc9
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) + (129555440459105123482687094821797881009802955099168474000713265001309921597901236916251529888070058538766805870546946446454658624171411129499128273 : Int) * 1) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (129555440459105123482687094821797881009802955099168474000713265001309921597901236916251529888070058538766805870546946446454658624171411129499128273 : Int) * 1 * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G000082P02AtanSeries.lo) = N3.frac (129555440459105123482687094821797881009802955099168474000713265001309921597901236916251529888070058538766805870546946446454658624171411129499128273) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) + (129555440714889891731871566578003278871641995991007602894189034347049673251775904576459584750253388786324679928385957091069960853964175027466661423 : Int) * 1) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (129555440714889891731871566578003278871641995991007602894189034347049673251775904576459584750253388786324679928385957091069960853964175027466661423 : Int) * 1 * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G000082P02AtanSeries.hi) = N3.frac (129555440714889891731871566578003278871641995991007602894189034347049673251775904576459584750253388786324679928385957091069960853964175027466661423) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G000082P02AtanShifted.lo = N3.frac (129555440459105123482687094821797881009802955099168474000713265001309921597901236916251529888070058538766805870546946446454658624171411129499128273) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_7fe031b22ba35116
  have hBridge17 : q11EdgeS000G000082P02AtanShifted.hi = N3.frac (129555440714889891731871566578003278871641995991007602894189034347049673251775904576459584750253388786324679928385957091069960853964175027466661423) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_6e16bf14c951c209
  have hInt18 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (129555440459105123482687094821797881009802955099168474000713265001309921597901236916251529888070058538766805870546946446454658624171411129499128273 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) = (129555440459105123482687094821797881009802955099168474000713265001309921597901236916251529888070058538766805870546946446454658624171411129499128273 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G000082P02AtanSeries.lo) = q11EdgeS000G000082P02AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (129555440714889891731871566578003278871641995991007602894189034347049673251775904576459584750253388786324679928385957091069960853964175027466661423 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) = (129555440714889891731871566578003278871641995991007602894189034347049673251775904576459584750253388786324679928385957091069960853964175027466661423 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G000082P02AtanSeries.hi) = q11EdgeS000G000082P02AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G000082P02AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_6486f7e975ad0b8a : q11EdgeS000G000082P02AtanPositive.lo = N3.frac (8423587329951385658502599355370182325213000611275679409473801013019926379011201404523580154426939140327404444767607395167248951728147141136077599323544113483325389) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS000G000082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_acb0af9a63699637 : q11EdgeS000G000082P02AtanPositive.hi = N3.frac (8423587329956264365809563773900571044742871207456636648459204680521550982407776987411677092648175307354510725250524970413174079584467148025062700523547459127631923) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS000G000082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G000082P02AtanPositive_exact : atanP q11EdgeS000G000082P02AtanMagnitude = q11EdgeS000G000082P02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G000082P02AtanMagnitude q11EdgeS000G000082P02AtanReduced q11EdgeS000G000082P02AtanShifted q11EdgeS000G000082P02AtanPositive
    q11EdgeS000G000082P02AtanReduced_exact q11EdgeS000G000082P02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G000082P02AtanMagnitude = N3.frac (381279980875223310149) (175640710000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (175640710000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 175640709999999999 rfl
  have hInt7 : (1 : Int) * 175640710000000000 < (381279980875223310149 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 381104340165223310148 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G000082P02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G000082P02AtanShifted.lo = N3.frac (129555440459105123482687094821797881009802955099168474000713265001309921597901236916251529888070058538766805870546946446454658624171411129499128273) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_7fe031b22ba35116
  have hBridge24 : q11EdgeS000G000082P02AtanShifted.hi = N3.frac (129555440714889891731871566578003278871641995991007602894189034347049673251775904576459584750253388786324679928385957091069960853964175027466661423) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_6e16bf14c951c209
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) - (129555440714889891731871566578003278871641995991007602894189034347049673251775904576459584750253388786324679928385957091069960853964175027466661423 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) = (8423587329951385658502599355370182325213000611275679409473801013019926379011201404523580154426939140327404444767607395167248951728147141136077599323544113483325389 : Int) * 100000000000000000000 * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G000082P02AtanShifted.hi) = N3.frac (8423587329951385658502599355370182325213000611275679409473801013019926379011201404523580154426939140327404444767607395167248951728147141136077599323544113483325389) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) - (129555440459105123482687094821797881009802955099168474000713265001309921597901236916251529888070058538766805870546946446454658624171411129499128273 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) = (8423587329956264365809563773900571044742871207456636648459204680521550982407776987411677092648175307354510725250524970413174079584467148025062700523547459127631923 : Int) * 200000000000000000000 * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G000082P02AtanShifted.lo) = N3.frac (8423587329956264365809563773900571044742871207456636648459204680521550982407776987411677092648175307354510725250524970413174079584467148025062700523547459127631923) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G000082P02AtanPositive.lo = N3.frac (8423587329951385658502599355370182325213000611275679409473801013019926379011201404523580154426939140327404444767607395167248951728147141136077599323544113483325389) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_6486f7e975ad0b8a
  have hBridge46 : q11EdgeS000G000082P02AtanPositive.hi = N3.frac (8423587329956264365809563773900571044742871207456636648459204680521550982407776987411677092648175307354510725250524970413174079584467148025062700523547459127631923) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_acb0af9a63699637
  have hInt47 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (8423587329951385658502599355370182325213000611275679409473801013019926379011201404523580154426939140327404444767607395167248951728147141136077599323544113483325389 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) = (8423587329951385658502599355370182325213000611275679409473801013019926379011201404523580154426939140327404444767607395167248951728147141136077599323544113483325389 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G000082P02AtanShifted.hi) = q11EdgeS000G000082P02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (8423587329956264365809563773900571044742871207456636648459204680521550982407776987411677092648175307354510725250524970413174079584467148025062700523547459127631923 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) = (8423587329956264365809563773900571044742871207456636648459204680521550982407776987411677092648175307354510725250524970413174079584467148025062700523547459127631923 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G000082P02AtanShifted.lo) = q11EdgeS000G000082P02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G000082P02AtanValue_exact : atanI q11EdgeS000G000082P02AtanArgument = q11EdgeS000G000082P02AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G000082P02AtanArgument q11EdgeS000G000082P02AtanMagnitude q11EdgeS000G000082P02AtanPositive q11EdgeS000G000082P02AtanValue
    q11EdgeS000G000082P02AtanMagnitude_exact q11EdgeS000G000082P02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G000082P02AtanArgument = N3.frac (381279980875223310149) (175640710000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (175640710000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 175640709999999999 rfl
  have hInt7 : (0 : Int) * 175640710000000000 ≤ (381279980875223310149 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 381279980875223310149 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G000082P02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G000082P02AtanPositive.lo = N3.frac (8423587329951385658502599355370182325213000611275679409473801013019926379011201404523580154426939140327404444767607395167248951728147141136077599323544113483325389) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_6486f7e975ad0b8a
  have hBridge10 : q11EdgeS000G000082P02AtanPositive.hi = N3.frac (8423587329956264365809563773900571044742871207456636648459204680521550982407776987411677092648175307354510725250524970413174079584467148025062700523547459127631923) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_acb0af9a63699637
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1726602324397 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) ≤ (8423587329951385658502599355370182325213000611275679409473801013019926379011201404523580154426939140327404444767607395167248951728147141136077599323544113483325389 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 3467334198980654945290597764778904375529443620789347660390628434542784196194365545395220670293985374431277022237580246450591153391284370732055097393967892858404864 rfl
  have hInt13 : (8423587329951385658502599355370182325213000611275679409473801013019926379011201404523580154426939140327404444767607395167248951728147141136077599323544113483325389 : Int) * 1099511627776 < ((1726602324397 : Int)+1) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1896861184052482187834098860588572135183965930310186393047585876916752164551497123913220049787153077751279286980397709494441121407053215160501702606032107141595135 rfl
  have hBridge14 : (rdn q11EdgeS000G000082P02AtanPositive.lo) = N3.frac (1726602324397) 1099511627776 := root129_rdn_cert (1726602324397 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1726602324399 : Int)-1) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) < (8423587329956264365809563773900571044742871207456636648459204680521550982407776987411677092648175307354510725250524970413174079584467148025062700523547459127631923 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 3467334228470630931826939871727768526379896960381646766103952928142485440955978674599867969109492090974243233305703130828891102256489129867267803411404597911093247 rfl
  have hInt17 : (8423587329956264365809563773900571044742871207456636648459204680521550982407776987411677092648175307354510725250524970413174079584467148025062700523547459127631923 : Int) * 1099511627776 ≤ (1726602324399 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1896861154562506201297756753639707984333512590717887287334261383317050919789883994708572750971646361208313075912274825116141172541848456025288996588595402088906752 rfl
  have hBridge18 : (rup q11EdgeS000G000082P02AtanPositive.hi) = N3.frac (1726602324399) 1099511627776 := root129_rup_cert (1726602324399 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G000082P02AtanValue.lo = N3.frac (1726602324397) (1099511627776) := rfl
  have hBridge20 : q11EdgeS000G000082P02AtanValue.hi = N3.frac (1726602324399) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1726602324397 : Int) * 1099511627776 = (1726602324397 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G000082P02AtanPositive.lo) = q11EdgeS000G000082P02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1726602324399 : Int) * 1099511627776 = (1726602324399 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G000082P02AtanPositive.hi) = q11EdgeS000G000082P02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G000082P02 : EV := ⟨⟨((-185537076079 : Rat) / 274877906944), ((-92768538039 : Rat) / 137438953472)⟩, ⟨((1418846210803 : Rat) / 2199023255552), ((709423105403 : Rat) / 1099511627776)⟩, ⟨((1726602324397 : Rat) / 1099511627776), ((1726602324399 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS000G000082P02AtU_exact : edge q11EdgeS000G000082P02U q11EdgeS000G000082Y = q11EdgeS000G000082P02 := by
  refine q11Edge082_exact q11EdgeS000G000082P02U q11EdgeS000G000082Y q11EdgeS000G000082P02LogArgument q11EdgeS000G000082P02AtanArgument q11EdgeS000G000082P02LogValue q11EdgeS000G000082P02AtanValue q11EdgeS000G000082P02
    q11EdgeS000G000082P02LogArgument_exact q11EdgeS000G000082P02AtanArgument_exact q11EdgeS000G000082P02LogValue_exact q11EdgeS000G000082P02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G000082P02U = N3.frac (381279980875223310149) (200000029413683005000) := rfl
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
  have hInt17 : 0 < (200000029413683005000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 200000029413683004999 rfl
  have hInt18 : (0 : Int) * 200000029413683005000 ≤ (381279980875223310149 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 381279980875223310149 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G000082P02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (40000005882736601 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40000005882736600 rfl
  have hInt22 : (0 : Int) * 40000005882736601 ≤ (35128142000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 35128142000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G000082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G000082P02LogValue.lo = N3.frac (1418846210803) (1099511627776) := rfl
  have hBridge25 : q11EdgeS000G000082P02LogValue.hi = N3.frac (709423105403) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1418846210803 : Int) * (2199023255552 : Int) = (1418846210803 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G000082P02LogValue.lo) = N3.frac (1418846210803) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (709423105403 : Int) * (1099511627776 : Int) = (709423105403 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G000082P02LogValue.hi) = N3.frac (709423105403) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G000082P02AtanValue.lo = N3.frac (1726602324397) (1099511627776) := rfl
  have hBridge37 : q11EdgeS000G000082P02AtanValue.hi = N3.frac (1726602324399) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1418846210803 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-780177044749 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G000082P02LogValue.lo) - (1 : Rat)) = N3.frac (-780177044749) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (200000029413683005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (439804715791772959429634293760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (381279980875223310149 : Int) * (-780177044749 : Int) * (439804715791772959429634293760000 : Int) = (-297465888701186960627484278857601 : Int) * 200000029413683005000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS000G000082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G000082P02LogValue.lo) - (1 : Rat))) = N3.frac (-297465888701186960627484278857601) (439804715791772959429634293760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (40000005882736601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (343597434212322624554401792 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (35128142000000 : Int) * (1726602324397 : Int) * (343597434212322624554401792 : Int) = (473846340851155315421875 : Int) * 40000005882736601 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS000G000082Y * q11EdgeS000G000082P02AtanValue.lo) = N3.frac (473846340851155315421875) (343597434212322624554401792) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (439804715791772959429634293760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (343597434212322624554401792 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (33831131983982535340741099520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-297465888701186960627484278857601 : Int) * 343597434212322624554401792 + (473846340851155315421875 : Int) * 439804715791772959429634293760000) * (33831131983982535340741099520000 : Int) = (-22835335798838267832595713758277 : Int) * 439804715791772959429634293760000 * 343597434212322624554401792 := rfl
  have hBridge57 : ((q11EdgeS000G000082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G000082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS000G000082Y * q11EdgeS000G000082P02AtanValue.lo)) = N3.frac (-22835335798838267832595713758277) (33831131983982535340741099520000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((709423105403 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-390088522373 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G000082P02LogValue.hi) - (1 : Rat)) = N3.frac (-390088522373) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (200000029413683005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (219902357895886479714817146880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (381279980875223310149 : Int) * (-390088522373 : Int) * (219902357895886479714817146880000 : Int) = (-148732944350021560342429304463577 : Int) * 200000029413683005000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS000G000082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G000082P02LogValue.hi) - (1 : Rat))) = N3.frac (-148732944350021560342429304463577) (219902357895886479714817146880000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (40000005882736601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (343597434212322624554401792 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (35128142000000 : Int) * (1726602324399 : Int) * (343597434212322624554401792 : Int) = (473846340851704192640625 : Int) * 40000005882736601 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS000G000082Y * q11EdgeS000G000082P02AtanValue.hi) = N3.frac (473846340851704192640625) (343597434212322624554401792) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (219902357895886479714817146880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (343597434212322624554401792 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (219902357895886479714817146880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-148732944350021560342429304463577 : Int) * 343597434212322624554401792 + (473846340851704192640625 : Int) * 219902357895886479714817146880000) * (219902357895886479714817146880000 : Int) = (-148429682691876469659139304463577 : Int) * 219902357895886479714817146880000 * 343597434212322624554401792 := rfl
  have hBridge77 : ((q11EdgeS000G000082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G000082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS000G000082Y * q11EdgeS000G000082P02AtanValue.hi)) = N3.frac (-148429682691876469659139304463577) (219902357895886479714817146880000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (33831131983982535340741099520000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-742148304316 : Int) * 33831131983982535340741099520000 ≤ (-22835335798838267832595713758277 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11202321311977573853698665218048 rfl
  have hInt80 : (-22835335798838267832595713758277 : Int) * 1099511627776 < ((-742148304316 : Int)+1) * 33831131983982535340741099520000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22628810672004961487042434301951 rfl
  have hBridge81 : (rdn ((q11EdgeS000G000082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G000082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS000G000082Y * q11EdgeS000G000082P02AtanValue.lo))) = N3.frac (-742148304316) 1099511627776 := root129_rdn_cert (-742148304316 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (219902357895886479714817146880000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-742148304312 : Int)-1) * 219902357895886479714817146880000 < (-148429682691876469659139304463577 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 42326911461884851960648719925247 rfl
  have hInt84 : (-148429682691876469659139304463577 : Int) * 1099511627776 ≤ (-742148304312 : Int) * 219902357895886479714817146880000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 177575446434001627754168426954752 rfl
  have hBridge85 : (rup ((q11EdgeS000G000082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G000082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS000G000082Y * q11EdgeS000G000082P02AtanValue.hi))) = N3.frac (-742148304312) 1099511627776 := root129_rup_cert (-742148304312 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G000082P02.g.lo = N3.frac (-185537076079) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-742148304316 : Int) * 274877906944 = (-185537076079 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G000082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G000082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS000G000082Y * q11EdgeS000G000082P02AtanValue.lo))) = q11EdgeS000G000082P02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G000082P02.g.hi = N3.frac (-92768538039) (137438953472) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-742148304312 : Int) * 137438953472 = (-92768538039 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G000082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G000082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS000G000082Y * q11EdgeS000G000082P02AtanValue.hi))) = q11EdgeS000G000082P02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G000082P02.l.lo = N3.frac (1418846210803) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1418846210803 : Int) * 2199023255552 = (1418846210803 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G000082P02LogValue.lo) = q11EdgeS000G000082P02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G000082P02.l.hi = N3.frac (709423105403) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (709423105403 : Int) * 1099511627776 = (709423105403 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G000082P02LogValue.hi) = q11EdgeS000G000082P02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G000082P02.a.lo = N3.frac (1726602324397) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1726602324397 : Int) * 1099511627776 = (1726602324397 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS000G000082P02AtanValue.lo = q11EdgeS000G000082P02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G000082P02.a.hi = N3.frac (1726602324399) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1726602324399 : Int) * 1099511627776 = (1726602324399 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS000G000082P02AtanValue.hi = q11EdgeS000G000082P02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G000082P02_exact : edge (q11EdgeS000G000082X - pinnedEdge 2) q11EdgeS000G000082Y = q11EdgeS000G000082P02 := by
  rw [q11EdgeS000G000082P02U_exact]
  exact q11EdgeS000G000082P02AtU_exact

end Li2Lean.P0.Q11Data
end
