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
def q11EdgeS000G000082P01U : Rat := ((203139992275966842887 : Rat) / 100000014706841502500)
def q11EdgeS000G000082P01LogArgument : Rat := ((41265864174294620914843572181018142494769 : Rat) / 10000002941368516791186979656457506250000)
def q11EdgeS000G000082P01AtanArgument : Rat := ((29019998896566691841 : Rat) / 12545765000000000)
theorem q11EdgeS000G000082P01U_exact : q11EdgeS000G000082X - pinnedEdge 1 = q11EdgeS000G000082P01U := by
  have hBridge1 : q11EdgeS000G000082X = N3.frac (481279995582064812649) (200000029413683005000) := rfl
  have hBridge2 : pinnedEdge 1 = N3.frac (12) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200000029413683005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (100000014706841502500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((481279995582064812649 : Int) * 32 - (12 : Int) * 200000029413683005000) * (100000014706841502500 : Int) = (203139992275966842887 : Int) * 200000029413683005000 * 32 := rfl
  have hBridge7 : (q11EdgeS000G000082X - pinnedEdge 1) = N3.frac (203139992275966842887) (100000014706841502500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G000082P01U = N3.frac (203139992275966842887) (100000014706841502500) := rfl
  have hInt9 : (100000014706841502500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (100000014706841502500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (203139992275966842887 : Int) * 100000014706841502500 = (203139992275966842887 : Int) * 100000014706841502500 := rfl
  have hBridge12 : (q11EdgeS000G000082X - pinnedEdge 1) = q11EdgeS000G000082P01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G000082P01LogArgument_exact : q11EdgeS000G000082P01U ^ 2 + q11EdgeS000G000082Y ^ 2 = q11EdgeS000G000082P01LogArgument := by
  have hBridge1 : q11EdgeS000G000082P01U = N3.frac (203139992275966842887) (100000014706841502500) := rfl
  have hInt2 : (100000014706841502500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (100000014706841502500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (10000002941368516791186979656457506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (203139992275966842887 : Int) * (203139992275966842887 : Int) * (10000002941368516791186979656457506250000 : Int) = (41265856461879868588818572181018142494769 : Int) * 100000014706841502500 * 100000014706841502500 := rfl
  have hBridge6 : (q11EdgeS000G000082P01U * q11EdgeS000G000082P01U) = N3.frac (41265856461879868588818572181018142494769) (10000002941368516791186979656457506250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G000082P01U ^ 2) = (q11EdgeS000G000082P01U * q11EdgeS000G000082P01U) := pow_two q11EdgeS000G000082P01U
  have hBridge8 : (q11EdgeS000G000082P01U ^ 2) = N3.frac (41265856461879868588818572181018142494769) (10000002941368516791186979656457506250000) := hBridge7.trans hBridge6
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
  have hInt20 : ((41265856461879868588818572181018142494769 : Int) * 1600000470618962686589916745033201 + (1233986360372164000000000000 : Int) * 10000002941368516791186979656457506250000) * (10000002941368516791186979656457506250000 : Int) = (41265864174294620914843572181018142494769 : Int) * 10000002941368516791186979656457506250000 * 1600000470618962686589916745033201 := rfl
  have hBridge21 : ((q11EdgeS000G000082P01U ^ 2) + (q11EdgeS000G000082Y ^ 2)) = N3.frac (41265864174294620914843572181018142494769) (10000002941368516791186979656457506250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G000082P01LogArgument = N3.frac (41265864174294620914843572181018142494769) (10000002941368516791186979656457506250000) := rfl
  have hInt23 : (10000002941368516791186979656457506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (10000002941368516791186979656457506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (41265864174294620914843572181018142494769 : Int) * 10000002941368516791186979656457506250000 = (41265864174294620914843572181018142494769 : Int) * 10000002941368516791186979656457506250000 := rfl
  have hBridge26 : ((q11EdgeS000G000082P01U ^ 2) + (q11EdgeS000G000082Y ^ 2)) = q11EdgeS000G000082P01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G000082P01AtanArgument_exact : q11EdgeS000G000082P01U / q11EdgeS000G000082Y = q11EdgeS000G000082P01AtanArgument := by
  have hBridge1 : q11EdgeS000G000082P01U = N3.frac (203139992275966842887) (100000014706841502500) := rfl
  have hBridge2 : q11EdgeS000G000082Y = N3.frac (35128142000000) (40000005882736601) := rfl
  have hInt3 : (100000014706841502500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (40000005882736601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (12545765000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (35128142000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (203139992275966842887 : Int) * 40000005882736601 * (12545765000000000 : Int) = (29019998896566691841 : Int) * 100000014706841502500 * (35128142000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G000082P01U / q11EdgeS000G000082Y) = N3.frac (29019998896566691841) (12545765000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G000082P01AtanArgument = N3.frac (29019998896566691841) (12545765000000000) := rfl
  have hInt10 : (12545765000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (12545765000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (29019998896566691841 : Int) * 12545765000000000 = (29019998896566691841 : Int) * 12545765000000000 := rfl
  have hBridge13 : (q11EdgeS000G000082P01U / q11EdgeS000G000082Y) = q11EdgeS000G000082P01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G000082P01LogK : Int := 2
def q11EdgeS000G000082P01LogDown : Rat := ((1134307103605 : Rat) / 1099511627776)
def q11EdgeS000G000082P01LogUp : Rat := ((567153551803 : Rat) / 549755813888)
def q11EdgeS000G000082P01LogY : Rat := ((34795475829 : Rat) / 2233818731381)
theorem q11EdgeS000G000082P01LogK_exact : logRed q11EdgeS000G000082P01LogArgument = q11EdgeS000G000082P01LogK := by
  have hBridge1 : q11EdgeS000G000082P01LogArgument = N3.frac (41265864174294620914843572181018142494769) (10000002941368516791186979656457506250000) := rfl
  have hInt2 : (10000002941368516791186979656457506250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (2156486472042541387784445731487843959329 : Int) * 41265864174294620914843572181018142494769 + (-8898925167399298660628695509486001633141 : Int) * 10000002941368516791186979656457506250000 = 1 := rfl
  have hBridge4 : q11EdgeS000G000082P01LogArgument.num = (41265864174294620914843572181018142494769 : Int) ∧ q11EdgeS000G000082P01LogArgument.den = (10000002941368516791186979656457506250000 : Nat) := N3.canonical hInt2 (2156486472042541387784445731487843959329) (-8898925167399298660628695509486001633141) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 134 ≤ 41265864174294620914843572181018142494769 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (41265864174294620914843572181018142494769 : Nat) < 2 ^ (134 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 41265864174294620914843572181018142494769 = 134 := N3.log2 hInt5 hInt6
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
  have hInt21 : (41265864174294620914843572181018142494769 : Int) * 1 * (40000011765474067164747918625830025000000 : Int) = (41265864174294620914843572181018142494769 : Int) * 10000002941368516791186979656457506250000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS000G000082P01LogArgument / pow2z (2 : Int)) = N3.frac (41265864174294620914843572181018142494769) (40000011765474067164747918625830025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt41 : (41265864174294620914843572181018142494769 : Int) * 3 ≤ (4 : Int) * 40000011765474067164747918625830025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 36202454539012405914460957960265672515693 rfl
  have hBridge42 : (q11EdgeS000G000082P01LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (40000011765474067164747918625830025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40000011765474067164747918625830024999999 rfl
  have hInt45 : (2 : Int) * 40000011765474067164747918625830025000000 ≤ (41265864174294620914843572181018142494769 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 43797568991935728415034879291394377484307 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G000082P01LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (134 : Int) - 132 = 2 := rfl
  have he : (Nat.log2 q11EdgeS000G000082P01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G000082P01LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 41265864174294620914843572181018142494769 : Int) - (Nat.log2 10000002941368516791186979656457506250000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS000G000082P01LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS000G000082P01LogDown_exact : rdn (q11EdgeS000G000082P01LogArgument / pow2z q11EdgeS000G000082P01LogK) = q11EdgeS000G000082P01LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G000082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G000082P01LogK]
  have hBridge8 : pow2z q11EdgeS000G000082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G000082P01LogArgument = N3.frac (41265864174294620914843572181018142494769) (10000002941368516791186979656457506250000) := rfl
  have hInt10 : (10000002941368516791186979656457506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (40000011765474067164747918625830025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (41265864174294620914843572181018142494769 : Int) * 1 * (40000011765474067164747918625830025000000 : Int) = (41265864174294620914843572181018142494769 : Int) * 10000002941368516791186979656457506250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G000082P01LogArgument / pow2z q11EdgeS000G000082P01LogK) = N3.frac (41265864174294620914843572181018142494769) (40000011765474067164747918625830025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (40000011765474067164747918625830025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1134307103605 : Int) * 40000011765474067164747918625830025000000 ≤ (41265864174294620914843572181018142494769 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1189153296064392744320986616640630103744 rfl
  have hInt18 : (41265864174294620914843572181018142494769 : Int) * 1099511627776 < ((1134307103605 : Int)+1) * 40000011765474067164747918625830025000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 38810858469409674420426932009189394896255 rfl
  have hBridge19 : (rdn (q11EdgeS000G000082P01LogArgument / pow2z q11EdgeS000G000082P01LogK)) = N3.frac (1134307103605) 1099511627776 := root129_rdn_cert (1134307103605 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G000082P01LogDown = N3.frac (1134307103605) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1134307103605 : Int) * 1099511627776 = (1134307103605 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G000082P01LogArgument / pow2z q11EdgeS000G000082P01LogK)) = q11EdgeS000G000082P01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G000082P01LogUp_exact : rup (q11EdgeS000G000082P01LogArgument / pow2z q11EdgeS000G000082P01LogK) = q11EdgeS000G000082P01LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G000082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G000082P01LogK]
  have hBridge8 : pow2z q11EdgeS000G000082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G000082P01LogArgument = N3.frac (41265864174294620914843572181018142494769) (10000002941368516791186979656457506250000) := rfl
  have hInt10 : (10000002941368516791186979656457506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (40000011765474067164747918625830025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (41265864174294620914843572181018142494769 : Int) * 1 * (40000011765474067164747918625830025000000 : Int) = (41265864174294620914843572181018142494769 : Int) * 10000002941368516791186979656457506250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G000082P01LogArgument / pow2z q11EdgeS000G000082P01LogK) = N3.frac (41265864174294620914843572181018142494769) (40000011765474067164747918625830025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (40000011765474067164747918625830025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1134307103606 : Int)-1) * 40000011765474067164747918625830025000000 < (41265864174294620914843572181018142494769 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1189153296064392744320986616640630103743 rfl
  have hInt18 : (41265864174294620914843572181018142494769 : Int) * 1099511627776 ≤ (1134307103606 : Int) * 40000011765474067164747918625830025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 38810858469409674420426932009189394896256 rfl
  have hBridge19 : (rup (q11EdgeS000G000082P01LogArgument / pow2z q11EdgeS000G000082P01LogK)) = N3.frac (1134307103606) 1099511627776 := root129_rup_cert (1134307103606 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G000082P01LogUp = N3.frac (567153551803) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1134307103606 : Int) * 549755813888 = (567153551803 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G000082P01LogArgument / pow2z q11EdgeS000G000082P01LogK)) = q11EdgeS000G000082P01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G000082P01LogY_exact : logCoordinate q11EdgeS000G000082P01LogDown = q11EdgeS000G000082P01LogY := by
  have hBridge1 : q11EdgeS000G000082P01LogDown = N3.frac (1134307103605) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1134307103605 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (34795475829 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS000G000082P01LogDown - (1 : Rat)) = N3.frac (34795475829) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1134307103605 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2233818731381 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS000G000082P01LogDown + (1 : Rat)) = N3.frac (2233818731381) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2233818731381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2233818731381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (34795475829 : Int) * 1099511627776 * (2233818731381 : Int) = (34795475829 : Int) * 1099511627776 * (2233818731381 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G000082P01LogDown - (1 : Rat)) / (q11EdgeS000G000082P01LogDown + (1 : Rat))) = N3.frac (34795475829) (2233818731381) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G000082P01LogDown = ((q11EdgeS000G000082P01LogDown - (1 : Rat)) / (q11EdgeS000G000082P01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G000082P01LogDown = N3.frac (34795475829) (2233818731381) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G000082P01LogY = N3.frac (34795475829) (2233818731381) := rfl
  have hInt23 : (2233818731381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2233818731381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (34795475829 : Int) * 2233818731381 = (34795475829 : Int) * 2233818731381 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G000082P01LogDown = q11EdgeS000G000082P01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G000082P01LogH0 : Rat := ((1191173824030142859768834842987098625272154531876380588480141984048018354595844577418071960062331149611391205597808467875538732 : Rat) / 1191077478473106190357751745597236568966430532589237178747370031855107853807843515656171821129394380486311190690998607737943385)
def q11EdgeS000G000082P01LogH1 : Rat := ((238730213818567055487195369750890455020232358566831546050947783686620347968223202034652388797307916801 : Rat) / 716086375713448230179692386901498778890648677911114520768170592344497959515866217452089637621915208355)
def q11EdgeS000G000082P01LogH2 : Rat := ((9568713911476629924567627349231942092685882370217287993690007743611748938592 : Rat) / 47835277697913232115703608922640275203371354000671935293215602597104043798185)
def q11EdgeS000G000082P01LogH3 : Rat := ((273946883847621708050074995794930066356409294076551 : Rat) / 1917266299186344357656624281955637145162245391593917)
def q11EdgeS000G000082P01LogH4 : Rat := ((54900303897598321284973940 : Rat) / 494004666342193403182548939)
def q11EdgeS000G000082P01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G000082P01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G000082P01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G000082P01LogP1 : Rat := ((1210725138166523237241 : Rat) / 4989946124668620234167161)
def q11EdgeS000G000082P01LogP2 : Rat := ((1465855360188346782805362917057222369292081 : Rat) / 24899562327095381268267847817605677209899290799921)
def q11EdgeS000G000082P01LogP3 : Rat := ((1774747933496174844509514622650864655522065377206295317585588521 : Rat) / 124247474540034369131697685513351364164600919482264766995365201550919594281)
def q11EdgeS000G000082P01LogP4 : Rat := ((2148731936992907882263468648020260225665723593208396586371401557867953294605089310561 : Rat) / 619988204080907558597136265715583358346881972217415169496251595103461436810273781343800552053606241)
def q11EdgeS000G000082P01LogP5 : Rat := ((2601523771298559498885909294645621474256887657790181306867016871508632187346823587659922435086542529802201 : Rat) / 3093707736293782312617537001551263815497222162569447217525636446376903516384009131574472262673751637626782313483113266851801)
def q11EdgeS000G000082P01LogP6 : Rat := ((3149730227448943048645904427089835069179713552708077915418068532969436646148906413344178549925118270023213662485426229926967441 : Rat) / 15437434929576488767231141356831314551082139340910107343264135449981474852806613457013552472588124643852968607265523377985593188204430324741647906961)
theorem q11EdgeS000G000082P01LogH6_exact : hsum (q11EdgeS000G000082P01LogY ^ 2) 6 0 = q11EdgeS000G000082P01LogH6 := by
  have hBridge1 : q11EdgeS000G000082P01LogY = N3.frac (34795475829) (2233818731381) := rfl
  have hInt2 : (2233818731381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2233818731381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4989946124668620234167161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34795475829 : Int) * (34795475829 : Int) * (4989946124668620234167161 : Int) = (1210725138166523237241 : Int) * 2233818731381 * 2233818731381 := rfl
  have hBridge6 : (q11EdgeS000G000082P01LogY * q11EdgeS000G000082P01LogY) = N3.frac (1210725138166523237241) (4989946124668620234167161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G000082P01LogY ^ 2) = (q11EdgeS000G000082P01LogY * q11EdgeS000G000082P01LogY) := pow_two q11EdgeS000G000082P01LogY
  have hBridge8 : (q11EdgeS000G000082P01LogY ^ 2) = N3.frac (1210725138166523237241) (4989946124668620234167161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G000082P01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G000082P01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G000082P01LogH5_exact : hsum (q11EdgeS000G000082P01LogY ^ 2) 5 1 = q11EdgeS000G000082P01LogH5 := by
  have hBridge1 : q11EdgeS000G000082P01LogY = N3.frac (34795475829) (2233818731381) := rfl
  have hInt2 : (2233818731381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2233818731381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4989946124668620234167161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34795475829 : Int) * (34795475829 : Int) * (4989946124668620234167161 : Int) = (1210725138166523237241 : Int) * 2233818731381 * 2233818731381 := rfl
  have hBridge6 : (q11EdgeS000G000082P01LogY * q11EdgeS000G000082P01LogY) = N3.frac (1210725138166523237241) (4989946124668620234167161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G000082P01LogY ^ 2) = (q11EdgeS000G000082P01LogY * q11EdgeS000G000082P01LogY) := pow_two q11EdgeS000G000082P01LogY
  have hBridge8 : (q11EdgeS000G000082P01LogY ^ 2) = N3.frac (1210725138166523237241) (4989946124668620234167161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G000082P01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G000082P01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4989946124668620234167161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1210725138166523237241 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4989946124668620234167161 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G000082P01LogY ^ 2) * q11EdgeS000G000082P01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G000082P01LogY ^ 2) * q11EdgeS000G000082P01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G000082P01LogY ^ 2) * q11EdgeS000G000082P01LogH6)) = q11EdgeS000G000082P01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G000082P01LogY ^ 2) 5 0 q11EdgeS000G000082P01LogH6 q11EdgeS000G000082P01LogH5 q11EdgeS000G000082P01LogH6_exact hBridge32
theorem q11EdgeS000G000082P01LogH4_exact : hsum (q11EdgeS000G000082P01LogY ^ 2) 4 2 = q11EdgeS000G000082P01LogH4 := by
  have hBridge1 : q11EdgeS000G000082P01LogY = N3.frac (34795475829) (2233818731381) := rfl
  have hInt2 : (2233818731381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2233818731381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4989946124668620234167161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34795475829 : Int) * (34795475829 : Int) * (4989946124668620234167161 : Int) = (1210725138166523237241 : Int) * 2233818731381 * 2233818731381 := rfl
  have hBridge6 : (q11EdgeS000G000082P01LogY * q11EdgeS000G000082P01LogY) = N3.frac (1210725138166523237241) (4989946124668620234167161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G000082P01LogY ^ 2) = (q11EdgeS000G000082P01LogY * q11EdgeS000G000082P01LogY) := pow_two q11EdgeS000G000082P01LogY
  have hBridge8 : (q11EdgeS000G000082P01LogY ^ 2) = N3.frac (1210725138166523237241) (4989946124668620234167161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G000082P01LogH4 = N3.frac (54900303897598321284973940) (494004666342193403182548939) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G000082P01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4989946124668620234167161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (54889407371354822575838771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1210725138166523237241 : Int) * (1 : Int) * (54889407371354822575838771 : Int) = (1210725138166523237241 : Int) * 4989946124668620234167161 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G000082P01LogY ^ 2) * q11EdgeS000G000082P01LogH5) = N3.frac (1210725138166523237241) (54889407371354822575838771) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (54889407371354822575838771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (494004666342193403182548939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 54889407371354822575838771 + (1210725138166523237241 : Int) * 9) * (494004666342193403182548939 : Int) = (54900303897598321284973940 : Int) * 9 * 54889407371354822575838771 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G000082P01LogY ^ 2) * q11EdgeS000G000082P01LogH5)) = N3.frac (54900303897598321284973940) (494004666342193403182548939) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (494004666342193403182548939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (494004666342193403182548939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (54900303897598321284973940 : Int) * 494004666342193403182548939 = (54900303897598321284973940 : Int) * 494004666342193403182548939 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G000082P01LogY ^ 2) * q11EdgeS000G000082P01LogH5)) = q11EdgeS000G000082P01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G000082P01LogY ^ 2) 4 1 q11EdgeS000G000082P01LogH5 q11EdgeS000G000082P01LogH4 q11EdgeS000G000082P01LogH5_exact hBridge32
theorem q11EdgeS000G000082P01LogH3_exact : hsum (q11EdgeS000G000082P01LogY ^ 2) 3 3 = q11EdgeS000G000082P01LogH3 := by
  have hBridge1 : q11EdgeS000G000082P01LogY = N3.frac (34795475829) (2233818731381) := rfl
  have hInt2 : (2233818731381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2233818731381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4989946124668620234167161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34795475829 : Int) * (34795475829 : Int) * (4989946124668620234167161 : Int) = (1210725138166523237241 : Int) * 2233818731381 * 2233818731381 := rfl
  have hBridge6 : (q11EdgeS000G000082P01LogY * q11EdgeS000G000082P01LogY) = N3.frac (1210725138166523237241) (4989946124668620234167161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G000082P01LogY ^ 2) = (q11EdgeS000G000082P01LogY * q11EdgeS000G000082P01LogY) := pow_two q11EdgeS000G000082P01LogY
  have hBridge8 : (q11EdgeS000G000082P01LogY ^ 2) = N3.frac (1210725138166523237241) (4989946124668620234167161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G000082P01LogH3 = N3.frac (273946883847621708050074995794930066356409294076551) (1917266299186344357656624281955637145162245391593917) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G000082P01LogH4 = N3.frac (54900303897598321284973940) (494004666342193403182548939) := rfl
  have hInt19 : (4989946124668620234167161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (494004666342193403182548939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (273895185598049193950946325993662449308892198799131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1210725138166523237241 : Int) * (54900303897598321284973940 : Int) * (273895185598049193950946325993662449308892198799131 : Int) = (7385464224644871304095685895373863931013611060 : Int) * 4989946124668620234167161 * 494004666342193403182548939 := rfl
  have hBridge23 : ((q11EdgeS000G000082P01LogY ^ 2) * q11EdgeS000G000082P01LogH4) = N3.frac (7385464224644871304095685895373863931013611060) (273895185598049193950946325993662449308892198799131) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (273895185598049193950946325993662449308892198799131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1917266299186344357656624281955637145162245391593917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 273895185598049193950946325993662449308892198799131 + (7385464224644871304095685895373863931013611060 : Int) * 7) * (1917266299186344357656624281955637145162245391593917 : Int) = (273946883847621708050074995794930066356409294076551 : Int) * 7 * 273895185598049193950946325993662449308892198799131 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G000082P01LogY ^ 2) * q11EdgeS000G000082P01LogH4)) = N3.frac (273946883847621708050074995794930066356409294076551) (1917266299186344357656624281955637145162245391593917) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1917266299186344357656624281955637145162245391593917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1917266299186344357656624281955637145162245391593917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (273946883847621708050074995794930066356409294076551 : Int) * 1917266299186344357656624281955637145162245391593917 = (273946883847621708050074995794930066356409294076551 : Int) * 1917266299186344357656624281955637145162245391593917 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G000082P01LogY ^ 2) * q11EdgeS000G000082P01LogH4)) = q11EdgeS000G000082P01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G000082P01LogY ^ 2) 3 2 q11EdgeS000G000082P01LogH4 q11EdgeS000G000082P01LogH3 q11EdgeS000G000082P01LogH4_exact hBridge32
theorem q11EdgeS000G000082P01LogH2_exact : hsum (q11EdgeS000G000082P01LogY ^ 2) 2 4 = q11EdgeS000G000082P01LogH2 := by
  have hBridge1 : q11EdgeS000G000082P01LogY = N3.frac (34795475829) (2233818731381) := rfl
  have hInt2 : (2233818731381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2233818731381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4989946124668620234167161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34795475829 : Int) * (34795475829 : Int) * (4989946124668620234167161 : Int) = (1210725138166523237241 : Int) * 2233818731381 * 2233818731381 := rfl
  have hBridge6 : (q11EdgeS000G000082P01LogY * q11EdgeS000G000082P01LogY) = N3.frac (1210725138166523237241) (4989946124668620234167161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G000082P01LogY ^ 2) = (q11EdgeS000G000082P01LogY * q11EdgeS000G000082P01LogY) := pow_two q11EdgeS000G000082P01LogY
  have hBridge8 : (q11EdgeS000G000082P01LogY ^ 2) = N3.frac (1210725138166523237241) (4989946124668620234167161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G000082P01LogH2 = N3.frac (9568713911476629924567627349231942092685882370217287993690007743611748938592) (47835277697913232115703608922640275203371354000671935293215602597104043798185) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G000082P01LogH3 = N3.frac (273946883847621708050074995794930066356409294076551) (1917266299186344357656624281955637145162245391593917) := rfl
  have hInt19 : (4989946124668620234167161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1917266299186344357656624281955637145162245391593917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9567055539582646423140721784528055040674270800134387058643120519420808759637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1210725138166523237241 : Int) * (273946883847621708050074995794930066356409294076551 : Int) * (9567055539582646423140721784528055040674270800134387058643120519420808759637 : Int) = (331674378796700285381112940777410402322314016580187009377444838188035791 : Int) * 4989946124668620234167161 * 1917266299186344357656624281955637145162245391593917 := rfl
  have hBridge23 : ((q11EdgeS000G000082P01LogY ^ 2) * q11EdgeS000G000082P01LogH3) = N3.frac (331674378796700285381112940777410402322314016580187009377444838188035791) (9567055539582646423140721784528055040674270800134387058643120519420808759637) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9567055539582646423140721784528055040674270800134387058643120519420808759637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (47835277697913232115703608922640275203371354000671935293215602597104043798185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 9567055539582646423140721784528055040674270800134387058643120519420808759637 + (331674378796700285381112940777410402322314016580187009377444838188035791 : Int) * 5) * (47835277697913232115703608922640275203371354000671935293215602597104043798185 : Int) = (9568713911476629924567627349231942092685882370217287993690007743611748938592 : Int) * 5 * 9567055539582646423140721784528055040674270800134387058643120519420808759637 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G000082P01LogY ^ 2) * q11EdgeS000G000082P01LogH3)) = N3.frac (9568713911476629924567627349231942092685882370217287993690007743611748938592) (47835277697913232115703608922640275203371354000671935293215602597104043798185) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (47835277697913232115703608922640275203371354000671935293215602597104043798185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (47835277697913232115703608922640275203371354000671935293215602597104043798185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (9568713911476629924567627349231942092685882370217287993690007743611748938592 : Int) * 47835277697913232115703608922640275203371354000671935293215602597104043798185 = (9568713911476629924567627349231942092685882370217287993690007743611748938592 : Int) * 47835277697913232115703608922640275203371354000671935293215602597104043798185 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G000082P01LogY ^ 2) * q11EdgeS000G000082P01LogH3)) = q11EdgeS000G000082P01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G000082P01LogY ^ 2) 2 3 q11EdgeS000G000082P01LogH3 q11EdgeS000G000082P01LogH2 q11EdgeS000G000082P01LogH3_exact hBridge32
theorem q11EdgeS000G000082P01LogH1_exact : hsum (q11EdgeS000G000082P01LogY ^ 2) 1 5 = q11EdgeS000G000082P01LogH1 := by
  have hBridge1 : q11EdgeS000G000082P01LogY = N3.frac (34795475829) (2233818731381) := rfl
  have hInt2 : (2233818731381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2233818731381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4989946124668620234167161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34795475829 : Int) * (34795475829 : Int) * (4989946124668620234167161 : Int) = (1210725138166523237241 : Int) * 2233818731381 * 2233818731381 := rfl
  have hBridge6 : (q11EdgeS000G000082P01LogY * q11EdgeS000G000082P01LogY) = N3.frac (1210725138166523237241) (4989946124668620234167161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G000082P01LogY ^ 2) = (q11EdgeS000G000082P01LogY * q11EdgeS000G000082P01LogY) := pow_two q11EdgeS000G000082P01LogY
  have hBridge8 : (q11EdgeS000G000082P01LogY ^ 2) = N3.frac (1210725138166523237241) (4989946124668620234167161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G000082P01LogH1 = N3.frac (238730213818567055487195369750890455020232358566831546050947783686620347968223202034652388797307916801) (716086375713448230179692386901498778890648677911114520768170592344497959515866217452089637621915208355) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G000082P01LogH2 = N3.frac (9568713911476629924567627349231942092685882370217287993690007743611748938592) (47835277697913232115703608922640275203371354000671935293215602597104043798185) := rfl
  have hInt19 : (4989946124668620234167161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (47835277697913232115703608922640275203371354000671935293215602597104043798185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (238695458571149410059897462300499592963549559303704840256056864114832653171955405817363212540638402785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1210725138166523237241 : Int) * (9568713911476629924567627349231942092685882370217287993690007743611748938592 : Int) * (238695458571149410059897462300499592963549559303704840256056864114832653171955405817363212540638402785 : Int) = (11585082472548475765969150130287352227599754375568598296973190595898265422598739096392085556504672 : Int) * 4989946124668620234167161 * 47835277697913232115703608922640275203371354000671935293215602597104043798185 := rfl
  have hBridge23 : ((q11EdgeS000G000082P01LogY ^ 2) * q11EdgeS000G000082P01LogH2) = N3.frac (11585082472548475765969150130287352227599754375568598296973190595898265422598739096392085556504672) (238695458571149410059897462300499592963549559303704840256056864114832653171955405817363212540638402785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (238695458571149410059897462300499592963549559303704840256056864114832653171955405817363212540638402785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (716086375713448230179692386901498778890648677911114520768170592344497959515866217452089637621915208355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 238695458571149410059897462300499592963549559303704840256056864114832653171955405817363212540638402785 + (11585082472548475765969150130287352227599754375568598296973190595898265422598739096392085556504672 : Int) * 3) * (716086375713448230179692386901498778890648677911114520768170592344497959515866217452089637621915208355 : Int) = (238730213818567055487195369750890455020232358566831546050947783686620347968223202034652388797307916801 : Int) * 3 * 238695458571149410059897462300499592963549559303704840256056864114832653171955405817363212540638402785 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G000082P01LogY ^ 2) * q11EdgeS000G000082P01LogH2)) = N3.frac (238730213818567055487195369750890455020232358566831546050947783686620347968223202034652388797307916801) (716086375713448230179692386901498778890648677911114520768170592344497959515866217452089637621915208355) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (716086375713448230179692386901498778890648677911114520768170592344497959515866217452089637621915208355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (716086375713448230179692386901498778890648677911114520768170592344497959515866217452089637621915208355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (238730213818567055487195369750890455020232358566831546050947783686620347968223202034652388797307916801 : Int) * 716086375713448230179692386901498778890648677911114520768170592344497959515866217452089637621915208355 = (238730213818567055487195369750890455020232358566831546050947783686620347968223202034652388797307916801 : Int) * 716086375713448230179692386901498778890648677911114520768170592344497959515866217452089637621915208355 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G000082P01LogY ^ 2) * q11EdgeS000G000082P01LogH2)) = q11EdgeS000G000082P01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G000082P01LogY ^ 2) 1 4 q11EdgeS000G000082P01LogH2 q11EdgeS000G000082P01LogH1 q11EdgeS000G000082P01LogH2_exact hBridge32
theorem q11EdgeS000G000082P01LogH0_exact : hsum (q11EdgeS000G000082P01LogY ^ 2) 0 6 = q11EdgeS000G000082P01LogH0 := by
  have hBridge1 : q11EdgeS000G000082P01LogY = N3.frac (34795475829) (2233818731381) := rfl
  have hInt2 : (2233818731381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2233818731381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4989946124668620234167161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34795475829 : Int) * (34795475829 : Int) * (4989946124668620234167161 : Int) = (1210725138166523237241 : Int) * 2233818731381 * 2233818731381 := rfl
  have hBridge6 : (q11EdgeS000G000082P01LogY * q11EdgeS000G000082P01LogY) = N3.frac (1210725138166523237241) (4989946124668620234167161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G000082P01LogY ^ 2) = (q11EdgeS000G000082P01LogY * q11EdgeS000G000082P01LogY) := pow_two q11EdgeS000G000082P01LogY
  have hBridge8 : (q11EdgeS000G000082P01LogY ^ 2) = N3.frac (1210725138166523237241) (4989946124668620234167161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G000082P01LogH0 = N3.frac (1191173824030142859768834842987098625272154531876380588480141984048018354595844577418071960062331149611391205597808467875538732) (1191077478473106190357751745597236568966430532589237178747370031855107853807843515656171821129394380486311190690998607737943385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G000082P01LogH1 = N3.frac (238730213818567055487195369750890455020232358566831546050947783686620347968223202034652388797307916801) (716086375713448230179692386901498778890648677911114520768170592344497959515866217452089637621915208355) := rfl
  have hInt19 : (4989946124668620234167161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (716086375713448230179692386901498778890648677911114520768170592344497959515866217452089637621915208355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1191077478473106190357751745597236568966430532589237178747370031855107853807843515656171821129394380486311190690998607737943385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1210725138166523237241 : Int) * (238730213818567055487195369750890455020232358566831546050947783686620347968223202034652388797307916801 : Int) * (1191077478473106190357751745597236568966430532589237178747370031855107853807843515656171821129394380486311190690998607737943385 : Int) = (96345557036669411083097389862056305723999287143409732771952192910500788001061761900138932936769125080014906809860137595347 : Int) * 4989946124668620234167161 * 716086375713448230179692386901498778890648677911114520768170592344497959515866217452089637621915208355 := rfl
  have hBridge23 : ((q11EdgeS000G000082P01LogY ^ 2) * q11EdgeS000G000082P01LogH1) = N3.frac (96345557036669411083097389862056305723999287143409732771952192910500788001061761900138932936769125080014906809860137595347) (1191077478473106190357751745597236568966430532589237178747370031855107853807843515656171821129394380486311190690998607737943385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1191077478473106190357751745597236568966430532589237178747370031855107853807843515656171821129394380486311190690998607737943385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1191077478473106190357751745597236568966430532589237178747370031855107853807843515656171821129394380486311190690998607737943385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1191077478473106190357751745597236568966430532589237178747370031855107853807843515656171821129394380486311190690998607737943385 + (96345557036669411083097389862056305723999287143409732771952192910500788001061761900138932936769125080014906809860137595347 : Int) * 1) * (1191077478473106190357751745597236568966430532589237178747370031855107853807843515656171821129394380486311190690998607737943385 : Int) = (1191173824030142859768834842987098625272154531876380588480141984048018354595844577418071960062331149611391205597808467875538732 : Int) * 1 * 1191077478473106190357751745597236568966430532589237178747370031855107853807843515656171821129394380486311190690998607737943385 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G000082P01LogY ^ 2) * q11EdgeS000G000082P01LogH1)) = N3.frac (1191173824030142859768834842987098625272154531876380588480141984048018354595844577418071960062331149611391205597808467875538732) (1191077478473106190357751745597236568966430532589237178747370031855107853807843515656171821129394380486311190690998607737943385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1191077478473106190357751745597236568966430532589237178747370031855107853807843515656171821129394380486311190690998607737943385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1191077478473106190357751745597236568966430532589237178747370031855107853807843515656171821129394380486311190690998607737943385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1191173824030142859768834842987098625272154531876380588480141984048018354595844577418071960062331149611391205597808467875538732 : Int) * 1191077478473106190357751745597236568966430532589237178747370031855107853807843515656171821129394380486311190690998607737943385 = (1191173824030142859768834842987098625272154531876380588480141984048018354595844577418071960062331149611391205597808467875538732 : Int) * 1191077478473106190357751745597236568966430532589237178747370031855107853807843515656171821129394380486311190690998607737943385 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G000082P01LogY ^ 2) * q11EdgeS000G000082P01LogH1)) = q11EdgeS000G000082P01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G000082P01LogY ^ 2) 0 5 q11EdgeS000G000082P01LogH1 q11EdgeS000G000082P01LogH0 q11EdgeS000G000082P01LogH1_exact hBridge32
theorem q11EdgeS000G000082P01LogP0_exact : (q11EdgeS000G000082P01LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G000082P01LogP0 := by
  have hBridge1 : q11EdgeS000G000082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G000082P01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G000082P01LogP1_exact : (q11EdgeS000G000082P01LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G000082P01LogP1 := by
  have hBridge1 : q11EdgeS000G000082P01LogP1 = N3.frac (1210725138166523237241) (4989946124668620234167161) := rfl
  have hBridge2 : q11EdgeS000G000082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G000082P01LogY = N3.frac (34795475829) (2233818731381) := rfl
  have hInt4 : (2233818731381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2233818731381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4989946124668620234167161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (34795475829 : Int) * (34795475829 : Int) * (4989946124668620234167161 : Int) = (1210725138166523237241 : Int) * 2233818731381 * 2233818731381 := rfl
  have hBridge8 : (q11EdgeS000G000082P01LogY * q11EdgeS000G000082P01LogY) = N3.frac (1210725138166523237241) (4989946124668620234167161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G000082P01LogY ^ 2) = (q11EdgeS000G000082P01LogY * q11EdgeS000G000082P01LogY) := pow_two q11EdgeS000G000082P01LogY
  have hBridge10 : (q11EdgeS000G000082P01LogY ^ 2) = N3.frac (1210725138166523237241) (4989946124668620234167161) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4989946124668620234167161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4989946124668620234167161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (1210725138166523237241 : Int) * (4989946124668620234167161 : Int) = (1210725138166523237241 : Int) * 1 * 4989946124668620234167161 := rfl
  have hBridge15 : (q11EdgeS000G000082P01LogP0 * (q11EdgeS000G000082P01LogY ^ 2)) = N3.frac (1210725138166523237241) (4989946124668620234167161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4989946124668620234167161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4989946124668620234167161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1210725138166523237241 : Int) * 4989946124668620234167161 = (1210725138166523237241 : Int) * 4989946124668620234167161 := rfl
  have hBridge19 : (q11EdgeS000G000082P01LogP0 * (q11EdgeS000G000082P01LogY ^ 2)) = q11EdgeS000G000082P01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G000082P01LogY ^ 2) 0 q11EdgeS000G000082P01LogP0 q11EdgeS000G000082P01LogP1 q11EdgeS000G000082P01LogP0_exact hBridge19
theorem q11EdgeS000G000082P01LogP2_exact : (q11EdgeS000G000082P01LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G000082P01LogP2 := by
  have hBridge1 : q11EdgeS000G000082P01LogP2 = N3.frac (1465855360188346782805362917057222369292081) (24899562327095381268267847817605677209899290799921) := rfl
  have hBridge2 : q11EdgeS000G000082P01LogP1 = N3.frac (1210725138166523237241) (4989946124668620234167161) := rfl
  have hBridge3 : q11EdgeS000G000082P01LogY = N3.frac (34795475829) (2233818731381) := rfl
  have hInt4 : (2233818731381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2233818731381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4989946124668620234167161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (34795475829 : Int) * (34795475829 : Int) * (4989946124668620234167161 : Int) = (1210725138166523237241 : Int) * 2233818731381 * 2233818731381 := rfl
  have hBridge8 : (q11EdgeS000G000082P01LogY * q11EdgeS000G000082P01LogY) = N3.frac (1210725138166523237241) (4989946124668620234167161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G000082P01LogY ^ 2) = (q11EdgeS000G000082P01LogY * q11EdgeS000G000082P01LogY) := pow_two q11EdgeS000G000082P01LogY
  have hBridge10 : (q11EdgeS000G000082P01LogY ^ 2) = N3.frac (1210725138166523237241) (4989946124668620234167161) := hBridge9.trans hBridge8
  have hInt11 : (4989946124668620234167161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4989946124668620234167161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (24899562327095381268267847817605677209899290799921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1210725138166523237241 : Int) * (1210725138166523237241 : Int) * (24899562327095381268267847817605677209899290799921 : Int) = (1465855360188346782805362917057222369292081 : Int) * 4989946124668620234167161 * 4989946124668620234167161 := rfl
  have hBridge15 : (q11EdgeS000G000082P01LogP1 * (q11EdgeS000G000082P01LogY ^ 2)) = N3.frac (1465855360188346782805362917057222369292081) (24899562327095381268267847817605677209899290799921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (24899562327095381268267847817605677209899290799921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (24899562327095381268267847817605677209899290799921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1465855360188346782805362917057222369292081 : Int) * 24899562327095381268267847817605677209899290799921 = (1465855360188346782805362917057222369292081 : Int) * 24899562327095381268267847817605677209899290799921 := rfl
  have hBridge19 : (q11EdgeS000G000082P01LogP1 * (q11EdgeS000G000082P01LogY ^ 2)) = q11EdgeS000G000082P01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G000082P01LogY ^ 2) 1 q11EdgeS000G000082P01LogP1 q11EdgeS000G000082P01LogP2 q11EdgeS000G000082P01LogP1_exact hBridge19
theorem q11EdgeS000G000082P01LogP3_exact : (q11EdgeS000G000082P01LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G000082P01LogP3 := by
  have hBridge1 : q11EdgeS000G000082P01LogP3 = N3.frac (1774747933496174844509514622650864655522065377206295317585588521) (124247474540034369131697685513351364164600919482264766995365201550919594281) := rfl
  have hBridge2 : q11EdgeS000G000082P01LogP2 = N3.frac (1465855360188346782805362917057222369292081) (24899562327095381268267847817605677209899290799921) := rfl
  have hBridge3 : q11EdgeS000G000082P01LogY = N3.frac (34795475829) (2233818731381) := rfl
  have hInt4 : (2233818731381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2233818731381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4989946124668620234167161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (34795475829 : Int) * (34795475829 : Int) * (4989946124668620234167161 : Int) = (1210725138166523237241 : Int) * 2233818731381 * 2233818731381 := rfl
  have hBridge8 : (q11EdgeS000G000082P01LogY * q11EdgeS000G000082P01LogY) = N3.frac (1210725138166523237241) (4989946124668620234167161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G000082P01LogY ^ 2) = (q11EdgeS000G000082P01LogY * q11EdgeS000G000082P01LogY) := pow_two q11EdgeS000G000082P01LogY
  have hBridge10 : (q11EdgeS000G000082P01LogY ^ 2) = N3.frac (1210725138166523237241) (4989946124668620234167161) := hBridge9.trans hBridge8
  have hInt11 : (24899562327095381268267847817605677209899290799921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4989946124668620234167161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (124247474540034369131697685513351364164600919482264766995365201550919594281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1465855360188346782805362917057222369292081 : Int) * (1210725138166523237241 : Int) * (124247474540034369131697685513351364164600919482264766995365201550919594281 : Int) = (1774747933496174844509514622650864655522065377206295317585588521 : Int) * 24899562327095381268267847817605677209899290799921 * 4989946124668620234167161 := rfl
  have hBridge15 : (q11EdgeS000G000082P01LogP2 * (q11EdgeS000G000082P01LogY ^ 2)) = N3.frac (1774747933496174844509514622650864655522065377206295317585588521) (124247474540034369131697685513351364164600919482264766995365201550919594281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (124247474540034369131697685513351364164600919482264766995365201550919594281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (124247474540034369131697685513351364164600919482264766995365201550919594281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1774747933496174844509514622650864655522065377206295317585588521 : Int) * 124247474540034369131697685513351364164600919482264766995365201550919594281 = (1774747933496174844509514622650864655522065377206295317585588521 : Int) * 124247474540034369131697685513351364164600919482264766995365201550919594281 := rfl
  have hBridge19 : (q11EdgeS000G000082P01LogP2 * (q11EdgeS000G000082P01LogY ^ 2)) = q11EdgeS000G000082P01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G000082P01LogY ^ 2) 2 q11EdgeS000G000082P01LogP2 q11EdgeS000G000082P01LogP3 q11EdgeS000G000082P01LogP2_exact hBridge19
theorem q11EdgeS000G000082P01LogP4_exact : (q11EdgeS000G000082P01LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G000082P01LogP4 := by
  have hBridge1 : q11EdgeS000G000082P01LogP4 = N3.frac (2148731936992907882263468648020260225665723593208396586371401557867953294605089310561) (619988204080907558597136265715583358346881972217415169496251595103461436810273781343800552053606241) := rfl
  have hBridge2 : q11EdgeS000G000082P01LogP3 = N3.frac (1774747933496174844509514622650864655522065377206295317585588521) (124247474540034369131697685513351364164600919482264766995365201550919594281) := rfl
  have hBridge3 : q11EdgeS000G000082P01LogY = N3.frac (34795475829) (2233818731381) := rfl
  have hInt4 : (2233818731381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2233818731381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4989946124668620234167161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (34795475829 : Int) * (34795475829 : Int) * (4989946124668620234167161 : Int) = (1210725138166523237241 : Int) * 2233818731381 * 2233818731381 := rfl
  have hBridge8 : (q11EdgeS000G000082P01LogY * q11EdgeS000G000082P01LogY) = N3.frac (1210725138166523237241) (4989946124668620234167161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G000082P01LogY ^ 2) = (q11EdgeS000G000082P01LogY * q11EdgeS000G000082P01LogY) := pow_two q11EdgeS000G000082P01LogY
  have hBridge10 : (q11EdgeS000G000082P01LogY ^ 2) = N3.frac (1210725138166523237241) (4989946124668620234167161) := hBridge9.trans hBridge8
  have hInt11 : (124247474540034369131697685513351364164600919482264766995365201550919594281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4989946124668620234167161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (619988204080907558597136265715583358346881972217415169496251595103461436810273781343800552053606241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1774747933496174844509514622650864655522065377206295317585588521 : Int) * (1210725138166523237241 : Int) * (619988204080907558597136265715583358346881972217415169496251595103461436810273781343800552053606241 : Int) = (2148731936992907882263468648020260225665723593208396586371401557867953294605089310561 : Int) * 124247474540034369131697685513351364164600919482264766995365201550919594281 * 4989946124668620234167161 := rfl
  have hBridge15 : (q11EdgeS000G000082P01LogP3 * (q11EdgeS000G000082P01LogY ^ 2)) = N3.frac (2148731936992907882263468648020260225665723593208396586371401557867953294605089310561) (619988204080907558597136265715583358346881972217415169496251595103461436810273781343800552053606241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (619988204080907558597136265715583358346881972217415169496251595103461436810273781343800552053606241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (619988204080907558597136265715583358346881972217415169496251595103461436810273781343800552053606241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2148731936992907882263468648020260225665723593208396586371401557867953294605089310561 : Int) * 619988204080907558597136265715583358346881972217415169496251595103461436810273781343800552053606241 = (2148731936992907882263468648020260225665723593208396586371401557867953294605089310561 : Int) * 619988204080907558597136265715583358346881972217415169496251595103461436810273781343800552053606241 := rfl
  have hBridge19 : (q11EdgeS000G000082P01LogP3 * (q11EdgeS000G000082P01LogY ^ 2)) = q11EdgeS000G000082P01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G000082P01LogY ^ 2) 3 q11EdgeS000G000082P01LogP3 q11EdgeS000G000082P01LogP4 q11EdgeS000G000082P01LogP3_exact hBridge19
theorem q11EdgeS000G000082P01LogP5_exact : (q11EdgeS000G000082P01LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G000082P01LogP5 := by
  have hBridge1 : q11EdgeS000G000082P01LogP5 = N3.frac (2601523771298559498885909294645621474256887657790181306867016871508632187346823587659922435086542529802201) (3093707736293782312617537001551263815497222162569447217525636446376903516384009131574472262673751637626782313483113266851801) := rfl
  have hBridge2 : q11EdgeS000G000082P01LogP4 = N3.frac (2148731936992907882263468648020260225665723593208396586371401557867953294605089310561) (619988204080907558597136265715583358346881972217415169496251595103461436810273781343800552053606241) := rfl
  have hBridge3 : q11EdgeS000G000082P01LogY = N3.frac (34795475829) (2233818731381) := rfl
  have hInt4 : (2233818731381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2233818731381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4989946124668620234167161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (34795475829 : Int) * (34795475829 : Int) * (4989946124668620234167161 : Int) = (1210725138166523237241 : Int) * 2233818731381 * 2233818731381 := rfl
  have hBridge8 : (q11EdgeS000G000082P01LogY * q11EdgeS000G000082P01LogY) = N3.frac (1210725138166523237241) (4989946124668620234167161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G000082P01LogY ^ 2) = (q11EdgeS000G000082P01LogY * q11EdgeS000G000082P01LogY) := pow_two q11EdgeS000G000082P01LogY
  have hBridge10 : (q11EdgeS000G000082P01LogY ^ 2) = N3.frac (1210725138166523237241) (4989946124668620234167161) := hBridge9.trans hBridge8
  have hInt11 : (619988204080907558597136265715583358346881972217415169496251595103461436810273781343800552053606241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4989946124668620234167161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3093707736293782312617537001551263815497222162569447217525636446376903516384009131574472262673751637626782313483113266851801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2148731936992907882263468648020260225665723593208396586371401557867953294605089310561 : Int) * (1210725138166523237241 : Int) * (3093707736293782312617537001551263815497222162569447217525636446376903516384009131574472262673751637626782313483113266851801 : Int) = (2601523771298559498885909294645621474256887657790181306867016871508632187346823587659922435086542529802201 : Int) * 619988204080907558597136265715583358346881972217415169496251595103461436810273781343800552053606241 * 4989946124668620234167161 := rfl
  have hBridge15 : (q11EdgeS000G000082P01LogP4 * (q11EdgeS000G000082P01LogY ^ 2)) = N3.frac (2601523771298559498885909294645621474256887657790181306867016871508632187346823587659922435086542529802201) (3093707736293782312617537001551263815497222162569447217525636446376903516384009131574472262673751637626782313483113266851801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3093707736293782312617537001551263815497222162569447217525636446376903516384009131574472262673751637626782313483113266851801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3093707736293782312617537001551263815497222162569447217525636446376903516384009131574472262673751637626782313483113266851801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2601523771298559498885909294645621474256887657790181306867016871508632187346823587659922435086542529802201 : Int) * 3093707736293782312617537001551263815497222162569447217525636446376903516384009131574472262673751637626782313483113266851801 = (2601523771298559498885909294645621474256887657790181306867016871508632187346823587659922435086542529802201 : Int) * 3093707736293782312617537001551263815497222162569447217525636446376903516384009131574472262673751637626782313483113266851801 := rfl
  have hBridge19 : (q11EdgeS000G000082P01LogP4 * (q11EdgeS000G000082P01LogY ^ 2)) = q11EdgeS000G000082P01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G000082P01LogY ^ 2) 4 q11EdgeS000G000082P01LogP4 q11EdgeS000G000082P01LogP5 q11EdgeS000G000082P01LogP4_exact hBridge19
theorem q11EdgeS000G000082P01LogP6_exact : (q11EdgeS000G000082P01LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G000082P01LogP6 := by
  have hBridge1 : q11EdgeS000G000082P01LogP6 = N3.frac (3149730227448943048645904427089835069179713552708077915418068532969436646148906413344178549925118270023213662485426229926967441) (15437434929576488767231141356831314551082139340910107343264135449981474852806613457013552472588124643852968607265523377985593188204430324741647906961) := rfl
  have hBridge2 : q11EdgeS000G000082P01LogP5 = N3.frac (2601523771298559498885909294645621474256887657790181306867016871508632187346823587659922435086542529802201) (3093707736293782312617537001551263815497222162569447217525636446376903516384009131574472262673751637626782313483113266851801) := rfl
  have hBridge3 : q11EdgeS000G000082P01LogY = N3.frac (34795475829) (2233818731381) := rfl
  have hInt4 : (2233818731381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2233818731381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4989946124668620234167161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (34795475829 : Int) * (34795475829 : Int) * (4989946124668620234167161 : Int) = (1210725138166523237241 : Int) * 2233818731381 * 2233818731381 := rfl
  have hBridge8 : (q11EdgeS000G000082P01LogY * q11EdgeS000G000082P01LogY) = N3.frac (1210725138166523237241) (4989946124668620234167161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G000082P01LogY ^ 2) = (q11EdgeS000G000082P01LogY * q11EdgeS000G000082P01LogY) := pow_two q11EdgeS000G000082P01LogY
  have hBridge10 : (q11EdgeS000G000082P01LogY ^ 2) = N3.frac (1210725138166523237241) (4989946124668620234167161) := hBridge9.trans hBridge8
  have hInt11 : (3093707736293782312617537001551263815497222162569447217525636446376903516384009131574472262673751637626782313483113266851801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4989946124668620234167161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (15437434929576488767231141356831314551082139340910107343264135449981474852806613457013552472588124643852968607265523377985593188204430324741647906961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2601523771298559498885909294645621474256887657790181306867016871508632187346823587659922435086542529802201 : Int) * (1210725138166523237241 : Int) * (15437434929576488767231141356831314551082139340910107343264135449981474852806613457013552472588124643852968607265523377985593188204430324741647906961 : Int) = (3149730227448943048645904427089835069179713552708077915418068532969436646148906413344178549925118270023213662485426229926967441 : Int) * 3093707736293782312617537001551263815497222162569447217525636446376903516384009131574472262673751637626782313483113266851801 * 4989946124668620234167161 := rfl
  have hBridge15 : (q11EdgeS000G000082P01LogP5 * (q11EdgeS000G000082P01LogY ^ 2)) = N3.frac (3149730227448943048645904427089835069179713552708077915418068532969436646148906413344178549925118270023213662485426229926967441) (15437434929576488767231141356831314551082139340910107343264135449981474852806613457013552472588124643852968607265523377985593188204430324741647906961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (15437434929576488767231141356831314551082139340910107343264135449981474852806613457013552472588124643852968607265523377985593188204430324741647906961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (15437434929576488767231141356831314551082139340910107343264135449981474852806613457013552472588124643852968607265523377985593188204430324741647906961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3149730227448943048645904427089835069179713552708077915418068532969436646148906413344178549925118270023213662485426229926967441 : Int) * 15437434929576488767231141356831314551082139340910107343264135449981474852806613457013552472588124643852968607265523377985593188204430324741647906961 = (3149730227448943048645904427089835069179713552708077915418068532969436646148906413344178549925118270023213662485426229926967441 : Int) * 15437434929576488767231141356831314551082139340910107343264135449981474852806613457013552472588124643852968607265523377985593188204430324741647906961 := rfl
  have hBridge19 : (q11EdgeS000G000082P01LogP5 * (q11EdgeS000G000082P01LogY ^ 2)) = q11EdgeS000G000082P01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G000082P01LogY ^ 2) 5 q11EdgeS000G000082P01LogP5 q11EdgeS000G000082P01LogP6 q11EdgeS000G000082P01LogP5_exact hBridge19
def q11EdgeS000G000082P01LogPositive : QI := ⟨((1558503018209 : Rat) / 1099511627776), ((1558503018211 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G000082P01LogPositive_exact : logPos q11EdgeS000G000082P01LogArgument q11EdgeS000G000082P01LogK = q11EdgeS000G000082P01LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G000082P01LogArgument q11EdgeS000G000082P01LogK q11EdgeS000G000082P01LogDown q11EdgeS000G000082P01LogUp q11EdgeS000G000082P01LogY q11EdgeS000G000082P01LogH0 q11EdgeS000G000082P01LogP6 q11EdgeS000G000082P01LogPositive
    q11EdgeS000G000082P01LogDown_exact q11EdgeS000G000082P01LogUp_exact q11EdgeS000G000082P01LogY_exact q11EdgeS000G000082P01LogH0_exact q11EdgeS000G000082P01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G000082P01LogDown = N3.frac (1134307103605) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G000082P01LogUp = N3.frac (567153551803) (549755813888) := rfl
  have hBridge6 : q11EdgeS000G000082P01LogY = N3.frac (34795475829) (2233818731381) := rfl
  have hBridge7 : q11EdgeS000G000082P01LogH0 = N3.frac (1191173824030142859768834842987098625272154531876380588480141984048018354595844577418071960062331149611391205597808467875538732) (1191077478473106190357751745597236568966430532589237178747370031855107853807843515656171821129394380486311190690998607737943385) := rfl
  have hBridge8 : q11EdgeS000G000082P01LogP6 = N3.frac (3149730227448943048645904427089835069179713552708077915418068532969436646148906413344178549925118270023213662485426229926967441) (15437434929576488767231141356831314551082139340910107343264135449981474852806613457013552472588124643852968607265523377985593188204430324741647906961) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1134307103605 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1134307103604 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G000082P01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2233818731381 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2233818731380 rfl
  have hInt15 : (0 : Int) * 2233818731381 ≤ (34795475829 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34795475829 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS000G000082P01LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2233818731381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1191077478473106190357751745597236568966430532589237178747370031855107853807843515656171821129394380486311190690998607737943385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2660651181939274407071450898889357244667932966684353971803969659248754583997966612290436749258224205666762085825750086713209942378700864685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (34795475829 : Int) * (1191173824030142859768834842987098625272154531876380588480141984048018354595844577418071960062331149611391205597808467875538732 : Int) * (2660651181939274407071450898889357244667932966684353971803969659248754583997966612290436749258224205666762085825750086713209942378700864685 : Int) = (41447460002178335244503429306650600374496381560657410782465576252430926232688061057391242114131496849696945437441714039334830929659308828 : Int) * 2233818731381 * 1191077478473106190357751745597236568966430532589237178747370031855107853807843515656171821129394380486311190690998607737943385 := rfl
  have hBridge21 : (q11EdgeS000G000082P01LogY * q11EdgeS000G000082P01LogH0) = N3.frac (41447460002178335244503429306650600374496381560657410782465576252430926232688061057391242114131496849696945437441714039334830929659308828) (2660651181939274407071450898889357244667932966684353971803969659248754583997966612290436749258224205666762085825750086713209942378700864685) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (2660651181939274407071450898889357244667932966684353971803969659248754583997966612290436749258224205666762085825750086713209942378700864685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2660651181939274407071450898889357244667932966684353971803969659248754583997966612290436749258224205666762085825750086713209942378700864685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (41447460002178335244503429306650600374496381560657410782465576252430926232688061057391242114131496849696945437441714039334830929659308828 : Int) * (2660651181939274407071450898889357244667932966684353971803969659248754583997966612290436749258224205666762085825750086713209942378700864685 : Int) = (82894920004356670489006858613301200748992763121314821564931152504861852465376122114782484228262993699393890874883428078669661859318617656 : Int) * 1 * 2660651181939274407071450898889357244667932966684353971803969659248754583997966612290436749258224205666762085825750086713209942378700864685 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS000G000082P01LogY * q11EdgeS000G000082P01LogH0)) = N3.frac (82894920004356670489006858613301200748992763121314821564931152504861852465376122114782484228262993699393890874883428078669661859318617656) (2660651181939274407071450898889357244667932966684353971803969659248754583997966612290436749258224205666762085825750086713209942378700864685) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2233818731381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (15437434929576488767231141356831314551082139340910107343264135449981474852806613457013552472588124643852968607265523377985593188204430324741647906961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (34484431310163289213620664789713610108512870023239287459490823346473367735647822979872856561240880369657540774172689851630775518969575721298193784102994939043141 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (34795475829 : Int) * (3149730227448943048645904427089835069179713552708077915418068532969436646148906413344178549925118270023213662485426229926967441 : Int) * (34484431310163289213620664789713610108512870023239287459490823346473367735647822979872856561240880369657540774172689851630775518969575721298193784102994939043141 : Int) = (109596361997070370180756138672648448961239265780397642598978110068803522416821099040300447791779722524559026261914212448186392028585483589 : Int) * 2233818731381 * 15437434929576488767231141356831314551082139340910107343264135449981474852806613457013552472588124643852968607265523377985593188204430324741647906961 := rfl
  have hBridge31 : (q11EdgeS000G000082P01LogY * q11EdgeS000G000082P01LogP6) = N3.frac (109596361997070370180756138672648448961239265780397642598978110068803522416821099040300447791779722524559026261914212448186392028585483589) (34484431310163289213620664789713610108512870023239287459490823346473367735647822979872856561240880369657540774172689851630775518969575721298193784102994939043141) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2233818731381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2233818731381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (4989946124668620234167161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (34795475829 : Int) * (34795475829 : Int) * (4989946124668620234167161 : Int) = (1210725138166523237241 : Int) * 2233818731381 * 2233818731381 := rfl
  have hBridge36 : (q11EdgeS000G000082P01LogY * q11EdgeS000G000082P01LogY) = N3.frac (1210725138166523237241) (4989946124668620234167161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS000G000082P01LogY ^ 2) = (q11EdgeS000G000082P01LogY * q11EdgeS000G000082P01LogY) := pow_two q11EdgeS000G000082P01LogY
  have hBridge38 : (q11EdgeS000G000082P01LogY ^ 2) = N3.frac (1210725138166523237241) (4989946124668620234167161) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (4989946124668620234167161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4989946124668620234167161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 4989946124668620234167161 - (1210725138166523237241 : Int) * 1) * (4989946124668620234167161 : Int) = (4988735399530453710929920 : Int) * 1 * 4989946124668620234167161 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS000G000082P01LogY ^ 2)) = N3.frac (4988735399530453710929920) (4989946124668620234167161) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (34484431310163289213620664789713610108512870023239287459490823346473367735647822979872856561240880369657540774172689851630775518969575721298193784102994939043141 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (4989946124668620234167161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (34476064252319480508784023045786435563258699327018177059104772767511676061792363974657766662057072649230961389734910204573384276218962877573986422296539582955520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (4988735399530453710929920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (109596361997070370180756138672648448961239265780397642598978110068803522416821099040300447791779722524559026261914212448186392028585483589 : Int) * 4989946124668620234167161 * (34476064252319480508784023045786435563258699327018177059104772767511676061792363974657766662057072649230961389734910204573384276218962877573986422296539582955520 : Int) = (109596361997070370180756138672648448961239265780397642598978110068803522416821099040300447791779722524559026261914212448186392028585483589 : Int) * 34484431310163289213620664789713610108512870023239287459490823346473367735647822979872856561240880369657540774172689851630775518969575721298193784102994939043141 * (4988735399530453710929920 : Int) := rfl
  have hBridge49 : ((q11EdgeS000G000082P01LogY * q11EdgeS000G000082P01LogP6) / ((1 : Rat) - (q11EdgeS000G000082P01LogY ^ 2))) = N3.frac (109596361997070370180756138672648448961239265780397642598978110068803522416821099040300447791779722524559026261914212448186392028585483589) (34476064252319480508784023045786435563258699327018177059104772767511676061792363974657766662057072649230961389734910204573384276218962877573986422296539582955520) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (34476064252319480508784023045786435563258699327018177059104772767511676061792363974657766662057072649230961389734910204573384276218962877573986422296539582955520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (17238032126159740254392011522893217781629349663509088529552386383755838030896181987328883331028536324615480694867455102286692138109481438786993211148269791477760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (109596361997070370180756138672648448961239265780397642598978110068803522416821099040300447791779722524559026261914212448186392028585483589 : Int) * (17238032126159740254392011522893217781629349663509088529552386383755838030896181987328883331028536324615480694867455102286692138109481438786993211148269791477760 : Int) = (109596361997070370180756138672648448961239265780397642598978110068803522416821099040300447791779722524559026261914212448186392028585483589 : Int) * 1 * 34476064252319480508784023045786435563258699327018177059104772767511676061792363974657766662057072649230961389734910204573384276218962877573986422296539582955520 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS000G000082P01LogY * q11EdgeS000G000082P01LogP6) / ((1 : Rat) - (q11EdgeS000G000082P01LogY ^ 2)))) = N3.frac (109596361997070370180756138672648448961239265780397642598978110068803522416821099040300447791779722524559026261914212448186392028585483589) (17238032126159740254392011522893217781629349663509088529552386383755838030896181987328883331028536324615480694867455102286692138109481438786993211148269791477760) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS000G000082P01LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS000G000082P01LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS000G000082P01LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS000G000082P01LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((567153551803 : Int) * 1099511627776 - (1134307103605 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS000G000082P01LogUp - q11EdgeS000G000082P01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1134307103605 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1134307103605 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1134307103605 : Int) = (1 : Int) * 1099511627776 * (1134307103605 : Int) := rfl
  have hBridge76 : ((q11EdgeS000G000082P01LogUp - q11EdgeS000G000082P01LogDown) / q11EdgeS000G000082P01LogDown) = N3.frac (1) (1134307103605) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (2660651181939274407071450898889357244667932966684353971803969659248754583997966612290436749258224205666762085825750086713209942378700864685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (17238032126159740254392011522893217781629349663509088529552386383755838030896181987328883331028536324615480694867455102286692138109481438786993211148269791477760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1327328473714299999588184887262777769185459924090199816775533751549199528379006013024324016489197296995392013504794042876075294634430070786598477258416773943787520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((82894920004356670489006858613301200748992763121314821564931152504861852465376122114782484228262993699393890874883428078669661859318617656 : Int) * 17238032126159740254392011522893217781629349663509088529552386383755838030896181987328883331028536324615480694867455102286692138109481438786993211148269791477760 - (109596361997070370180756138672648448961239265780397642598978110068803522416821099040300447791779722524559026261914212448186392028585483589 : Int) * 2660651181939274407071450898889357244667932966684353971803969659248754583997966612290436749258224205666762085825750086713209942378700864685) * (1327328473714299999588184887262777769185459924090199816775533751549199528379006013024324016489197296995392013504794042876075294634430070786598477258416773943787520 : Int) = (41354082186697927422375262275381856562867466399778608501999644072309975142437660911366168590823581878249635650417080453504341573894136341328605198605226186830399 : Int) * 2660651181939274407071450898889357244667932966684353971803969659248754583997966612290436749258224205666762085825750086713209942378700864685 * 17238032126159740254392011522893217781629349663509088529552386383755838030896181987328883331028536324615480694867455102286692138109481438786993211148269791477760 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS000G000082P01LogY * q11EdgeS000G000082P01LogH0)) - ((2 : Rat) * ((q11EdgeS000G000082P01LogY * q11EdgeS000G000082P01LogP6) / ((1 : Rat) - (q11EdgeS000G000082P01LogY ^ 2))))) = N3.frac (41354082186697927422375262275381856562867466399778608501999644072309975142437660911366168590823581878249635650417080453504341573894136341328605198605226186830399) (1327328473714299999588184887262777769185459924090199816775533751549199528379006013024324016489197296995392013504794042876075294634430070786598477258416773943787520) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS000G000082P01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (1327328473714299999588184887262777769185459924090199816775533751549199528379006013024324016489197296995392013504794042876075294634430070786598477258416773943787520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (126583907481603622397249687887456681173845283898372632672837615160865738714123345663483049057883958529986573553542522704703835929339415625247810102311780352000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((41354082186697927422375262275381856562867466399778608501999644072309975142437660911366168590823581878249635650417080453504341573894136341328605198605226186830399 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 1327328473714299999588184887262777769185459924090199816775533751549199528379006013024324016489197296995392013504794042876075294634430070786598477258416773943787520) * (126583907481603622397249687887456681173845283898372632672837615160865738714123345663483049057883958529986573553542522704703835929339415625247810102311780352000000000000000000000 : Int) = (179426389756269738581025545423407062003094775531670901896976090152556653150749235649755390575596054301340304467129377928210333572687863938190613706840406063586085483682755708943 : Int) * 1327328473714299999588184887262777769185459924090199816775533751549199528379006013024324016489197296995392013504794042876075294634430070786598477258416773943787520 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS000G000082P01LogY * q11EdgeS000G000082P01LogH0)) - ((2 : Rat) * ((q11EdgeS000G000082P01LogY * q11EdgeS000G000082P01LogP6) / ((1 : Rat) - (q11EdgeS000G000082P01LogY ^ 2))))) + ((q11EdgeS000G000082P01LogK : Rat) * L2.lo)) = N3.frac (179426389756269738581025545423407062003094775531670901896976090152556653150749235649755390575596054301340304467129377928210333572687863938190613706840406063586085483682755708943) (126583907481603622397249687887456681173845283898372632672837615160865738714123345663483049057883958529986573553542522704703835929339415625247810102311780352000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (2660651181939274407071450898889357244667932966684353971803969659248754583997966612290436749258224205666762085825750086713209942378700864685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (17238032126159740254392011522893217781629349663509088529552386383755838030896181987328883331028536324615480694867455102286692138109481438786993211148269791477760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (265465694742859999917636977452555553837091984818039963355106750309839905675801202604864803297839459399078402700958808575215058926886014157319695451683354788757504 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((82894920004356670489006858613301200748992763121314821564931152504861852465376122114782484228262993699393890874883428078669661859318617656 : Int) * 17238032126159740254392011522893217781629349663509088529552386383755838030896181987328883331028536324615480694867455102286692138109481438786993211148269791477760 + (109596361997070370180756138672648448961239265780397642598978110068803522416821099040300447791779722524559026261914212448186392028585483589 : Int) * 2660651181939274407071450898889357244667932966684353971803969659248754583997966612290436749258224205666762085825750086713209942378700864685) * (265465694742859999917636977452555553837091984818039963355106750309839905675801202604864803297839459399078402700958808575215058926886014157319695451683354788757504 : Int) = (8270816437339585484478428023025881079975060569026839272627934983848031275879580708063352866655154465500368383875402906154624732787694226009125180595525670260621 : Int) * 2660651181939274407071450898889357244667932966684353971803969659248754583997966612290436749258224205666762085825750086713209942378700864685 * 17238032126159740254392011522893217781629349663509088529552386383755838030896181987328883331028536324615480694867455102286692138109481438786993211148269791477760 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS000G000082P01LogY * q11EdgeS000G000082P01LogH0)) + ((2 : Rat) * ((q11EdgeS000G000082P01LogY * q11EdgeS000G000082P01LogP6) / ((1 : Rat) - (q11EdgeS000G000082P01LogY ^ 2))))) = N3.frac (8270816437339585484478428023025881079975060569026839272627934983848031275879580708063352866655154465500368383875402906154624732787694226009125180595525670260621) (265465694742859999917636977452555553837091984818039963355106750309839905675801202604864803297839459399078402700958808575215058926886014157319695451683354788757504) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (265465694742859999917636977452555553837091984818039963355106750309839905675801202604864803297839459399078402700958808575215058926886014157319695451683354788757504 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1134307103605 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1327328473714299999588184887262777769185459924090199816775533751549199528379006013024324016489197296995392013504794042876075294634430070786598477258416773943787520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((8270816437339585484478428023025881079975060569026839272627934983848031275879580708063352866655154465500368383875402906154624732787694226009125180595525670260621 : Int) * 1134307103605 + (1 : Int) * 265465694742859999917636977452555553837091984818039963355106750309839905675801202604864803297839459399078402700958808575215058926886014157319695451683354788757504) * (1327328473714299999588184887262777769185459924090199816775533751549199528379006013024324016489197296995392013504794042876075294634430070786598477258416773943787520 : Int) = (41354082187868094187191416089410792689065661074977083272255021644491817774285549222697702729977195686643793942148145004535360261913756975416358924242421576699329 : Int) * 265465694742859999917636977452555553837091984818039963355106750309839905675801202604864803297839459399078402700958808575215058926886014157319695451683354788757504 * 1134307103605 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS000G000082P01LogY * q11EdgeS000G000082P01LogH0)) + ((2 : Rat) * ((q11EdgeS000G000082P01LogY * q11EdgeS000G000082P01LogP6) / ((1 : Rat) - (q11EdgeS000G000082P01LogY ^ 2))))) + ((q11EdgeS000G000082P01LogUp - q11EdgeS000G000082P01LogDown) / q11EdgeS000G000082P01LogDown)) = N3.frac (41354082187868094187191416089410792689065661074977083272255021644491817774285549222697702729977195686643793942148145004535360261913756975416358924242421576699329) (1327328473714299999588184887262777769185459924090199816775533751549199528379006013024324016489197296995392013504794042876075294634430070786598477258416773943787520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS000G000082P01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (1327328473714299999588184887262777769185459924090199816775533751549199528379006013024324016489197296995392013504794042876075294634430070786598477258416773943787520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (126583907481603622397249687887456681173845283898372632672837615160865738714123345663483049057883958529986573553542522704703835929339415625247810102311780352000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((41354082187868094187191416089410792689065661074977083272255021644491817774285549222697702729977195686643793942148145004535360261913756975416358924242421576699329 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 1327328473714299999588184887262777769185459924090199816775533751549199528379006013024324016489197296995392013504794042876075294634430070786598477258416773943787520) * (126583907481603622397249687887456681173845283898372632672837615160865738714123345663483049057883958529986573553542522704703835929339415625247810102311780352000000000000000000000 : Int) = (179426389756381334380230449098625409183020175736303091677080374193042249069919515707131292102610941713835231522937393670037516601388617028080130948786250287699752681340992550897 : Int) * 1327328473714299999588184887262777769185459924090199816775533751549199528379006013024324016489197296995392013504794042876075294634430070786598477258416773943787520 * 250000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS000G000082P01LogY * q11EdgeS000G000082P01LogH0)) + ((2 : Rat) * ((q11EdgeS000G000082P01LogY * q11EdgeS000G000082P01LogP6) / ((1 : Rat) - (q11EdgeS000G000082P01LogY ^ 2))))) + ((q11EdgeS000G000082P01LogUp - q11EdgeS000G000082P01LogDown) / q11EdgeS000G000082P01LogDown)) + ((q11EdgeS000G000082P01LogK : Rat) * L2.hi)) = N3.frac (179426389756381334380230449098625409183020175736303091677080374193042249069919515707131292102610941713835231522937393670037516601388617028080130948786250287699752681340992550897) (126583907481603622397249687887456681173845283898372632672837615160865738714123345663483049057883958529986573553542522704703835929339415625247810102311780352000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (126583907481603622397249687887456681173845283898372632672837615160865738714123345663483049057883958529986573553542522704703835929339415625247810102311780352000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1558503018209 : Int) * 126583907481603622397249687887456681173845283898372632672837615160865738714123345663483049057883958529986573553542522704703835929339415625247810102311780352000000000000000000000 ≤ (179426389756269738581025545423407062003094775531670901896976090152556653150749235649755390575596054301340304467129377928210333572687863938190613706840406063586085483682755708943 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 119090519452195362744059152696391808414591541895477055034819026457318371203034915782103930440898867726666512531991999674559186703364620951921369894092980499911016721274810400768 rfl
  have hInt114 : (179426389756269738581025545423407062003094775531670901896976090152556653150749235649755390575596054301340304467129377928210333572687863938190613706840406063586085483682755708943 : Int) * 1099511627776 < ((1558503018209 : Int)+1) * 126583907481603622397249687887456681173845283898372632672837615160865738714123345663483049057883958529986573553542522704703835929339415625247810102311780352000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7493388029408259653190535191064872759253742002895577638018588703547367511088429881379118616985090803320061021550523030144649225974794673326440208218799852088983278725189599231 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS000G000082P01LogY * q11EdgeS000G000082P01LogH0)) - ((2 : Rat) * ((q11EdgeS000G000082P01LogY * q11EdgeS000G000082P01LogP6) / ((1 : Rat) - (q11EdgeS000G000082P01LogY ^ 2))))) + ((q11EdgeS000G000082P01LogK : Rat) * L2.lo))) = N3.frac (1558503018209) 1099511627776 := root129_rdn_cert (1558503018209 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (126583907481603622397249687887456681173845283898372632672837615160865738714123345663483049057883958529986573553542522704703835929339415625247810102311780352000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1558503018211 : Int)-1) * 126583907481603622397249687887456681173845283898372632672837615160865738714123345663483049057883958529986573553542522704703835929339415625247810102311780352000000000000000000000 < (179426389756381334380230449098625409183020175736303091677080374193042249069919515707131292102610941713835231522937393670037516601388617028080130948786250287699752681340992550897 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 115207490807339026847419204829011056484128738486917266747357265864750181696079733202243778480684917670534522223487657341302107035509956017366768285527171493855342152250998915071 rfl
  have hInt118 : (179426389756381334380230449098625409183020175736303091677080374193042249069919515707131292102610941713835231522937393670037516601388617028080130948786250287699752681340992550897 : Int) * 1099511627776 ≤ (1558503018211 : Int) * 126583907481603622397249687887456681173845283898372632672837615160865738714123345663483049057883958529986573553542522704703835929339415625247810102311780352000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11376416674264595549830483058445624689716545411455365925480349296115557018043612461239270577199040859452051330054865363401728893829459607881041816784608858144657847749001084928 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS000G000082P01LogY * q11EdgeS000G000082P01LogH0)) + ((2 : Rat) * ((q11EdgeS000G000082P01LogY * q11EdgeS000G000082P01LogP6) / ((1 : Rat) - (q11EdgeS000G000082P01LogY ^ 2))))) + ((q11EdgeS000G000082P01LogUp - q11EdgeS000G000082P01LogDown) / q11EdgeS000G000082P01LogDown)) + ((q11EdgeS000G000082P01LogK : Rat) * L2.hi))) = N3.frac (1558503018211) 1099511627776 := root129_rup_cert (1558503018211 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS000G000082P01LogPositive.lo = N3.frac (1558503018209) (1099511627776) := rfl
  have hBridge121 : q11EdgeS000G000082P01LogPositive.hi = N3.frac (1558503018211) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1558503018209 : Int) * 1099511627776 = (1558503018209 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS000G000082P01LogY * q11EdgeS000G000082P01LogH0)) - ((2 : Rat) * ((q11EdgeS000G000082P01LogY * q11EdgeS000G000082P01LogP6) / ((1 : Rat) - (q11EdgeS000G000082P01LogY ^ 2))))) + ((q11EdgeS000G000082P01LogK : Rat) * L2.lo))) = q11EdgeS000G000082P01LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1558503018211 : Int) * 1099511627776 = (1558503018211 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS000G000082P01LogY * q11EdgeS000G000082P01LogH0)) + ((2 : Rat) * ((q11EdgeS000G000082P01LogY * q11EdgeS000G000082P01LogP6) / ((1 : Rat) - (q11EdgeS000G000082P01LogY ^ 2))))) + ((q11EdgeS000G000082P01LogUp - q11EdgeS000G000082P01LogDown) / q11EdgeS000G000082P01LogDown)) + ((q11EdgeS000G000082P01LogK : Rat) * L2.hi))) = q11EdgeS000G000082P01LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS000G000082P01LogValue : QI := ⟨((1558503018209 : Rat) / 1099511627776), ((1558503018211 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G000082P01LogValue_exact : logI q11EdgeS000G000082P01LogArgument = q11EdgeS000G000082P01LogValue := by
  refine q11LogI082_exact q11EdgeS000G000082P01LogArgument q11EdgeS000G000082P01LogK q11EdgeS000G000082P01LogPositive q11EdgeS000G000082P01LogValue q11EdgeS000G000082P01LogK_exact q11EdgeS000G000082P01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G000082P01LogArgument = N3.frac (41265864174294620914843572181018142494769) (10000002941368516791186979656457506250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (10000002941368516791186979656457506250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10000002941368516791186979656457506249999 rfl
  have hInt7 : (0 : Int) * 10000002941368516791186979656457506250000 < (41265864174294620914843572181018142494769 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 41265864174294620914843572181018142494768 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G000082P01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G000082P01LogPositive.lo = N3.frac (1558503018209) (1099511627776) := rfl
  have hBridge10 : q11EdgeS000G000082P01LogPositive.hi = N3.frac (1558503018211) (1099511627776) := rfl
  have hBridge11 : q11EdgeS000G000082P01LogValue.lo = N3.frac (1558503018209) (1099511627776) := rfl
  have hBridge12 : q11EdgeS000G000082P01LogValue.hi = N3.frac (1558503018211) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1558503018209 : Int) * 1099511627776 = (1558503018209 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS000G000082P01LogPositive.lo = q11EdgeS000G000082P01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1558503018211 : Int) * 1099511627776 = (1558503018211 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS000G000082P01LogPositive.hi = q11EdgeS000G000082P01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G000082P01AtanMagnitude : Rat := ((29019998896566691841 : Rat) / 12545765000000000)
def q11EdgeS000G000082P01AtanReduced : Rat := ((12545765000000000 : Rat) / 29019998896566691841)
def q11EdgeS000G000082P01AtanRatio : Rat := ((12545765000000000 : Rat) / 29019998896566691841)
def q11EdgeS000G000082P01AtanDown : Rat := ((475334769 : Rat) / 1099511627776)
def q11EdgeS000G000082P01AtanUp : Rat := ((237667385 : Rat) / 549755813888)
def q11EdgeS000G000082P01AtanIndex : Nat := 0
theorem q11EdgeS000G000082P01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G000082P01AtanArgument = q11EdgeS000G000082P01AtanMagnitude := by
  have hBridge1 : q11EdgeS000G000082P01AtanArgument = N3.frac (29019998896566691841) (12545765000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (12545765000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12545764999999999 rfl
  have hInt5 : (0 : Int) * 12545765000000000 ≤ (29019998896566691841 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29019998896566691841 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G000082P01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G000082P01AtanMagnitude = N3.frac (29019998896566691841) (12545765000000000) := rfl
  have hInt8 : (12545765000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (12545765000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (29019998896566691841 : Int) * 12545765000000000 = (29019998896566691841 : Int) * 12545765000000000 := rfl
  have hBridge11 : q11EdgeS000G000082P01AtanArgument = q11EdgeS000G000082P01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G000082P01AtanReduced_exact : q11AtanPArg082 q11EdgeS000G000082P01AtanMagnitude = q11EdgeS000G000082P01AtanReduced := by
  have hBridge1 : q11EdgeS000G000082P01AtanMagnitude = N3.frac (29019998896566691841) (12545765000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (12545765000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12545764999999999 rfl
  have hInt5 : (1 : Int) * 12545765000000000 < (29019998896566691841 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29007453131566691840 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G000082P01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (12545765000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (29019998896566691841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (29019998896566691841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 12545765000000000 * (29019998896566691841 : Int) = (12545765000000000 : Int) * 1 * (29019998896566691841 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G000082P01AtanMagnitude) = N3.frac (12545765000000000) (29019998896566691841) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G000082P01AtanReduced = N3.frac (12545765000000000) (29019998896566691841) := rfl
  have hInt14 : (29019998896566691841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (29019998896566691841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (12545765000000000 : Int) * 29019998896566691841 = (12545765000000000 : Int) * 29019998896566691841 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G000082P01AtanMagnitude) = q11EdgeS000G000082P01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G000082P01AtanIndex_exact : atIdx q11EdgeS000G000082P01AtanReduced = q11EdgeS000G000082P01AtanIndex := by
  have hBridge1 : q11EdgeS000G000082P01AtanReduced = N3.frac (12545765000000000) (29019998896566691841) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (29019998896566691841 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29019998896566691840 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (12545765000000000 : Int) * 8 < (1 : Int) * 29019998896566691841 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 28919632776566691840 rfl
  have hBridge13 : q11EdgeS000G000082P01AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G000082P01AtanIndex]
theorem q11EdgeS000G000082P01AtanRatio_exact : (q11EdgeS000G000082P01AtanReduced - (q11EdgeS000G000082P01AtanIndex : Rat) / 4) / (1 + q11EdgeS000G000082P01AtanReduced * ((q11EdgeS000G000082P01AtanIndex : Rat) / 4)) = q11EdgeS000G000082P01AtanRatio := by
  have hBridge1 : q11EdgeS000G000082P01AtanReduced = N3.frac (12545765000000000) (29019998896566691841) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G000082P01AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G000082P01AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G000082P01AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G000082P01AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (29019998896566691841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (29019998896566691841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((12545765000000000 : Int) * 1 - (0 : Int) * 29019998896566691841) * (29019998896566691841 : Int) = (12545765000000000 : Int) * 29019998896566691841 * 1 := rfl
  have hBridge16 : (q11EdgeS000G000082P01AtanReduced - ((q11EdgeS000G000082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (12545765000000000) (29019998896566691841) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (29019998896566691841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (12545765000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 29019998896566691841 * 1 := rfl
  have hBridge22 : (q11EdgeS000G000082P01AtanReduced * ((q11EdgeS000G000082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G000082P01AtanReduced * ((q11EdgeS000G000082P01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (29019998896566691841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (29019998896566691841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (12545765000000000 : Int) * 1 * (29019998896566691841 : Int) = (12545765000000000 : Int) * 29019998896566691841 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G000082P01AtanReduced - ((q11EdgeS000G000082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G000082P01AtanReduced * ((q11EdgeS000G000082P01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (12545765000000000) (29019998896566691841) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G000082P01AtanRatio = N3.frac (12545765000000000) (29019998896566691841) := rfl
  have hInt35 : (29019998896566691841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (29019998896566691841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (12545765000000000 : Int) * 29019998896566691841 = (12545765000000000 : Int) * 29019998896566691841 := rfl
  have hBridge38 : ((q11EdgeS000G000082P01AtanReduced - ((q11EdgeS000G000082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G000082P01AtanReduced * ((q11EdgeS000G000082P01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G000082P01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G000082P01AtanDown_exact : rdn q11EdgeS000G000082P01AtanRatio = q11EdgeS000G000082P01AtanDown := by
  have hBridge1 : q11EdgeS000G000082P01AtanRatio = N3.frac (12545765000000000) (29019998896566691841) := rfl
  have hInt2 : 0 < (29019998896566691841 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (475334769 : Int) * 29019998896566691841 ≤ (12545765000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24965385280664080271 rfl
  have hInt4 : (12545765000000000 : Int) * 1099511627776 < ((475334769 : Int)+1) * 29019998896566691841 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4054613615902611569 rfl
  have hBridge5 : (rdn q11EdgeS000G000082P01AtanRatio) = N3.frac (475334769) 1099511627776 := root129_rdn_cert (475334769 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G000082P01AtanDown = N3.frac (475334769) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (475334769 : Int) * 1099511627776 = (475334769 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G000082P01AtanRatio) = q11EdgeS000G000082P01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G000082P01AtanUp_exact : rup q11EdgeS000G000082P01AtanRatio = q11EdgeS000G000082P01AtanUp := by
  have hBridge1 : q11EdgeS000G000082P01AtanRatio = N3.frac (12545765000000000) (29019998896566691841) := rfl
  have hInt2 : 0 < (29019998896566691841 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((475334770 : Int)-1) * 29019998896566691841 < (12545765000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24965385280664080270 rfl
  have hInt4 : (12545765000000000 : Int) * 1099511627776 ≤ (475334770 : Int) * 29019998896566691841 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4054613615902611570 rfl
  have hBridge5 : (rup q11EdgeS000G000082P01AtanRatio) = N3.frac (475334770) 1099511627776 := root129_rup_cert (475334770 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G000082P01AtanUp = N3.frac (237667385) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (475334770 : Int) * 549755813888 = (237667385 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G000082P01AtanRatio) = q11EdgeS000G000082P01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G000082P01AtanH0 : Rat := ((142023734446901200586982182588597438307814310044219789812412587929011280160896809922735080214610973447932922691306619783451 : Rat) / (55 * 2 ^ 400))
def q11EdgeS000G000082P01AtanH1 : Rat := ((117479273801821527798270590835081626221892296637703371813774839988146949475725606488853389120231567 : Rat) / (165 * 2 ^ 320))
def q11EdgeS000G000082P01AtanH2 : Rat := ((19435315118006174982039357834312719726694762553960922661741451486622312411 : Rat) / (55 * 2 ^ 240))
def q11EdgeS000G000082P01AtanH3 : Rat := ((16076515673703132380489091668596278883305700079175 : Rat) / (77 * 2 ^ 160))
def q11EdgeS000G000082P01AtanH4 : Rat := ((13298181982272637339217687 : Rat) / (99 * 2 ^ 80))
def q11EdgeS000G000082P01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G000082P01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G000082P01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G000082P01AtanP1 : Rat := ((225943142620283361 : Rat) / (1 * 2 ^ 80))
def q11EdgeS000G000082P01AtanP2 : Rat := ((51050303697129707414071971933456321 : Rat) / (1 * 2 ^ 160))
def q11EdgeS000G000082P01AtanP3 : Rat := ((11534466049049356432002457320528117533282537136574881 : Rat) / (1 * 2 ^ 240))
def q11EdgeS000G000082P01AtanP4 : Rat := ((2606133507569175073569270221250476161851381052916933229098085214855041 : Rat) / (1 * 2 ^ 320))
def q11EdgeS000G000082P01AtanP5 : Rat := ((588837994788201449760048923067336952159260548658874780781661396785636333813513959272801 : Rat) / (1 * 2 ^ 400))
def q11EdgeS000G000082P01AtanP6 : Rat := ((133043907036672270579466678153786178068205206765472394551200683471242512093335287680521078958892120164161 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS000G000082P01AtanH6_exact : hsum (-q11EdgeS000G000082P01AtanDown ^ 2) 6 0 = q11EdgeS000G000082P01AtanH6 := by
  have hBridge1 : q11EdgeS000G000082P01AtanDown = N3.frac (475334769) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (475334769 : Int) * (475334769 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (225943142620283361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G000082P01AtanDown * q11EdgeS000G000082P01AtanDown) = N3.frac (225943142620283361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G000082P01AtanDown ^ 2) = (q11EdgeS000G000082P01AtanDown * q11EdgeS000G000082P01AtanDown) := pow_two q11EdgeS000G000082P01AtanDown
  have hBridge8 : (q11EdgeS000G000082P01AtanDown ^ 2) = N3.frac (225943142620283361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G000082P01AtanDown ^ 2)) = N3.frac (-225943142620283361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (225943142620283361) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G000082P01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G000082P01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G000082P01AtanH5_exact : hsum (-q11EdgeS000G000082P01AtanDown ^ 2) 5 1 = q11EdgeS000G000082P01AtanH5 := by
  have hBridge1 : q11EdgeS000G000082P01AtanDown = N3.frac (475334769) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (475334769 : Int) * (475334769 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (225943142620283361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G000082P01AtanDown * q11EdgeS000G000082P01AtanDown) = N3.frac (225943142620283361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G000082P01AtanDown ^ 2) = (q11EdgeS000G000082P01AtanDown * q11EdgeS000G000082P01AtanDown) := pow_two q11EdgeS000G000082P01AtanDown
  have hBridge8 : (q11EdgeS000G000082P01AtanDown ^ 2) = N3.frac (225943142620283361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G000082P01AtanDown ^ 2)) = N3.frac (-225943142620283361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (225943142620283361) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G000082P01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G000082P01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-225943142620283361 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G000082P01AtanDown ^ 2)) * q11EdgeS000G000082P01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G000082P01AtanDown ^ 2)) * q11EdgeS000G000082P01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G000082P01AtanDown ^ 2)) * q11EdgeS000G000082P01AtanH6)) = q11EdgeS000G000082P01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G000082P01AtanDown ^ 2) 5 0 q11EdgeS000G000082P01AtanH6 q11EdgeS000G000082P01AtanH5 q11EdgeS000G000082P01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_fe6beeac506aab28 : q11EdgeS000G000082P01AtanH4 = N3.frac (13298181982272637339217687) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G000082P01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G000082P01AtanH4_exact : hsum (-q11EdgeS000G000082P01AtanDown ^ 2) 4 2 = q11EdgeS000G000082P01AtanH4 := by
  have hBridge1 : q11EdgeS000G000082P01AtanDown = N3.frac (475334769) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (475334769 : Int) * (475334769 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (225943142620283361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G000082P01AtanDown * q11EdgeS000G000082P01AtanDown) = N3.frac (225943142620283361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G000082P01AtanDown ^ 2) = (q11EdgeS000G000082P01AtanDown * q11EdgeS000G000082P01AtanDown) := pow_two q11EdgeS000G000082P01AtanDown
  have hBridge8 : (q11EdgeS000G000082P01AtanDown ^ 2) = N3.frac (225943142620283361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G000082P01AtanDown ^ 2)) = N3.frac (-225943142620283361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (225943142620283361) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G000082P01AtanH4 = N3.frac (13298181982272637339217687) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_fe6beeac506aab28
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G000082P01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-225943142620283361 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-225943142620283361 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G000082P01AtanDown ^ 2)) * q11EdgeS000G000082P01AtanH5) = N3.frac (-225943142620283361) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-225943142620283361 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13298181982272637339217687 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G000082P01AtanDown ^ 2)) * q11EdgeS000G000082P01AtanH5)) = N3.frac (13298181982272637339217687) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13298181982272637339217687 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13298181982272637339217687 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G000082P01AtanDown ^ 2)) * q11EdgeS000G000082P01AtanH5)) = q11EdgeS000G000082P01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G000082P01AtanDown ^ 2) 4 1 q11EdgeS000G000082P01AtanH5 q11EdgeS000G000082P01AtanH4 q11EdgeS000G000082P01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_f5e5c6dff01c7aa6 : q11EdgeS000G000082P01AtanH3 = N3.frac (16076515673703132380489091668596278883305700079175) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G000082P01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G000082P01AtanH3_exact : hsum (-q11EdgeS000G000082P01AtanDown ^ 2) 3 3 = q11EdgeS000G000082P01AtanH3 := by
  have hBridge1 : q11EdgeS000G000082P01AtanDown = N3.frac (475334769) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (475334769 : Int) * (475334769 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (225943142620283361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G000082P01AtanDown * q11EdgeS000G000082P01AtanDown) = N3.frac (225943142620283361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G000082P01AtanDown ^ 2) = (q11EdgeS000G000082P01AtanDown * q11EdgeS000G000082P01AtanDown) := pow_two q11EdgeS000G000082P01AtanDown
  have hBridge8 : (q11EdgeS000G000082P01AtanDown ^ 2) = N3.frac (225943142620283361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G000082P01AtanDown ^ 2)) = N3.frac (-225943142620283361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (225943142620283361) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G000082P01AtanH3 = N3.frac (16076515673703132380489091668596278883305700079175) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_f5e5c6dff01c7aa6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G000082P01AtanH4 = N3.frac (13298181982272637339217687) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_fe6beeac506aab28
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-225943142620283361 : Int) * (13298181982272637339217687 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-333848114245678777355897547761844222556223 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G000082P01AtanDown ^ 2)) * q11EdgeS000G000082P01AtanH4) = N3.frac (-333848114245678777355897547761844222556223) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-333848114245678777355897547761844222556223 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16076515673703132380489091668596278883305700079175 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G000082P01AtanDown ^ 2)) * q11EdgeS000G000082P01AtanH4)) = N3.frac (16076515673703132380489091668596278883305700079175) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16076515673703132380489091668596278883305700079175 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16076515673703132380489091668596278883305700079175 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G000082P01AtanDown ^ 2)) * q11EdgeS000G000082P01AtanH4)) = q11EdgeS000G000082P01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G000082P01AtanDown ^ 2) 3 2 q11EdgeS000G000082P01AtanH4 q11EdgeS000G000082P01AtanH3 q11EdgeS000G000082P01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_29461dd13ba78d7b : q11EdgeS000G000082P01AtanH2 = N3.frac (19435315118006174982039357834312719726694762553960922661741451486622312411) (((55 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G000082P01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G000082P01AtanH2_exact : hsum (-q11EdgeS000G000082P01AtanDown ^ 2) 2 4 = q11EdgeS000G000082P01AtanH2 := by
  have hBridge1 : q11EdgeS000G000082P01AtanDown = N3.frac (475334769) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (475334769 : Int) * (475334769 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (225943142620283361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G000082P01AtanDown * q11EdgeS000G000082P01AtanDown) = N3.frac (225943142620283361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G000082P01AtanDown ^ 2) = (q11EdgeS000G000082P01AtanDown * q11EdgeS000G000082P01AtanDown) := pow_two q11EdgeS000G000082P01AtanDown
  have hBridge8 : (q11EdgeS000G000082P01AtanDown ^ 2) = N3.frac (225943142620283361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G000082P01AtanDown ^ 2)) = N3.frac (-225943142620283361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (225943142620283361) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G000082P01AtanH2 = N3.frac (19435315118006174982039357834312719726694762553960922661741451486622312411) (((55 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_29461dd13ba78d7b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G000082P01AtanH3 = N3.frac (16076515673703132380489091668596278883305700079175) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_f5e5c6dff01c7aa6
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((11 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-225943142620283361 : Int) * (16076515673703132380489091668596278883305700079175 : Int) * (((11 * 2 ^ 240 : Nat) : Int) : Int) = (-518911210528675382934771876789481512062334177175519243345519301025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G000082P01AtanDown ^ 2)) * q11EdgeS000G000082P01AtanH3) = N3.frac (-518911210528675382934771876789481512062334177175519243345519301025) (((11 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((55 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 240 : Nat) : Int) + (-518911210528675382934771876789481512062334177175519243345519301025 : Int) * 5) * (((55 * 2 ^ 240 : Nat) : Int) : Int) = (19435315118006174982039357834312719726694762553960922661741451486622312411 : Int) * 5 * ((11 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G000082P01AtanDown ^ 2)) * q11EdgeS000G000082P01AtanH3)) = N3.frac (19435315118006174982039357834312719726694762553960922661741451486622312411) (((55 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((55 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt31 : (((55 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt32 : (19435315118006174982039357834312719726694762553960922661741451486622312411 : Int) * ((55 * 2 ^ 240 : Nat) : Int) = (19435315118006174982039357834312719726694762553960922661741451486622312411 : Int) * ((55 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G000082P01AtanDown ^ 2)) * q11EdgeS000G000082P01AtanH3)) = q11EdgeS000G000082P01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G000082P01AtanDown ^ 2) 2 3 q11EdgeS000G000082P01AtanH3 q11EdgeS000G000082P01AtanH2 q11EdgeS000G000082P01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_46d2f3e3dc37062d : q11EdgeS000G000082P01AtanH1 = N3.frac (117479273801821527798270590835081626221892296637703371813774839988146949475725606488853389120231567) (((165 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G000082P01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G000082P01AtanH1_exact : hsum (-q11EdgeS000G000082P01AtanDown ^ 2) 1 5 = q11EdgeS000G000082P01AtanH1 := by
  have hBridge1 : q11EdgeS000G000082P01AtanDown = N3.frac (475334769) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (475334769 : Int) * (475334769 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (225943142620283361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G000082P01AtanDown * q11EdgeS000G000082P01AtanDown) = N3.frac (225943142620283361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G000082P01AtanDown ^ 2) = (q11EdgeS000G000082P01AtanDown * q11EdgeS000G000082P01AtanDown) := pow_two q11EdgeS000G000082P01AtanDown
  have hBridge8 : (q11EdgeS000G000082P01AtanDown ^ 2) = N3.frac (225943142620283361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G000082P01AtanDown ^ 2)) = N3.frac (-225943142620283361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (225943142620283361) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G000082P01AtanH1 = N3.frac (117479273801821527798270590835081626221892296637703371813774839988146949475725606488853389120231567) (((165 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_46d2f3e3dc37062d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G000082P01AtanH2 = N3.frac (19435315118006174982039357834312719726694762553960922661741451486622312411) (((55 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_29461dd13ba78d7b
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((55 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt22 : (((55 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt23 : (-225943142620283361 : Int) * (19435315118006174982039357834312719726694762553960922661741451486622312411 : Int) * (((55 * 2 ^ 320 : Nat) : Int) : Int) = (-4391276175577818534334747913360418817363970843511104149480691711814069874587469841887093371 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((55 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G000082P01AtanDown ^ 2)) * q11EdgeS000G000082P01AtanH2) = N3.frac (-4391276175577818534334747913360418817363970843511104149480691711814069874587469841887093371) (((55 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((55 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt27 : (((165 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt28 : ((1 : Int) * ((55 * 2 ^ 320 : Nat) : Int) + (-4391276175577818534334747913360418817363970843511104149480691711814069874587469841887093371 : Int) * 3) * (((165 * 2 ^ 320 : Nat) : Int) : Int) = (117479273801821527798270590835081626221892296637703371813774839988146949475725606488853389120231567 : Int) * 3 * ((55 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G000082P01AtanDown ^ 2)) * q11EdgeS000G000082P01AtanH2)) = N3.frac (117479273801821527798270590835081626221892296637703371813774839988146949475725606488853389120231567) (((165 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((165 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt31 : (((165 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt32 : (117479273801821527798270590835081626221892296637703371813774839988146949475725606488853389120231567 : Int) * ((165 * 2 ^ 320 : Nat) : Int) = (117479273801821527798270590835081626221892296637703371813774839988146949475725606488853389120231567 : Int) * ((165 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G000082P01AtanDown ^ 2)) * q11EdgeS000G000082P01AtanH2)) = q11EdgeS000G000082P01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G000082P01AtanDown ^ 2) 1 4 q11EdgeS000G000082P01AtanH2 q11EdgeS000G000082P01AtanH1 q11EdgeS000G000082P01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_a5245679a88c26c3 : q11EdgeS000G000082P01AtanH0 = N3.frac (142023734446901200586982182588597438307814310044219789812412587929011280160896809922735080214610973447932922691306619783451) (((55 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G000082P01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G000082P01AtanH0_exact : hsum (-q11EdgeS000G000082P01AtanDown ^ 2) 0 6 = q11EdgeS000G000082P01AtanH0 := by
  have hBridge1 : q11EdgeS000G000082P01AtanDown = N3.frac (475334769) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (475334769 : Int) * (475334769 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (225943142620283361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G000082P01AtanDown * q11EdgeS000G000082P01AtanDown) = N3.frac (225943142620283361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G000082P01AtanDown ^ 2) = (q11EdgeS000G000082P01AtanDown * q11EdgeS000G000082P01AtanDown) := pow_two q11EdgeS000G000082P01AtanDown
  have hBridge8 : (q11EdgeS000G000082P01AtanDown ^ 2) = N3.frac (225943142620283361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G000082P01AtanDown ^ 2)) = N3.frac (-225943142620283361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (225943142620283361) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G000082P01AtanH0 = N3.frac (142023734446901200586982182588597438307814310044219789812412587929011280160896809922735080214610973447932922691306619783451) (((55 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_a5245679a88c26c3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G000082P01AtanH1 = N3.frac (117479273801821527798270590835081626221892296637703371813774839988146949475725606488853389120231567) (((165 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_46d2f3e3dc37062d
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((165 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt22 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt23 : (-225943142620283361 : Int) * (117479273801821527798270590835081626221892296637703371813774839988146949475725606488853389120231567 : Int) * (((55 * 2 ^ 400 : Nat) : Int) : Int) = (-8847878771844093371871568214780319508561387503393273676680724339050029455781895414215796607281041751767194492352229 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((165 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G000082P01AtanDown ^ 2)) * q11EdgeS000G000082P01AtanH1) = N3.frac (-8847878771844093371871568214780319508561387503393273676680724339050029455781895414215796607281041751767194492352229) (((55 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt27 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt28 : ((1 : Int) * ((55 * 2 ^ 400 : Nat) : Int) + (-8847878771844093371871568214780319508561387503393273676680724339050029455781895414215796607281041751767194492352229 : Int) * 1) * (((55 * 2 ^ 400 : Nat) : Int) : Int) = (142023734446901200586982182588597438307814310044219789812412587929011280160896809922735080214610973447932922691306619783451 : Int) * 1 * ((55 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G000082P01AtanDown ^ 2)) * q11EdgeS000G000082P01AtanH1)) = N3.frac (142023734446901200586982182588597438307814310044219789812412587929011280160896809922735080214610973447932922691306619783451) (((55 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt31 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt32 : (142023734446901200586982182588597438307814310044219789812412587929011280160896809922735080214610973447932922691306619783451 : Int) * ((55 * 2 ^ 400 : Nat) : Int) = (142023734446901200586982182588597438307814310044219789812412587929011280160896809922735080214610973447932922691306619783451 : Int) * ((55 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G000082P01AtanDown ^ 2)) * q11EdgeS000G000082P01AtanH1)) = q11EdgeS000G000082P01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G000082P01AtanDown ^ 2) 0 5 q11EdgeS000G000082P01AtanH1 q11EdgeS000G000082P01AtanH0 q11EdgeS000G000082P01AtanH1_exact hBridge33
theorem q11EdgeS000G000082P01AtanP0_exact : (q11EdgeS000G000082P01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G000082P01AtanP0 := by
  have hBridge1 : q11EdgeS000G000082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G000082P01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_966837a4d07207fc : q11EdgeS000G000082P01AtanP1 = N3.frac (225943142620283361) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G000082P01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G000082P01AtanP1_exact : (q11EdgeS000G000082P01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G000082P01AtanP1 := by
  have hBridge1 : q11EdgeS000G000082P01AtanP1 = N3.frac (225943142620283361) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_966837a4d07207fc
  have hBridge2 : q11EdgeS000G000082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G000082P01AtanDown = N3.frac (475334769) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (475334769 : Int) * (475334769 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (225943142620283361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G000082P01AtanDown * q11EdgeS000G000082P01AtanDown) = N3.frac (225943142620283361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G000082P01AtanDown ^ 2) = (q11EdgeS000G000082P01AtanDown * q11EdgeS000G000082P01AtanDown) := pow_two q11EdgeS000G000082P01AtanDown
  have hBridge10 : (q11EdgeS000G000082P01AtanDown ^ 2) = N3.frac (225943142620283361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (225943142620283361 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (225943142620283361 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G000082P01AtanP0 * (q11EdgeS000G000082P01AtanDown ^ 2)) = N3.frac (225943142620283361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (225943142620283361 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (225943142620283361 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G000082P01AtanP0 * (q11EdgeS000G000082P01AtanDown ^ 2)) = q11EdgeS000G000082P01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G000082P01AtanDown ^ 2) 0 q11EdgeS000G000082P01AtanP0 q11EdgeS000G000082P01AtanP1 q11EdgeS000G000082P01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_dd83674accebb387 : q11EdgeS000G000082P01AtanP2 = N3.frac (51050303697129707414071971933456321) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G000082P01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G000082P01AtanP2_exact : (q11EdgeS000G000082P01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G000082P01AtanP2 := by
  have hBridge1 : q11EdgeS000G000082P01AtanP2 = N3.frac (51050303697129707414071971933456321) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_dd83674accebb387
  have hBridge2 : q11EdgeS000G000082P01AtanP1 = N3.frac (225943142620283361) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_966837a4d07207fc
  have hBridge3 : q11EdgeS000G000082P01AtanDown = N3.frac (475334769) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (475334769 : Int) * (475334769 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (225943142620283361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G000082P01AtanDown * q11EdgeS000G000082P01AtanDown) = N3.frac (225943142620283361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G000082P01AtanDown ^ 2) = (q11EdgeS000G000082P01AtanDown * q11EdgeS000G000082P01AtanDown) := pow_two q11EdgeS000G000082P01AtanDown
  have hBridge10 : (q11EdgeS000G000082P01AtanDown ^ 2) = N3.frac (225943142620283361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (225943142620283361 : Int) * (225943142620283361 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (51050303697129707414071971933456321 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G000082P01AtanP1 * (q11EdgeS000G000082P01AtanDown ^ 2)) = N3.frac (51050303697129707414071971933456321) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (51050303697129707414071971933456321 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (51050303697129707414071971933456321 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G000082P01AtanP1 * (q11EdgeS000G000082P01AtanDown ^ 2)) = q11EdgeS000G000082P01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G000082P01AtanDown ^ 2) 1 q11EdgeS000G000082P01AtanP1 q11EdgeS000G000082P01AtanP2 q11EdgeS000G000082P01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_ac5a0b88cf538797 : q11EdgeS000G000082P01AtanP3 = N3.frac (11534466049049356432002457320528117533282537136574881) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G000082P01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G000082P01AtanP3_exact : (q11EdgeS000G000082P01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G000082P01AtanP3 := by
  have hBridge1 : q11EdgeS000G000082P01AtanP3 = N3.frac (11534466049049356432002457320528117533282537136574881) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_ac5a0b88cf538797
  have hBridge2 : q11EdgeS000G000082P01AtanP2 = N3.frac (51050303697129707414071971933456321) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_dd83674accebb387
  have hBridge3 : q11EdgeS000G000082P01AtanDown = N3.frac (475334769) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (475334769 : Int) * (475334769 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (225943142620283361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G000082P01AtanDown * q11EdgeS000G000082P01AtanDown) = N3.frac (225943142620283361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G000082P01AtanDown ^ 2) = (q11EdgeS000G000082P01AtanDown * q11EdgeS000G000082P01AtanDown) := pow_two q11EdgeS000G000082P01AtanDown
  have hBridge10 : (q11EdgeS000G000082P01AtanDown ^ 2) = N3.frac (225943142620283361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (51050303697129707414071971933456321 : Int) * (225943142620283361 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (11534466049049356432002457320528117533282537136574881 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G000082P01AtanP2 * (q11EdgeS000G000082P01AtanDown ^ 2)) = N3.frac (11534466049049356432002457320528117533282537136574881) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (11534466049049356432002457320528117533282537136574881 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (11534466049049356432002457320528117533282537136574881 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G000082P01AtanP2 * (q11EdgeS000G000082P01AtanDown ^ 2)) = q11EdgeS000G000082P01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G000082P01AtanDown ^ 2) 2 q11EdgeS000G000082P01AtanP2 q11EdgeS000G000082P01AtanP3 q11EdgeS000G000082P01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_3a27ad725bbadf83 : q11EdgeS000G000082P01AtanP4 = N3.frac (2606133507569175073569270221250476161851381052916933229098085214855041) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G000082P01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G000082P01AtanP4_exact : (q11EdgeS000G000082P01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G000082P01AtanP4 := by
  have hBridge1 : q11EdgeS000G000082P01AtanP4 = N3.frac (2606133507569175073569270221250476161851381052916933229098085214855041) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_3a27ad725bbadf83
  have hBridge2 : q11EdgeS000G000082P01AtanP3 = N3.frac (11534466049049356432002457320528117533282537136574881) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_ac5a0b88cf538797
  have hBridge3 : q11EdgeS000G000082P01AtanDown = N3.frac (475334769) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (475334769 : Int) * (475334769 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (225943142620283361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G000082P01AtanDown * q11EdgeS000G000082P01AtanDown) = N3.frac (225943142620283361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G000082P01AtanDown ^ 2) = (q11EdgeS000G000082P01AtanDown * q11EdgeS000G000082P01AtanDown) := pow_two q11EdgeS000G000082P01AtanDown
  have hBridge10 : (q11EdgeS000G000082P01AtanDown ^ 2) = N3.frac (225943142620283361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (11534466049049356432002457320528117533282537136574881 : Int) * (225943142620283361 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (2606133507569175073569270221250476161851381052916933229098085214855041 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G000082P01AtanP3 * (q11EdgeS000G000082P01AtanDown ^ 2)) = N3.frac (2606133507569175073569270221250476161851381052916933229098085214855041) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2606133507569175073569270221250476161851381052916933229098085214855041 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (2606133507569175073569270221250476161851381052916933229098085214855041 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G000082P01AtanP3 * (q11EdgeS000G000082P01AtanDown ^ 2)) = q11EdgeS000G000082P01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G000082P01AtanDown ^ 2) 3 q11EdgeS000G000082P01AtanP3 q11EdgeS000G000082P01AtanP4 q11EdgeS000G000082P01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_84bf04b69212bed7 : q11EdgeS000G000082P01AtanP5 = N3.frac (588837994788201449760048923067336952159260548658874780781661396785636333813513959272801) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G000082P01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G000082P01AtanP5_exact : (q11EdgeS000G000082P01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G000082P01AtanP5 := by
  have hBridge1 : q11EdgeS000G000082P01AtanP5 = N3.frac (588837994788201449760048923067336952159260548658874780781661396785636333813513959272801) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_84bf04b69212bed7
  have hBridge2 : q11EdgeS000G000082P01AtanP4 = N3.frac (2606133507569175073569270221250476161851381052916933229098085214855041) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_3a27ad725bbadf83
  have hBridge3 : q11EdgeS000G000082P01AtanDown = N3.frac (475334769) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (475334769 : Int) * (475334769 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (225943142620283361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G000082P01AtanDown * q11EdgeS000G000082P01AtanDown) = N3.frac (225943142620283361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G000082P01AtanDown ^ 2) = (q11EdgeS000G000082P01AtanDown * q11EdgeS000G000082P01AtanDown) := pow_two q11EdgeS000G000082P01AtanDown
  have hBridge10 : (q11EdgeS000G000082P01AtanDown ^ 2) = N3.frac (225943142620283361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2606133507569175073569270221250476161851381052916933229098085214855041 : Int) * (225943142620283361 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (588837994788201449760048923067336952159260548658874780781661396785636333813513959272801 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G000082P01AtanP4 * (q11EdgeS000G000082P01AtanDown ^ 2)) = N3.frac (588837994788201449760048923067336952159260548658874780781661396785636333813513959272801) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (588837994788201449760048923067336952159260548658874780781661396785636333813513959272801 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (588837994788201449760048923067336952159260548658874780781661396785636333813513959272801 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G000082P01AtanP4 * (q11EdgeS000G000082P01AtanDown ^ 2)) = q11EdgeS000G000082P01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G000082P01AtanDown ^ 2) 4 q11EdgeS000G000082P01AtanP4 q11EdgeS000G000082P01AtanP5 q11EdgeS000G000082P01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_058324a8e74e1854 : q11EdgeS000G000082P01AtanP6 = N3.frac (133043907036672270579466678153786178068205206765472394551200683471242512093335287680521078958892120164161) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS000G000082P01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G000082P01AtanP6_exact : (q11EdgeS000G000082P01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G000082P01AtanP6 := by
  have hBridge1 : q11EdgeS000G000082P01AtanP6 = N3.frac (133043907036672270579466678153786178068205206765472394551200683471242512093335287680521078958892120164161) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_058324a8e74e1854
  have hBridge2 : q11EdgeS000G000082P01AtanP5 = N3.frac (588837994788201449760048923067336952159260548658874780781661396785636333813513959272801) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_84bf04b69212bed7
  have hBridge3 : q11EdgeS000G000082P01AtanDown = N3.frac (475334769) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (475334769 : Int) * (475334769 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (225943142620283361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G000082P01AtanDown * q11EdgeS000G000082P01AtanDown) = N3.frac (225943142620283361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G000082P01AtanDown ^ 2) = (q11EdgeS000G000082P01AtanDown * q11EdgeS000G000082P01AtanDown) := pow_two q11EdgeS000G000082P01AtanDown
  have hBridge10 : (q11EdgeS000G000082P01AtanDown ^ 2) = N3.frac (225943142620283361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (588837994788201449760048923067336952159260548658874780781661396785636333813513959272801 : Int) * (225943142620283361 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (133043907036672270579466678153786178068205206765472394551200683471242512093335287680521078958892120164161 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G000082P01AtanP5 * (q11EdgeS000G000082P01AtanDown ^ 2)) = N3.frac (133043907036672270579466678153786178068205206765472394551200683471242512093335287680521078958892120164161) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (133043907036672270579466678153786178068205206765472394551200683471242512093335287680521078958892120164161 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (133043907036672270579466678153786178068205206765472394551200683471242512093335287680521078958892120164161 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G000082P01AtanP5 * (q11EdgeS000G000082P01AtanDown ^ 2)) = q11EdgeS000G000082P01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G000082P01AtanDown ^ 2) 5 q11EdgeS000G000082P01AtanP5 q11EdgeS000G000082P01AtanP6 q11EdgeS000G000082P01AtanP5_exact hBridge19
def q11EdgeS000G000082P01AtanSeries : QI := ⟨((81613154347844883916265901330016582539215108439553758873742977334117306263564824487525662916431353251338986003368382037271203385447282679849023036803824029 : Rat) / (55 * 2 ^ 520)), ((81613154519541054183645474056004430177839790366759733239524783369206044966263117718820639018152987835362625107123415185555875998051946044679706166204515939 : Rat) / (55 * 2 ^ 520))⟩
def q11EdgeS000G000082P01AtanShifted : QI := ⟨((81613154347844883916265901330016582539215108439553758873742977334117306263564824487525662916431353251338986003368382037271203385447282679849023036803824029 : Rat) / (55 * 2 ^ 520)), ((81613154519541054183645474056004430177839790366759733239524783369206044966263117718820639018152987835362625107123415185555875998051946044679706166204515939 : Rat) / (55 * 2 ^ 520))⟩
def q11EdgeS000G000082P01AtanPositive : QI := ⟨((5654456289966067083939980817244580095251936176255904117395920843423679950323708216522680284893648464256160265767967633681851221344418831312330936918907490129388090325346153 : Rat) / (1049041748046875 * 2 ^ 520)), ((5654456289969341928514170751994067908885828923024872652661658933172153942337533385492202897728939360514531153327757387299284061985992418374116347923533987978551697520056471 : Rat) / (1049041748046875 * 2 ^ 520))⟩
def q11EdgeS000G000082P01AtanValue : QI := ⟨((863316745719 : Rat) / 549755813888), ((107914593215 : Rat) / 68719476736)⟩
private theorem root158SharedFracBridge_13c87c5d94a4ad4c : q11EdgeS000G000082P01AtanSeries.lo = N3.frac (81613154347844883916265901330016582539215108439553758873742977334117306263564824487525662916431353251338986003368382037271203385447282679849023036803824029) (((55 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G000082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_fd461f729eb78340 : q11EdgeS000G000082P01AtanSeries.hi = N3.frac (81613154519541054183645474056004430177839790366759733239524783369206044966263117718820639018152987835362625107123415185555875998051946044679706166204515939) (((55 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G000082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G000082P01AtanSeries_exact : atser q11EdgeS000G000082P01AtanRatio = q11EdgeS000G000082P01AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G000082P01AtanRatio q11EdgeS000G000082P01AtanDown q11EdgeS000G000082P01AtanUp q11EdgeS000G000082P01AtanH0 q11EdgeS000G000082P01AtanP6 q11EdgeS000G000082P01AtanSeries
    q11EdgeS000G000082P01AtanDown_exact q11EdgeS000G000082P01AtanUp_exact q11EdgeS000G000082P01AtanH0_exact q11EdgeS000G000082P01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G000082P01AtanDown = N3.frac (475334769) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G000082P01AtanUp = N3.frac (237667385) (549755813888) := rfl
  have hBridge6 : q11EdgeS000G000082P01AtanH0 = N3.frac (142023734446901200586982182588597438307814310044219789812412587929011280160896809922735080214610973447932922691306619783451) (((55 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_a5245679a88c26c3
  have hBridge7 : q11EdgeS000G000082P01AtanP6 = N3.frac (133043907036672270579466678153786178068205206765472394551200683471242512093335287680521078958892120164161) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_058324a8e74e1854
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (475334769 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 475334769 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G000082P01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt14 : (((55 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt15 : (475334769 : Int) * (142023734446901200586982182588597438307814310044219789812412587929011280160896809922735080214610973447932922691306619783451 : Int) * (((55 * 2 ^ 440 : Nat) : Int) : Int) = (67508819005835124946835840167866785372036665959763593575711690815928765253674167977460187202008577488738329334967090422937511107819 : Int) * 1099511627776 * ((55 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G000082P01AtanDown * q11EdgeS000G000082P01AtanH0) = N3.frac (67508819005835124946835840167866785372036665959763593575711690815928765253674167977460187202008577488738329334967090422937511107819) (((55 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (475334769 : Int) * (133043907036672270579466678153786178068205206765472394551200683471242512093335287680521078958892120164161 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (63240394818134088264596289603427299427443188202463057839871835550445177628865235409169032866555746434151711013809 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G000082P01AtanDown * q11EdgeS000G000082P01AtanP6) = N3.frac (63240394818134088264596289603427299427443188202463057839871835550445177628865235409169032866555746434151711013809) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (63240394818134088264596289603427299427443188202463057839871835550445177628865235409169032866555746434151711013809 : Int) * 1 * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (4864645755241083712661253046417484571341783707881773679990141196188090586835787339166848682042749725703977770293 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G000082P01AtanDown * q11EdgeS000G000082P01AtanP6) / (13 : Rat)) = N3.frac (4864645755241083712661253046417484571341783707881773679990141196188090586835787339166848682042749725703977770293) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((55 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt30 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt31 : (((55 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt32 : ((67508819005835124946835840167866785372036665959763593575711690815928765253674167977460187202008577488738329334967090422937511107819 : Int) * ((1 * 2 ^ 520 : Nat) : Int) - (4864645755241083712661253046417484571341783707881773679990141196188090586835787339166848682042749725703977770293 : Int) * ((55 * 2 ^ 440 : Nat) : Int)) * (((55 * 2 ^ 520 : Nat) : Int) : Int) = (81613154347844883916265901330016582539215108439553758873742977334117306263564824487525662916431353251338986003368382037271203385447282679849023036803824029 : Int) * ((55 * 2 ^ 440 : Nat) : Int) * ((1 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G000082P01AtanDown * q11EdgeS000G000082P01AtanH0) - ((q11EdgeS000G000082P01AtanDown * q11EdgeS000G000082P01AtanP6) / (13 : Rat))) = N3.frac (81613154347844883916265901330016582539215108439553758873742977334117306263564824487525662916431353251338986003368382037271203385447282679849023036803824029) (((55 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((55 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt35 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt36 : (((55 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt37 : ((67508819005835124946835840167866785372036665959763593575711690815928765253674167977460187202008577488738329334967090422937511107819 : Int) * ((1 * 2 ^ 520 : Nat) : Int) + (4864645755241083712661253046417484571341783707881773679990141196188090586835787339166848682042749725703977770293 : Int) * ((55 * 2 ^ 440 : Nat) : Int)) * (((55 * 2 ^ 520 : Nat) : Int) : Int) = (81613154347844883916265901330016582539215643550586835392951370071952412186867672083733529911536152166870566693332933973878511738802307382318850474358556259 : Int) * ((55 * 2 ^ 440 : Nat) : Int) * ((1 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G000082P01AtanDown * q11EdgeS000G000082P01AtanH0) + ((q11EdgeS000G000082P01AtanDown * q11EdgeS000G000082P01AtanP6) / (13 : Rat))) = N3.frac (81613154347844883916265901330016582539215643550586835392951370071952412186867672083733529911536152166870566693332933973878511738802307382318850474358556259) (((55 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((237667385 : Int) * 1099511627776 - (475334769 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS000G000082P01AtanUp - q11EdgeS000G000082P01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((55 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((55 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt47 : ((81613154347844883916265901330016582539215643550586835392951370071952412186867672083733529911536152166870566693332933973878511738802307382318850474358556259 : Int) * 1099511627776 + (1 : Int) * ((55 * 2 ^ 520 : Nat) : Int)) * (((55 * 2 ^ 520 : Nat) : Int) : Int) = (81613154519541054183645474056004430177839790366759733239524783369206044966263117718820639018152987835362625107123415185555875998051946044679706166204515939 : Int) * ((55 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G000082P01AtanDown * q11EdgeS000G000082P01AtanH0) + ((q11EdgeS000G000082P01AtanDown * q11EdgeS000G000082P01AtanP6) / (13 : Rat))) + (q11EdgeS000G000082P01AtanUp - q11EdgeS000G000082P01AtanDown)) = N3.frac (81613154519541054183645474056004430177839790366759733239524783369206044966263117718820639018152987835362625107123415185555875998051946044679706166204515939) (((55 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G000082P01AtanSeries.lo = N3.frac (81613154347844883916265901330016582539215108439553758873742977334117306263564824487525662916431353251338986003368382037271203385447282679849023036803824029) (((55 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_13c87c5d94a4ad4c
  have hBridge52 : q11EdgeS000G000082P01AtanSeries.hi = N3.frac (81613154519541054183645474056004430177839790366759733239524783369206044966263117718820639018152987835362625107123415185555875998051946044679706166204515939) (((55 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fd461f729eb78340
  have hInt53 : (((55 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt54 : (((55 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt55 : (81613154347844883916265901330016582539215108439553758873742977334117306263564824487525662916431353251338986003368382037271203385447282679849023036803824029 : Int) * ((55 * 2 ^ 520 : Nat) : Int) = (81613154347844883916265901330016582539215108439553758873742977334117306263564824487525662916431353251338986003368382037271203385447282679849023036803824029 : Int) * ((55 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G000082P01AtanDown * q11EdgeS000G000082P01AtanH0) - ((q11EdgeS000G000082P01AtanDown * q11EdgeS000G000082P01AtanP6) / (13 : Rat))) = q11EdgeS000G000082P01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((55 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt58 : (((55 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt59 : (81613154519541054183645474056004430177839790366759733239524783369206044966263117718820639018152987835362625107123415185555875998051946044679706166204515939 : Int) * ((55 * 2 ^ 520 : Nat) : Int) = (81613154519541054183645474056004430177839790366759733239524783369206044966263117718820639018152987835362625107123415185555875998051946044679706166204515939 : Int) * ((55 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G000082P01AtanDown * q11EdgeS000G000082P01AtanH0) + ((q11EdgeS000G000082P01AtanDown * q11EdgeS000G000082P01AtanP6) / (13 : Rat))) + (q11EdgeS000G000082P01AtanUp - q11EdgeS000G000082P01AtanDown)) = q11EdgeS000G000082P01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_7c2e03f4570c7861 : q11EdgeS000G000082P01AtanShifted.lo = N3.frac (81613154347844883916265901330016582539215108439553758873742977334117306263564824487525662916431353251338986003368382037271203385447282679849023036803824029) (((55 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G000082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e5d06cfc7f92a97c : q11EdgeS000G000082P01AtanShifted.hi = N3.frac (81613154519541054183645474056004430177839790366759733239524783369206044966263117718820639018152987835362625107123415185555875998051946044679706166204515939) (((55 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G000082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G000082P01AtanShifted_exact : atanS q11EdgeS000G000082P01AtanReduced = q11EdgeS000G000082P01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G000082P01AtanReduced q11EdgeS000G000082P01AtanRatio q11EdgeS000G000082P01AtanIndex q11EdgeS000G000082P01AtanSeries q11EdgeS000G000082P01AtanShifted
    q11EdgeS000G000082P01AtanIndex_exact q11EdgeS000G000082P01AtanRatio_exact q11EdgeS000G000082P01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G000082P01AtanSeries.lo = N3.frac (81613154347844883916265901330016582539215108439553758873742977334117306263564824487525662916431353251338986003368382037271203385447282679849023036803824029) (((55 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_13c87c5d94a4ad4c
  have hBridge5 : q11EdgeS000G000082P01AtanSeries.hi = N3.frac (81613154519541054183645474056004430177839790366759733239524783369206044966263117718820639018152987835362625107123415185555875998051946044679706166204515939) (((55 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fd461f729eb78340
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((55 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt8 : (((55 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt9 : ((0 : Int) * ((55 * 2 ^ 520 : Nat) : Int) + (81613154347844883916265901330016582539215108439553758873742977334117306263564824487525662916431353251338986003368382037271203385447282679849023036803824029 : Int) * 1) * (((55 * 2 ^ 520 : Nat) : Int) : Int) = (81613154347844883916265901330016582539215108439553758873742977334117306263564824487525662916431353251338986003368382037271203385447282679849023036803824029 : Int) * 1 * ((55 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G000082P01AtanSeries.lo) = N3.frac (81613154347844883916265901330016582539215108439553758873742977334117306263564824487525662916431353251338986003368382037271203385447282679849023036803824029) (((55 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((55 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt13 : (((55 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt14 : ((0 : Int) * ((55 * 2 ^ 520 : Nat) : Int) + (81613154519541054183645474056004430177839790366759733239524783369206044966263117718820639018152987835362625107123415185555875998051946044679706166204515939 : Int) * 1) * (((55 * 2 ^ 520 : Nat) : Int) : Int) = (81613154519541054183645474056004430177839790366759733239524783369206044966263117718820639018152987835362625107123415185555875998051946044679706166204515939 : Int) * 1 * ((55 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G000082P01AtanSeries.hi) = N3.frac (81613154519541054183645474056004430177839790366759733239524783369206044966263117718820639018152987835362625107123415185555875998051946044679706166204515939) (((55 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G000082P01AtanShifted.lo = N3.frac (81613154347844883916265901330016582539215108439553758873742977334117306263564824487525662916431353251338986003368382037271203385447282679849023036803824029) (((55 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7c2e03f4570c7861
  have hBridge17 : q11EdgeS000G000082P01AtanShifted.hi = N3.frac (81613154519541054183645474056004430177839790366759733239524783369206044966263117718820639018152987835362625107123415185555875998051946044679706166204515939) (((55 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e5d06cfc7f92a97c
  have hInt18 : (((55 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt19 : (((55 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt20 : (81613154347844883916265901330016582539215108439553758873742977334117306263564824487525662916431353251338986003368382037271203385447282679849023036803824029 : Int) * ((55 * 2 ^ 520 : Nat) : Int) = (81613154347844883916265901330016582539215108439553758873742977334117306263564824487525662916431353251338986003368382037271203385447282679849023036803824029 : Int) * ((55 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G000082P01AtanSeries.lo) = q11EdgeS000G000082P01AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((55 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt23 : (((55 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt24 : (81613154519541054183645474056004430177839790366759733239524783369206044966263117718820639018152987835362625107123415185555875998051946044679706166204515939 : Int) * ((55 * 2 ^ 520 : Nat) : Int) = (81613154519541054183645474056004430177839790366759733239524783369206044966263117718820639018152987835362625107123415185555875998051946044679706166204515939 : Int) * ((55 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G000082P01AtanSeries.hi) = q11EdgeS000G000082P01AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G000082P01AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_0a475a5bfd2b5a20 : q11EdgeS000G000082P01AtanPositive.lo = N3.frac (5654456289966067083939980817244580095251936176255904117395920843423679950323708216522680284893648464256160265767967633681851221344418831312330936918907490129388090325346153) (((1049041748046875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G000082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_16e8eccfd0fea8fc : q11EdgeS000G000082P01AtanPositive.hi = N3.frac (5654456289969341928514170751994067908885828923024872652661658933172153942337533385492202897728939360514531153327757387299284061985992418374116347923533987978551697520056471) (((1049041748046875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G000082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G000082P01AtanPositive_exact : atanP q11EdgeS000G000082P01AtanMagnitude = q11EdgeS000G000082P01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G000082P01AtanMagnitude q11EdgeS000G000082P01AtanReduced q11EdgeS000G000082P01AtanShifted q11EdgeS000G000082P01AtanPositive
    q11EdgeS000G000082P01AtanReduced_exact q11EdgeS000G000082P01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G000082P01AtanMagnitude = N3.frac (29019998896566691841) (12545765000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (12545765000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12545764999999999 rfl
  have hInt7 : (1 : Int) * 12545765000000000 < (29019998896566691841 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29007453131566691840 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G000082P01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G000082P01AtanShifted.lo = N3.frac (81613154347844883916265901330016582539215108439553758873742977334117306263564824487525662916431353251338986003368382037271203385447282679849023036803824029) (((55 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7c2e03f4570c7861
  have hBridge24 : q11EdgeS000G000082P01AtanShifted.hi = N3.frac (81613154519541054183645474056004430177839790366759733239524783369206044966263117718820639018152987835362625107123415185555875998051946044679706166204515939) (((55 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e5d06cfc7f92a97c
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((55 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt32 : (((1049041748046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1049041748046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1049041748046874)
  have hInt33 : ((157079632679489661923 : Int) * ((55 * 2 ^ 520 : Nat) : Int) - (81613154519541054183645474056004430177839790366759733239524783369206044966263117718820639018152987835362625107123415185555875998051946044679706166204515939 : Int) * 100000000000000000000) * (((1049041748046875 * 2 ^ 520 : Nat) : Int) : Int) = (5654456289966067083939980817244580095251936176255904117395920843423679950323708216522680284893648464256160265767967633681851221344418831312330936918907490129388090325346153 : Int) * 100000000000000000000 * ((55 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G000082P01AtanShifted.hi) = N3.frac (5654456289966067083939980817244580095251936176255904117395920843423679950323708216522680284893648464256160265767967633681851221344418831312330936918907490129388090325346153) (((1049041748046875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((55 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt42 : (((1049041748046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1049041748046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1049041748046874)
  have hInt43 : ((314159265358979323847 : Int) * ((55 * 2 ^ 520 : Nat) : Int) - (81613154347844883916265901330016582539215108439553758873742977334117306263564824487525662916431353251338986003368382037271203385447282679849023036803824029 : Int) * 200000000000000000000) * (((1049041748046875 * 2 ^ 520 : Nat) : Int) : Int) = (5654456289969341928514170751994067908885828923024872652661658933172153942337533385492202897728939360514531153327757387299284061985992418374116347923533987978551697520056471 : Int) * 200000000000000000000 * ((55 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G000082P01AtanShifted.lo) = N3.frac (5654456289969341928514170751994067908885828923024872652661658933172153942337533385492202897728939360514531153327757387299284061985992418374116347923533987978551697520056471) (((1049041748046875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G000082P01AtanPositive.lo = N3.frac (5654456289966067083939980817244580095251936176255904117395920843423679950323708216522680284893648464256160265767967633681851221344418831312330936918907490129388090325346153) (((1049041748046875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0a475a5bfd2b5a20
  have hBridge46 : q11EdgeS000G000082P01AtanPositive.hi = N3.frac (5654456289969341928514170751994067908885828923024872652661658933172153942337533385492202897728939360514531153327757387299284061985992418374116347923533987978551697520056471) (((1049041748046875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_16e8eccfd0fea8fc
  have hInt47 : (((1049041748046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1049041748046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1049041748046874)
  have hInt48 : (((1049041748046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1049041748046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1049041748046874)
  have hInt49 : (5654456289966067083939980817244580095251936176255904117395920843423679950323708216522680284893648464256160265767967633681851221344418831312330936918907490129388090325346153 : Int) * ((1049041748046875 * 2 ^ 520 : Nat) : Int) = (5654456289966067083939980817244580095251936176255904117395920843423679950323708216522680284893648464256160265767967633681851221344418831312330936918907490129388090325346153 : Int) * ((1049041748046875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G000082P01AtanShifted.hi) = q11EdgeS000G000082P01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((1049041748046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1049041748046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1049041748046874)
  have hInt52 : (((1049041748046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1049041748046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1049041748046874)
  have hInt53 : (5654456289969341928514170751994067908885828923024872652661658933172153942337533385492202897728939360514531153327757387299284061985992418374116347923533987978551697520056471 : Int) * ((1049041748046875 * 2 ^ 520 : Nat) : Int) = (5654456289969341928514170751994067908885828923024872652661658933172153942337533385492202897728939360514531153327757387299284061985992418374116347923533987978551697520056471 : Int) * ((1049041748046875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G000082P01AtanShifted.lo) = q11EdgeS000G000082P01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G000082P01AtanValue_exact : atanI q11EdgeS000G000082P01AtanArgument = q11EdgeS000G000082P01AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G000082P01AtanArgument q11EdgeS000G000082P01AtanMagnitude q11EdgeS000G000082P01AtanPositive q11EdgeS000G000082P01AtanValue
    q11EdgeS000G000082P01AtanMagnitude_exact q11EdgeS000G000082P01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G000082P01AtanArgument = N3.frac (29019998896566691841) (12545765000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (12545765000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12545764999999999 rfl
  have hInt7 : (0 : Int) * 12545765000000000 ≤ (29019998896566691841 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29019998896566691841 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G000082P01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G000082P01AtanPositive.lo = N3.frac (5654456289966067083939980817244580095251936176255904117395920843423679950323708216522680284893648464256160265767967633681851221344418831312330936918907490129388090325346153) (((1049041748046875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0a475a5bfd2b5a20
  have hBridge10 : q11EdgeS000G000082P01AtanPositive.hi = N3.frac (5654456289969341928514170751994067908885828923024872652661658933172153942337533385492202897728939360514531153327757387299284061985992418374116347923533987978551697520056471) (((1049041748046875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_16e8eccfd0fea8fc
  have hInt11 : 0 < ((1049041748046875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 1049041748046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1049041748046874)
  have hInt12 : (1726633491438 : Int) * ((1049041748046875 * 2 ^ 520 : Nat) : Int) ≤ (5654456289966067083939980817244580095251936176255904117395920843423679950323708216522680284893648464256160265767967633681851221344418831312330936918907490129388090325346153 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1552317685944646375912171438021053750420576279833902069574513317542853206876947213654290443059805858131991025418724945223582462187601101729956860383195248449466115689545728 rfl
  have hInt13 : (5654456289966067083939980817244580095251936176255904117395920843423679950323708216522680284893648464256160265767967633681851221344418831312330936918907490129388090325346153 : Int) * 1099511627776 < ((1726633491438 : Int)+1) * ((1049041748046875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2048411982741109681102337228489305317017729970813469198857107187362893969168194796717306658498688714733984327121591132886556520012872830628704519965118351550533884310454271 rfl
  have hBridge14 : (rdn q11EdgeS000G000082P01AtanPositive.lo) = N3.frac (1726633491438) 1099511627776 := root129_rdn_cert (1726633491438 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((1049041748046875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 1049041748046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1049041748046874)
  have hInt16 : ((1726633491440 : Int)-1) * ((1049041748046875 * 2 ^ 520 : Nat) : Int) < (5654456289969341928514170751994067908885828923024872652661658933172153942337533385492202897728939360514531153327757387299284061985992418374116347923533987978551697520056471 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1552317705739867071902235522387434406330628843744678582572310183758841860789857775454017265016633732060316197107975851289626368378057507877359597070922315245272836652138495 rfl
  have hInt17 : (5654456289969341928514170751994067908885828923024872652661658933172153942337533385492202897728939360514531153327757387299284061985992418374116347923533987978551697520056471 : Int) * 1099511627776 ≤ (1726633491440 : Int) * ((1049041748046875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2048411962945888985112273144122924661107677406902692685859310321146905315255284234917579836541860840805659155432340226820512613822416424481301783277391284754727163347861504 rfl
  have hBridge18 : (rup q11EdgeS000G000082P01AtanPositive.hi) = N3.frac (1726633491440) 1099511627776 := root129_rup_cert (1726633491440 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G000082P01AtanValue.lo = N3.frac (863316745719) (549755813888) := rfl
  have hBridge20 : q11EdgeS000G000082P01AtanValue.hi = N3.frac (107914593215) (68719476736) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1726633491438 : Int) * 549755813888 = (863316745719 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G000082P01AtanPositive.lo) = q11EdgeS000G000082P01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1726633491440 : Int) * 68719476736 = (107914593215 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G000082P01AtanPositive.hi) = q11EdgeS000G000082P01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G000082P01 : EV := ⟨⟨((-649059949215 : Rat) / 1099511627776), ((-162264987303 : Rat) / 274877906944)⟩, ⟨((1558503018209 : Rat) / 2199023255552), ((1558503018211 : Rat) / 2199023255552)⟩, ⟨((863316745719 : Rat) / 549755813888), ((107914593215 : Rat) / 68719476736)⟩⟩
theorem q11EdgeS000G000082P01AtU_exact : edge q11EdgeS000G000082P01U q11EdgeS000G000082Y = q11EdgeS000G000082P01 := by
  refine q11Edge082_exact q11EdgeS000G000082P01U q11EdgeS000G000082Y q11EdgeS000G000082P01LogArgument q11EdgeS000G000082P01AtanArgument q11EdgeS000G000082P01LogValue q11EdgeS000G000082P01AtanValue q11EdgeS000G000082P01
    q11EdgeS000G000082P01LogArgument_exact q11EdgeS000G000082P01AtanArgument_exact q11EdgeS000G000082P01LogValue_exact q11EdgeS000G000082P01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G000082P01U = N3.frac (203139992275966842887) (100000014706841502500) := rfl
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
  have hInt18 : (0 : Int) * 100000014706841502500 ≤ (203139992275966842887 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 203139992275966842887 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G000082P01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (40000005882736601 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40000005882736600 rfl
  have hInt22 : (0 : Int) * 40000005882736601 ≤ (35128142000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 35128142000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G000082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G000082P01LogValue.lo = N3.frac (1558503018209) (1099511627776) := rfl
  have hBridge25 : q11EdgeS000G000082P01LogValue.hi = N3.frac (1558503018211) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1558503018209 : Int) * (2199023255552 : Int) = (1558503018209 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G000082P01LogValue.lo) = N3.frac (1558503018209) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1558503018211 : Int) * (2199023255552 : Int) = (1558503018211 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G000082P01LogValue.hi) = N3.frac (1558503018211) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G000082P01AtanValue.lo = N3.frac (863316745719) (549755813888) := rfl
  have hBridge37 : q11EdgeS000G000082P01AtanValue.hi = N3.frac (107914593215) (68719476736) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1558503018209 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-640520237343 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G000082P01LogValue.lo) - (1 : Rat)) = N3.frac (-640520237343) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (100000014706841502500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (219902357895886479714817146880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (203139992275966842887 : Int) * (-640520237343 : Int) * (219902357895886479714817146880000 : Int) = (-130115276066457468960779631329241 : Int) * 100000014706841502500 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS000G000082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G000082P01LogValue.lo) - (1 : Rat))) = N3.frac (-130115276066457468960779631329241) (219902357895886479714817146880000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (40000005882736601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (171798717106161312277200896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (35128142000000 : Int) * (863316745719 : Int) * (171798717106161312277200896 : Int) = (236927447145272844515625 : Int) * 40000005882736601 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS000G000082Y * q11EdgeS000G000082P01AtanValue.lo) = N3.frac (236927447145272844515625) (171798717106161312277200896) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (219902357895886479714817146880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (171798717106161312277200896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (219902357895886479714817146880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-130115276066457468960779631329241 : Int) * 171798717106161312277200896 + (236927447145272844515625 : Int) * 219902357895886479714817146880000) * (219902357895886479714817146880000 : Int) = (-129812008934111519719799631329241 : Int) * 219902357895886479714817146880000 * 171798717106161312277200896 := rfl
  have hBridge57 : ((q11EdgeS000G000082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G000082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS000G000082Y * q11EdgeS000G000082P01AtanValue.lo)) = N3.frac (-129812008934111519719799631329241) (219902357895886479714817146880000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1558503018211 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-640520237341 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G000082P01LogValue.hi) - (1 : Rat)) = N3.frac (-640520237341) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (100000014706841502500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (219902357895886479714817146880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (203139992275966842887 : Int) * (-640520237341 : Int) * (219902357895886479714817146880000 : Int) = (-130115276066051188976227697643467 : Int) * 100000014706841502500 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS000G000082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G000082P01LogValue.hi) - (1 : Rat))) = N3.frac (-130115276066051188976227697643467) (219902357895886479714817146880000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (40000005882736601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1651910741405397233434624 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (35128142000000 : Int) * (107914593215 : Int) * (1651910741405397233434624 : Int) = (2278148530245646953125 : Int) * 40000005882736601 * 68719476736 := rfl
  have hBridge72 : (q11EdgeS000G000082Y * q11EdgeS000G000082P01AtanValue.hi) = N3.frac (2278148530245646953125) (1651910741405397233434624) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (219902357895886479714817146880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1651910741405397233434624 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (219902357895886479714817146880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-130115276066051188976227697643467 : Int) * 1651910741405397233434624 + (2278148530245646953125 : Int) * 219902357895886479714817146880000) * (219902357895886479714817146880000 : Int) = (-129812008933704888453827697643467 : Int) * 219902357895886479714817146880000 * 1651910741405397233434624 := rfl
  have hBridge77 : ((q11EdgeS000G000082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G000082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS000G000082Y * q11EdgeS000G000082P01AtanValue.hi)) = N3.frac (-129812008933704888453827697643467) (219902357895886479714817146880000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (219902357895886479714817146880000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-649059949215 : Int) * 219902357895886479714817146880000 ≤ (-129812008934111519719799631329241 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 145221001674328977565537202601984 rfl
  have hInt80 : (-129812008934111519719799631329241 : Int) * 1099511627776 < ((-649059949215 : Int)+1) * 219902357895886479714817146880000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 74681356221557502149279944278015 rfl
  have hBridge81 : (rdn ((q11EdgeS000G000082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G000082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS000G000082Y * q11EdgeS000G000082P01AtanValue.lo))) = N3.frac (-649059949215) 1099511627776 := root129_rdn_cert (-649059949215 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (219902357895886479714817146880000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-649059949212 : Int)-1) * 219902357895886479714817146880000 < (-129812008933704888453827697643467 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 152512091035972423711600943300607 rfl
  have hInt84 : (-129812008933704888453827697643467 : Int) * 1099511627776 ≤ (-649059949212 : Int) * 219902357895886479714817146880000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 67390266859914056003216203579392 rfl
  have hBridge85 : (rup ((q11EdgeS000G000082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G000082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS000G000082Y * q11EdgeS000G000082P01AtanValue.hi))) = N3.frac (-649059949212) 1099511627776 := root129_rup_cert (-649059949212 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G000082P01.g.lo = N3.frac (-649059949215) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-649059949215 : Int) * 1099511627776 = (-649059949215 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G000082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G000082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS000G000082Y * q11EdgeS000G000082P01AtanValue.lo))) = q11EdgeS000G000082P01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G000082P01.g.hi = N3.frac (-162264987303) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-649059949212 : Int) * 274877906944 = (-162264987303 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G000082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G000082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS000G000082Y * q11EdgeS000G000082P01AtanValue.hi))) = q11EdgeS000G000082P01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G000082P01.l.lo = N3.frac (1558503018209) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1558503018209 : Int) * 2199023255552 = (1558503018209 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G000082P01LogValue.lo) = q11EdgeS000G000082P01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G000082P01.l.hi = N3.frac (1558503018211) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1558503018211 : Int) * 2199023255552 = (1558503018211 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G000082P01LogValue.hi) = q11EdgeS000G000082P01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G000082P01.a.lo = N3.frac (863316745719) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (863316745719 : Int) * 549755813888 = (863316745719 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS000G000082P01AtanValue.lo = q11EdgeS000G000082P01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G000082P01.a.hi = N3.frac (107914593215) (68719476736) := rfl
  have hInt112 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (107914593215 : Int) * 68719476736 = (107914593215 : Int) * 68719476736 := rfl
  have hBridge115 : q11EdgeS000G000082P01AtanValue.hi = q11EdgeS000G000082P01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G000082P01_exact : edge (q11EdgeS000G000082X - pinnedEdge 1) q11EdgeS000G000082Y = q11EdgeS000G000082P01 := by
  rw [q11EdgeS000G000082P01U_exact]
  exact q11EdgeS000G000082P01AtU_exact

end Li2Lean.P0.Q11Data
end
