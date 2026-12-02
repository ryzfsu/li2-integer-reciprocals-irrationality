/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S000G026.Coordinates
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
def q11EdgeS000G026082P05U : Rat := ((153097635720525721997 : Rat) / 100041322941352202500)
def q11EdgeS000G026082P05LogArgument : Rat := ((23460556226889302020998670249298129668009 : Rat) / 10008266295855922497567379151601006250000)
def q11EdgeS000G026082P05AtanArgument : Rat := ((153097635720525721997 : Rat) / 4655122305000000000)
theorem q11EdgeS000G026082P05U_exact : q11EdgeS000G026082X - pinnedEdge 5 = q11EdgeS000G026082P05U := by
  have hBridge1 : q11EdgeS000G026082X = N3.frac (481267586588417798369) (200082645882704405000) := rfl
  have hBridge2 : pinnedEdge 5 = N3.frac (28) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200082645882704405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (100041322941352202500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((481267586588417798369 : Int) * 32 - (28 : Int) * 200082645882704405000) * (100041322941352202500 : Int) = (153097635720525721997 : Int) * 200082645882704405000 * 32 := rfl
  have hBridge7 : (q11EdgeS000G026082X - pinnedEdge 5) = N3.frac (153097635720525721997) (100041322941352202500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G026082P05U = N3.frac (153097635720525721997) (100041322941352202500) := rfl
  have hInt9 : (100041322941352202500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (100041322941352202500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (153097635720525721997 : Int) * 100041322941352202500 = (153097635720525721997 : Int) * 100041322941352202500 := rfl
  have hBridge12 : (q11EdgeS000G026082X - pinnedEdge 5) = q11EdgeS000G026082P05U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G026082P05LogArgument_exact : q11EdgeS000G026082P05U ^ 2 + q11EdgeS000G026082Y ^ 2 = q11EdgeS000G026082P05LogArgument := by
  have hBridge1 : q11EdgeS000G026082P05U = N3.frac (153097635720525721997) (100041322941352202500) := rfl
  have hInt2 : (100041322941352202500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (100041322941352202500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (10008266295855922497567379151601006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (153097635720525721997 : Int) * (153097635720525721997 : Int) * (10008266295855922497567379151601006250000 : Int) = (23438886063214793507973670249298129668009 : Int) * 100041322941352202500 * 100041322941352202500 := rfl
  have hBridge6 : (q11EdgeS000G026082P05U * q11EdgeS000G026082P05U) = N3.frac (23438886063214793507973670249298129668009) (10008266295855922497567379151601006250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G026082P05U ^ 2) = (q11EdgeS000G026082P05U * q11EdgeS000G026082P05U) := pow_two q11EdgeS000G026082P05U
  have hBridge8 : (q11EdgeS000G026082P05U ^ 2) = N3.frac (23438886063214793507973670249298129668009) (10008266295855922497567379151601006250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G026082Y = N3.frac (1862048922000000) (40016529176540881) := rfl
  have hInt10 : (40016529176540881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (40016529176540881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1601322607336947599610780664256161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1862048922000000 : Int) * (1862048922000000 : Int) * (1601322607336947599610780664256161 : Int) = (3467226187921362084000000000000 : Int) * 40016529176540881 * 40016529176540881 := rfl
  have hBridge14 : (q11EdgeS000G026082Y * q11EdgeS000G026082Y) = N3.frac (3467226187921362084000000000000) (1601322607336947599610780664256161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS000G026082Y ^ 2) = (q11EdgeS000G026082Y * q11EdgeS000G026082Y) := pow_two q11EdgeS000G026082Y
  have hBridge16 : (q11EdgeS000G026082Y ^ 2) = N3.frac (3467226187921362084000000000000) (1601322607336947599610780664256161) := hBridge15.trans hBridge14
  have hInt17 : (10008266295855922497567379151601006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1601322607336947599610780664256161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (10008266295855922497567379151601006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((23438886063214793507973670249298129668009 : Int) * 1601322607336947599610780664256161 + (3467226187921362084000000000000 : Int) * 10008266295855922497567379151601006250000) * (10008266295855922497567379151601006250000 : Int) = (23460556226889302020998670249298129668009 : Int) * 10008266295855922497567379151601006250000 * 1601322607336947599610780664256161 := rfl
  have hBridge21 : ((q11EdgeS000G026082P05U ^ 2) + (q11EdgeS000G026082Y ^ 2)) = N3.frac (23460556226889302020998670249298129668009) (10008266295855922497567379151601006250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G026082P05LogArgument = N3.frac (23460556226889302020998670249298129668009) (10008266295855922497567379151601006250000) := rfl
  have hInt23 : (10008266295855922497567379151601006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (10008266295855922497567379151601006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (23460556226889302020998670249298129668009 : Int) * 10008266295855922497567379151601006250000 = (23460556226889302020998670249298129668009 : Int) * 10008266295855922497567379151601006250000 := rfl
  have hBridge26 : ((q11EdgeS000G026082P05U ^ 2) + (q11EdgeS000G026082Y ^ 2)) = q11EdgeS000G026082P05LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G026082P05AtanArgument_exact : q11EdgeS000G026082P05U / q11EdgeS000G026082Y = q11EdgeS000G026082P05AtanArgument := by
  have hBridge1 : q11EdgeS000G026082P05U = N3.frac (153097635720525721997) (100041322941352202500) := rfl
  have hBridge2 : q11EdgeS000G026082Y = N3.frac (1862048922000000) (40016529176540881) := rfl
  have hInt3 : (100041322941352202500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (40016529176540881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4655122305000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1862048922000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (153097635720525721997 : Int) * 40016529176540881 * (4655122305000000000 : Int) = (153097635720525721997 : Int) * 100041322941352202500 * (1862048922000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G026082P05U / q11EdgeS000G026082Y) = N3.frac (153097635720525721997) (4655122305000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G026082P05AtanArgument = N3.frac (153097635720525721997) (4655122305000000000) := rfl
  have hInt10 : (4655122305000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (4655122305000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (153097635720525721997 : Int) * 4655122305000000000 = (153097635720525721997 : Int) * 4655122305000000000 := rfl
  have hBridge13 : (q11EdgeS000G026082P05U / q11EdgeS000G026082Y) = q11EdgeS000G026082P05AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G026082P05LogK : Int := 1
def q11EdgeS000G026082P05LogDown : Rat := ((644346223487 : Rat) / 549755813888)
def q11EdgeS000G026082P05LogUp : Rat := ((1288692446975 : Rat) / 1099511627776)
def q11EdgeS000G026082P05LogY : Rat := ((94590409599 : Rat) / 1194102037375)
theorem q11EdgeS000G026082P05LogK_exact : logRed q11EdgeS000G026082P05LogArgument = q11EdgeS000G026082P05LogK := by
  have hBridge1 : q11EdgeS000G026082P05LogArgument = N3.frac (23460556226889302020998670249298129668009) (10008266295855922497567379151601006250000) := rfl
  have hInt2 : (10008266295855922497567379151601006250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (4011929141294902675813667511857668210889 : Int) * 23460556226889302020998670249298129668009 + (-9404434935610924602030025868862255020731 : Int) * 10008266295855922497567379151601006250000 = 1 := rfl
  have hBridge4 : q11EdgeS000G026082P05LogArgument.num = (23460556226889302020998670249298129668009 : Int) ∧ q11EdgeS000G026082P05LogArgument.den = (10008266295855922497567379151601006250000 : Nat) := N3.canonical hInt2 (4011929141294902675813667511857668210889) (-9404434935610924602030025868862255020731) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 134 ≤ 23460556226889302020998670249298129668009 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (23460556226889302020998670249298129668009 : Nat) < 2 ^ (134 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 23460556226889302020998670249298129668009 = 134 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 132 ≤ 10008266295855922497567379151601006250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (10008266295855922497567379151601006250000 : Nat) < 2 ^ (132 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 10008266295855922497567379151601006250000 = 132 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (10008266295855922497567379151601006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (40033065183423689990269516606404025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (23460556226889302020998670249298129668009 : Int) * 1 * (40033065183423689990269516606404025000000 : Int) = (23460556226889302020998670249298129668009 : Int) * 10008266295855922497567379151601006250000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS000G026082P05LogArgument / pow2z (2 : Int)) = N3.frac (23460556226889302020998670249298129668009) (40033065183423689990269516606404025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (40033065183423689990269516606404025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40033065183423689990269516606404024999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (23460556226889302020998670249298129668009 : Int) * 3 ≤ (4 : Int) * 40033065183423689990269516606404025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 89750592053026853898082055677721710995973 rfl
  have hBridge42 : (q11EdgeS000G026082P05LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (40033065183423689990269516606404025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40033065183423689990269516606404024999999 rfl
  have hInt44 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt45 : (23460556226889302020998670249298129668009 : Int) * 3 < (2 : Int) * 40033065183423689990269516606404025000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9684461686179473917543022464913660995972 rfl
  have hBridge46 : (q11EdgeS000G026082P05LogArgument / pow2z (2 : Int)) < ((2 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge38] using N3.lt hInt43 hInt44 hInt45
  have hInt47 : (134 : Int) - 132 = 2 := rfl
  have he : (Nat.log2 q11EdgeS000G026082P05LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G026082P05LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 23460556226889302020998670249298129668009 : Int) - (Nat.log2 10008266295855922497567379151601006250000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_lower q11EdgeS000G026082P05LogArgument 2 he hBridge42 hBridge46
theorem q11EdgeS000G026082P05LogDown_exact : rdn (q11EdgeS000G026082P05LogArgument / pow2z q11EdgeS000G026082P05LogK) = q11EdgeS000G026082P05LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G026082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS000G026082P05LogK]
  have hBridge8 : pow2z q11EdgeS000G026082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G026082P05LogArgument = N3.frac (23460556226889302020998670249298129668009) (10008266295855922497567379151601006250000) := rfl
  have hInt10 : (10008266295855922497567379151601006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (20016532591711844995134758303202012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (23460556226889302020998670249298129668009 : Int) * 1 * (20016532591711844995134758303202012500000 : Int) = (23460556226889302020998670249298129668009 : Int) * 10008266295855922497567379151601006250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS000G026082P05LogArgument / pow2z q11EdgeS000G026082P05LogK) = N3.frac (23460556226889302020998670249298129668009) (20016532591711844995134758303202012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (20016532591711844995134758303202012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1288692446974 : Int) * 20016532591711844995134758303202012500000 ≤ (23460556226889302020998670249298129668009 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9469647788327656303784564718558888017984 rfl
  have hInt18 : (23460556226889302020998670249298129668009 : Int) * 1099511627776 < ((1288692446974 : Int)+1) * 20016532591711844995134758303202012500000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10546884803384188691350193584643124482015 rfl
  have hBridge19 : (rdn (q11EdgeS000G026082P05LogArgument / pow2z q11EdgeS000G026082P05LogK)) = N3.frac (1288692446974) 1099511627776 := root129_rdn_cert (1288692446974 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G026082P05LogDown = N3.frac (644346223487) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1288692446974 : Int) * 549755813888 = (644346223487 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G026082P05LogArgument / pow2z q11EdgeS000G026082P05LogK)) = q11EdgeS000G026082P05LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G026082P05LogUp_exact : rup (q11EdgeS000G026082P05LogArgument / pow2z q11EdgeS000G026082P05LogK) = q11EdgeS000G026082P05LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G026082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS000G026082P05LogK]
  have hBridge8 : pow2z q11EdgeS000G026082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G026082P05LogArgument = N3.frac (23460556226889302020998670249298129668009) (10008266295855922497567379151601006250000) := rfl
  have hInt10 : (10008266295855922497567379151601006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (20016532591711844995134758303202012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (23460556226889302020998670249298129668009 : Int) * 1 * (20016532591711844995134758303202012500000 : Int) = (23460556226889302020998670249298129668009 : Int) * 10008266295855922497567379151601006250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS000G026082P05LogArgument / pow2z q11EdgeS000G026082P05LogK) = N3.frac (23460556226889302020998670249298129668009) (20016532591711844995134758303202012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (20016532591711844995134758303202012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1288692446975 : Int)-1) * 20016532591711844995134758303202012500000 < (23460556226889302020998670249298129668009 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9469647788327656303784564718558888017983 rfl
  have hInt18 : (23460556226889302020998670249298129668009 : Int) * 1099511627776 ≤ (1288692446975 : Int) * 20016532591711844995134758303202012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10546884803384188691350193584643124482016 rfl
  have hBridge19 : (rup (q11EdgeS000G026082P05LogArgument / pow2z q11EdgeS000G026082P05LogK)) = N3.frac (1288692446975) 1099511627776 := root129_rup_cert (1288692446975 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G026082P05LogUp = N3.frac (1288692446975) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1288692446975 : Int) * 1099511627776 = (1288692446975 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G026082P05LogArgument / pow2z q11EdgeS000G026082P05LogK)) = q11EdgeS000G026082P05LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G026082P05LogY_exact : logCoordinate q11EdgeS000G026082P05LogDown = q11EdgeS000G026082P05LogY := by
  have hBridge1 : q11EdgeS000G026082P05LogDown = N3.frac (644346223487) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((644346223487 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (94590409599 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS000G026082P05LogDown - (1 : Rat)) = N3.frac (94590409599) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((644346223487 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1194102037375 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS000G026082P05LogDown + (1 : Rat)) = N3.frac (1194102037375) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1194102037375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1194102037375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (94590409599 : Int) * 549755813888 * (1194102037375 : Int) = (94590409599 : Int) * 549755813888 * (1194102037375 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G026082P05LogDown - (1 : Rat)) / (q11EdgeS000G026082P05LogDown + (1 : Rat))) = N3.frac (94590409599) (1194102037375) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G026082P05LogDown = ((q11EdgeS000G026082P05LogDown - (1 : Rat)) / (q11EdgeS000G026082P05LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G026082P05LogDown = N3.frac (94590409599) (1194102037375) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G026082P05LogY = N3.frac (94590409599) (1194102037375) := rfl
  have hInt23 : (1194102037375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1194102037375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (94590409599 : Int) * 1194102037375 = (94590409599 : Int) * 1194102037375 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G026082P05LogDown = q11EdgeS000G026082P05LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G026082P05LogH0 : Rat := ((64970760809698090382347930222294501733479542104346141606339792075791875511339683688461541917878508802161829139488947775876 : Rat) / 64834636235708889348773879269887319916127861008012385130536610653294050607670611694260747115376179116778075695037841796875)
def q11EdgeS000G026082P05LogH1 : Rat := ((45641885400116957118776354165346547990307106845615864339307657779156678502098874588568311392234603 : Rat) / 136409763058492170157009476863004587450217937490333866705975624965696279336098243772983551025390625)
def q11EdgeS000G026082P05LogH2 : Rat := ((6406532489671334978728299339600643460556836996472845349857117759355551776 : Rat) / 31889030887792792083873454076878856542852658890115038730522960662841796875)
def q11EdgeS000G026082P05LogH3 : Rat := ((22474172122817123215750335446327303619922162001207 : Rat) / 156551229409126944863602802918997428066327392578125)
def q11EdgeS000G026082P05LogH4 : Rat := ((15765202542587344187864084 : Rat) / 141162087890649463792171875)
def q11EdgeS000G026082P05LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G026082P05LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G026082P05LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G026082P05LogP1 : Rat := ((8947345588106591340801 : Rat) / 1425879675663125896890625)
def q11EdgeS000G026082P05LogP2 : Rat := ((80054993073010484869681025185909754927321601 : Rat) / 2033132849469181102124711726220745819043212890625)
def q11EdgeS000G026082P05LogP3 : Rat := ((716279689077704092725948230532256949742886558435134913758319942401 : Rat) / 2899002807981162916715768552443532412986605353646821702774814605712890625)
def q11EdgeS000G026082P05LogP4 : Rat := ((6408801915919756715668371667887580163900900497152853305275905901778828301517659681203201 : Rat) / 4133629183590671822939681117060745074249028408797995960787140150475644828366613447666168212890625)
def q11EdgeS000G026082P05LogP5 : Rat := ((57341765547453705001114680249266957520423576777433156905054403909836184132704080372312479847426255411523104001 : Rat) / 5894057839609899031706716297262483628738896455273853193685146423026731873424601063114613374125107192434370517730712890625)
def q11EdgeS000G026082P05LogP6 : Rat := ((513056592985252447749576647617853385571879067470233673789509022676306692269104715607777913160856674015534825416697427269055957644801 : Rat) / 8404217280682667349329321178530448525192819343246745371609766113905968724277441439403149648837377119135230152060710598030709661543369293212890625)
theorem q11EdgeS000G026082P05LogH6_exact : hsum (q11EdgeS000G026082P05LogY ^ 2) 6 0 = q11EdgeS000G026082P05LogH6 := by
  have hBridge1 : q11EdgeS000G026082P05LogY = N3.frac (94590409599) (1194102037375) := rfl
  have hInt2 : (1194102037375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1194102037375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1425879675663125896890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (94590409599 : Int) * (94590409599 : Int) * (1425879675663125896890625 : Int) = (8947345588106591340801 : Int) * 1194102037375 * 1194102037375 := rfl
  have hBridge6 : (q11EdgeS000G026082P05LogY * q11EdgeS000G026082P05LogY) = N3.frac (8947345588106591340801) (1425879675663125896890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G026082P05LogY ^ 2) = (q11EdgeS000G026082P05LogY * q11EdgeS000G026082P05LogY) := pow_two q11EdgeS000G026082P05LogY
  have hBridge8 : (q11EdgeS000G026082P05LogY ^ 2) = N3.frac (8947345588106591340801) (1425879675663125896890625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G026082P05LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G026082P05LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G026082P05LogH5_exact : hsum (q11EdgeS000G026082P05LogY ^ 2) 5 1 = q11EdgeS000G026082P05LogH5 := by
  have hBridge1 : q11EdgeS000G026082P05LogY = N3.frac (94590409599) (1194102037375) := rfl
  have hInt2 : (1194102037375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1194102037375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1425879675663125896890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (94590409599 : Int) * (94590409599 : Int) * (1425879675663125896890625 : Int) = (8947345588106591340801 : Int) * 1194102037375 * 1194102037375 := rfl
  have hBridge6 : (q11EdgeS000G026082P05LogY * q11EdgeS000G026082P05LogY) = N3.frac (8947345588106591340801) (1425879675663125896890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G026082P05LogY ^ 2) = (q11EdgeS000G026082P05LogY * q11EdgeS000G026082P05LogY) := pow_two q11EdgeS000G026082P05LogY
  have hBridge8 : (q11EdgeS000G026082P05LogY ^ 2) = N3.frac (8947345588106591340801) (1425879675663125896890625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G026082P05LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G026082P05LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1425879675663125896890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8947345588106591340801 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1425879675663125896890625 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G026082P05LogY ^ 2) * q11EdgeS000G026082P05LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G026082P05LogY ^ 2) * q11EdgeS000G026082P05LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G026082P05LogY ^ 2) * q11EdgeS000G026082P05LogH6)) = q11EdgeS000G026082P05LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G026082P05LogY ^ 2) 5 0 q11EdgeS000G026082P05LogH6 q11EdgeS000G026082P05LogH5 q11EdgeS000G026082P05LogH6_exact hBridge32
theorem q11EdgeS000G026082P05LogH4_exact : hsum (q11EdgeS000G026082P05LogY ^ 2) 4 2 = q11EdgeS000G026082P05LogH4 := by
  have hBridge1 : q11EdgeS000G026082P05LogY = N3.frac (94590409599) (1194102037375) := rfl
  have hInt2 : (1194102037375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1194102037375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1425879675663125896890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (94590409599 : Int) * (94590409599 : Int) * (1425879675663125896890625 : Int) = (8947345588106591340801 : Int) * 1194102037375 * 1194102037375 := rfl
  have hBridge6 : (q11EdgeS000G026082P05LogY * q11EdgeS000G026082P05LogY) = N3.frac (8947345588106591340801) (1425879675663125896890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G026082P05LogY ^ 2) = (q11EdgeS000G026082P05LogY * q11EdgeS000G026082P05LogY) := pow_two q11EdgeS000G026082P05LogY
  have hBridge8 : (q11EdgeS000G026082P05LogY ^ 2) = N3.frac (8947345588106591340801) (1425879675663125896890625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G026082P05LogH4 = N3.frac (15765202542587344187864084) (141162087890649463792171875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G026082P05LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1425879675663125896890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (15684676432294384865796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8947345588106591340801 : Int) * (1 : Int) * (15684676432294384865796875 : Int) = (8947345588106591340801 : Int) * 1425879675663125896890625 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G026082P05LogY ^ 2) * q11EdgeS000G026082P05LogH5) = N3.frac (8947345588106591340801) (15684676432294384865796875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (15684676432294384865796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (141162087890649463792171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 15684676432294384865796875 + (8947345588106591340801 : Int) * 9) * (141162087890649463792171875 : Int) = (15765202542587344187864084 : Int) * 9 * 15684676432294384865796875 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G026082P05LogY ^ 2) * q11EdgeS000G026082P05LogH5)) = N3.frac (15765202542587344187864084) (141162087890649463792171875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (141162087890649463792171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (141162087890649463792171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (15765202542587344187864084 : Int) * 141162087890649463792171875 = (15765202542587344187864084 : Int) * 141162087890649463792171875 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G026082P05LogY ^ 2) * q11EdgeS000G026082P05LogH5)) = q11EdgeS000G026082P05LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G026082P05LogY ^ 2) 4 1 q11EdgeS000G026082P05LogH5 q11EdgeS000G026082P05LogH4 q11EdgeS000G026082P05LogH5_exact hBridge32
theorem q11EdgeS000G026082P05LogH3_exact : hsum (q11EdgeS000G026082P05LogY ^ 2) 3 3 = q11EdgeS000G026082P05LogH3 := by
  have hBridge1 : q11EdgeS000G026082P05LogY = N3.frac (94590409599) (1194102037375) := rfl
  have hInt2 : (1194102037375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1194102037375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1425879675663125896890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (94590409599 : Int) * (94590409599 : Int) * (1425879675663125896890625 : Int) = (8947345588106591340801 : Int) * 1194102037375 * 1194102037375 := rfl
  have hBridge6 : (q11EdgeS000G026082P05LogY * q11EdgeS000G026082P05LogY) = N3.frac (8947345588106591340801) (1425879675663125896890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G026082P05LogY ^ 2) = (q11EdgeS000G026082P05LogY * q11EdgeS000G026082P05LogY) := pow_two q11EdgeS000G026082P05LogY
  have hBridge8 : (q11EdgeS000G026082P05LogY ^ 2) = N3.frac (8947345588106591340801) (1425879675663125896890625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G026082P05LogH3 = N3.frac (22474172122817123215750335446327303619922162001207) (156551229409126944863602802918997428066327392578125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G026082P05LogH4 = N3.frac (15765202542587344187864084) (141162087890649463792171875) := rfl
  have hInt19 : (1425879675663125896890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (141162087890649463792171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (22364461344160992123371828988428204009475341796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8947345588106591340801 : Int) * (15765202542587344187864084 : Int) * (22364461344160992123371828988428204009475341796875 : Int) = (15672968379447298911215208271299944349545743476 : Int) * 1425879675663125896890625 * 141162087890649463792171875 := rfl
  have hBridge23 : ((q11EdgeS000G026082P05LogY ^ 2) * q11EdgeS000G026082P05LogH4) = N3.frac (15672968379447298911215208271299944349545743476) (22364461344160992123371828988428204009475341796875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (22364461344160992123371828988428204009475341796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (156551229409126944863602802918997428066327392578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 22364461344160992123371828988428204009475341796875 + (15672968379447298911215208271299944349545743476 : Int) * 7) * (156551229409126944863602802918997428066327392578125 : Int) = (22474172122817123215750335446327303619922162001207 : Int) * 7 * 22364461344160992123371828988428204009475341796875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G026082P05LogY ^ 2) * q11EdgeS000G026082P05LogH4)) = N3.frac (22474172122817123215750335446327303619922162001207) (156551229409126944863602802918997428066327392578125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (156551229409126944863602802918997428066327392578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (156551229409126944863602802918997428066327392578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (22474172122817123215750335446327303619922162001207 : Int) * 156551229409126944863602802918997428066327392578125 = (22474172122817123215750335446327303619922162001207 : Int) * 156551229409126944863602802918997428066327392578125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G026082P05LogY ^ 2) * q11EdgeS000G026082P05LogH4)) = q11EdgeS000G026082P05LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G026082P05LogY ^ 2) 3 2 q11EdgeS000G026082P05LogH4 q11EdgeS000G026082P05LogH3 q11EdgeS000G026082P05LogH4_exact hBridge32
theorem q11EdgeS000G026082P05LogH2_exact : hsum (q11EdgeS000G026082P05LogY ^ 2) 2 4 = q11EdgeS000G026082P05LogH2 := by
  have hBridge1 : q11EdgeS000G026082P05LogY = N3.frac (94590409599) (1194102037375) := rfl
  have hInt2 : (1194102037375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1194102037375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1425879675663125896890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (94590409599 : Int) * (94590409599 : Int) * (1425879675663125896890625 : Int) = (8947345588106591340801 : Int) * 1194102037375 * 1194102037375 := rfl
  have hBridge6 : (q11EdgeS000G026082P05LogY * q11EdgeS000G026082P05LogY) = N3.frac (8947345588106591340801) (1425879675663125896890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G026082P05LogY ^ 2) = (q11EdgeS000G026082P05LogY * q11EdgeS000G026082P05LogY) := pow_two q11EdgeS000G026082P05LogY
  have hBridge8 : (q11EdgeS000G026082P05LogY ^ 2) = N3.frac (8947345588106591340801) (1425879675663125896890625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G026082P05LogH2 = N3.frac (6406532489671334978728299339600643460556836996472845349857117759355551776) (31889030887792792083873454076878856542852658890115038730522960662841796875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G026082P05LogH3 = N3.frac (22474172122817123215750335446327303619922162001207) (156551229409126944863602802918997428066327392578125) := rfl
  have hInt19 : (1425879675663125896890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (156551229409126944863602802918997428066327392578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (31889030887792792083873454076878856542852658890115038730522960662841796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8947345588106591340801 : Int) * (22474172122817123215750335446327303619922162001207 : Int) * (31889030887792792083873454076878856542852658890115038730522960662841796875 : Int) = (28726312112776561953608524224872151986305218449837603752525626787192401 : Int) * 1425879675663125896890625 * 156551229409126944863602802918997428066327392578125 := rfl
  have hBridge23 : ((q11EdgeS000G026082P05LogY ^ 2) * q11EdgeS000G026082P05LogH3) = N3.frac (28726312112776561953608524224872151986305218449837603752525626787192401) (31889030887792792083873454076878856542852658890115038730522960662841796875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (31889030887792792083873454076878856542852658890115038730522960662841796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (31889030887792792083873454076878856542852658890115038730522960662841796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 31889030887792792083873454076878856542852658890115038730522960662841796875 + (28726312112776561953608524224872151986305218449837603752525626787192401 : Int) * 5) * (31889030887792792083873454076878856542852658890115038730522960662841796875 : Int) = (6406532489671334978728299339600643460556836996472845349857117759355551776 : Int) * 5 * 31889030887792792083873454076878856542852658890115038730522960662841796875 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G026082P05LogY ^ 2) * q11EdgeS000G026082P05LogH3)) = N3.frac (6406532489671334978728299339600643460556836996472845349857117759355551776) (31889030887792792083873454076878856542852658890115038730522960662841796875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (31889030887792792083873454076878856542852658890115038730522960662841796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (31889030887792792083873454076878856542852658890115038730522960662841796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (6406532489671334978728299339600643460556836996472845349857117759355551776 : Int) * 31889030887792792083873454076878856542852658890115038730522960662841796875 = (6406532489671334978728299339600643460556836996472845349857117759355551776 : Int) * 31889030887792792083873454076878856542852658890115038730522960662841796875 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G026082P05LogY ^ 2) * q11EdgeS000G026082P05LogH3)) = q11EdgeS000G026082P05LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G026082P05LogY ^ 2) 2 3 q11EdgeS000G026082P05LogH3 q11EdgeS000G026082P05LogH2 q11EdgeS000G026082P05LogH3_exact hBridge32
theorem q11EdgeS000G026082P05LogH1_exact : hsum (q11EdgeS000G026082P05LogY ^ 2) 1 5 = q11EdgeS000G026082P05LogH1 := by
  have hBridge1 : q11EdgeS000G026082P05LogY = N3.frac (94590409599) (1194102037375) := rfl
  have hInt2 : (1194102037375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1194102037375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1425879675663125896890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (94590409599 : Int) * (94590409599 : Int) * (1425879675663125896890625 : Int) = (8947345588106591340801 : Int) * 1194102037375 * 1194102037375 := rfl
  have hBridge6 : (q11EdgeS000G026082P05LogY * q11EdgeS000G026082P05LogY) = N3.frac (8947345588106591340801) (1425879675663125896890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G026082P05LogY ^ 2) = (q11EdgeS000G026082P05LogY * q11EdgeS000G026082P05LogY) := pow_two q11EdgeS000G026082P05LogY
  have hBridge8 : (q11EdgeS000G026082P05LogY ^ 2) = N3.frac (8947345588106591340801) (1425879675663125896890625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G026082P05LogH1 = N3.frac (45641885400116957118776354165346547990307106845615864339307657779156678502098874588568311392234603) (136409763058492170157009476863004587450217937490333866705975624965696279336098243772983551025390625) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G026082P05LogH2 = N3.frac (6406532489671334978728299339600643460556836996472845349857117759355551776) (31889030887792792083873454076878856542852658890115038730522960662841796875) := rfl
  have hInt19 : (1425879675663125896890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (31889030887792792083873454076878856542852658890115038730522960662841796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (45469921019497390052336492287668195816739312496777955568658541655232093112032747924327850341796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8947345588106591340801 : Int) * (6406532489671334978728299339600643460556836996472845349857117759355551776 : Int) * (45469921019497390052336492287668195816739312496777955568658541655232093112032747924327850341796875 : Int) = (57321460206522355479953959226117391189264782945969590216372041308195130022042221413487016812576 : Int) * 1425879675663125896890625 * 31889030887792792083873454076878856542852658890115038730522960662841796875 := rfl
  have hBridge23 : ((q11EdgeS000G026082P05LogY ^ 2) * q11EdgeS000G026082P05LogH2) = N3.frac (57321460206522355479953959226117391189264782945969590216372041308195130022042221413487016812576) (45469921019497390052336492287668195816739312496777955568658541655232093112032747924327850341796875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (45469921019497390052336492287668195816739312496777955568658541655232093112032747924327850341796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (136409763058492170157009476863004587450217937490333866705975624965696279336098243772983551025390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 45469921019497390052336492287668195816739312496777955568658541655232093112032747924327850341796875 + (57321460206522355479953959226117391189264782945969590216372041308195130022042221413487016812576 : Int) * 3) * (136409763058492170157009476863004587450217937490333866705975624965696279336098243772983551025390625 : Int) = (45641885400116957118776354165346547990307106845615864339307657779156678502098874588568311392234603 : Int) * 3 * 45469921019497390052336492287668195816739312496777955568658541655232093112032747924327850341796875 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G026082P05LogY ^ 2) * q11EdgeS000G026082P05LogH2)) = N3.frac (45641885400116957118776354165346547990307106845615864339307657779156678502098874588568311392234603) (136409763058492170157009476863004587450217937490333866705975624965696279336098243772983551025390625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (136409763058492170157009476863004587450217937490333866705975624965696279336098243772983551025390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (136409763058492170157009476863004587450217937490333866705975624965696279336098243772983551025390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (45641885400116957118776354165346547990307106845615864339307657779156678502098874588568311392234603 : Int) * 136409763058492170157009476863004587450217937490333866705975624965696279336098243772983551025390625 = (45641885400116957118776354165346547990307106845615864339307657779156678502098874588568311392234603 : Int) * 136409763058492170157009476863004587450217937490333866705975624965696279336098243772983551025390625 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G026082P05LogY ^ 2) * q11EdgeS000G026082P05LogH2)) = q11EdgeS000G026082P05LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G026082P05LogY ^ 2) 1 4 q11EdgeS000G026082P05LogH2 q11EdgeS000G026082P05LogH1 q11EdgeS000G026082P05LogH2_exact hBridge32
theorem q11EdgeS000G026082P05LogH0_exact : hsum (q11EdgeS000G026082P05LogY ^ 2) 0 6 = q11EdgeS000G026082P05LogH0 := by
  have hBridge1 : q11EdgeS000G026082P05LogY = N3.frac (94590409599) (1194102037375) := rfl
  have hInt2 : (1194102037375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1194102037375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1425879675663125896890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (94590409599 : Int) * (94590409599 : Int) * (1425879675663125896890625 : Int) = (8947345588106591340801 : Int) * 1194102037375 * 1194102037375 := rfl
  have hBridge6 : (q11EdgeS000G026082P05LogY * q11EdgeS000G026082P05LogY) = N3.frac (8947345588106591340801) (1425879675663125896890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G026082P05LogY ^ 2) = (q11EdgeS000G026082P05LogY * q11EdgeS000G026082P05LogY) := pow_two q11EdgeS000G026082P05LogY
  have hBridge8 : (q11EdgeS000G026082P05LogY ^ 2) = N3.frac (8947345588106591340801) (1425879675663125896890625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G026082P05LogH0 = N3.frac (64970760809698090382347930222294501733479542104346141606339792075791875511339683688461541917878508802161829139488947775876) (64834636235708889348773879269887319916127861008012385130536610653294050607670611694260747115376179116778075695037841796875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G026082P05LogH1 = N3.frac (45641885400116957118776354165346547990307106845615864339307657779156678502098874588568311392234603) (136409763058492170157009476863004587450217937490333866705975624965696279336098243772983551025390625) := rfl
  have hInt19 : (1425879675663125896890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (136409763058492170157009476863004587450217937490333866705975624965696279336098243772983551025390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (64834636235708889348773879269887319916127861008012385130536610653294050607670611694260747115376179116778075695037841796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8947345588106591340801 : Int) * (45641885400116957118776354165346547990307106845615864339307657779156678502098874588568311392234603 : Int) * (64834636235708889348773879269887319916127861008012385130536610653294050607670611694260747115376179116778075695037841796875 : Int) = (136124573989201033574050952407181817351681096333756475803181422497824903669071994200794802502329685383753444451105979001 : Int) * 1425879675663125896890625 * 136409763058492170157009476863004587450217937490333866705975624965696279336098243772983551025390625 := rfl
  have hBridge23 : ((q11EdgeS000G026082P05LogY ^ 2) * q11EdgeS000G026082P05LogH1) = N3.frac (136124573989201033574050952407181817351681096333756475803181422497824903669071994200794802502329685383753444451105979001) (64834636235708889348773879269887319916127861008012385130536610653294050607670611694260747115376179116778075695037841796875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (64834636235708889348773879269887319916127861008012385130536610653294050607670611694260747115376179116778075695037841796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (64834636235708889348773879269887319916127861008012385130536610653294050607670611694260747115376179116778075695037841796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 64834636235708889348773879269887319916127861008012385130536610653294050607670611694260747115376179116778075695037841796875 + (136124573989201033574050952407181817351681096333756475803181422497824903669071994200794802502329685383753444451105979001 : Int) * 1) * (64834636235708889348773879269887319916127861008012385130536610653294050607670611694260747115376179116778075695037841796875 : Int) = (64970760809698090382347930222294501733479542104346141606339792075791875511339683688461541917878508802161829139488947775876 : Int) * 1 * 64834636235708889348773879269887319916127861008012385130536610653294050607670611694260747115376179116778075695037841796875 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G026082P05LogY ^ 2) * q11EdgeS000G026082P05LogH1)) = N3.frac (64970760809698090382347930222294501733479542104346141606339792075791875511339683688461541917878508802161829139488947775876) (64834636235708889348773879269887319916127861008012385130536610653294050607670611694260747115376179116778075695037841796875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (64834636235708889348773879269887319916127861008012385130536610653294050607670611694260747115376179116778075695037841796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (64834636235708889348773879269887319916127861008012385130536610653294050607670611694260747115376179116778075695037841796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (64970760809698090382347930222294501733479542104346141606339792075791875511339683688461541917878508802161829139488947775876 : Int) * 64834636235708889348773879269887319916127861008012385130536610653294050607670611694260747115376179116778075695037841796875 = (64970760809698090382347930222294501733479542104346141606339792075791875511339683688461541917878508802161829139488947775876 : Int) * 64834636235708889348773879269887319916127861008012385130536610653294050607670611694260747115376179116778075695037841796875 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G026082P05LogY ^ 2) * q11EdgeS000G026082P05LogH1)) = q11EdgeS000G026082P05LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G026082P05LogY ^ 2) 0 5 q11EdgeS000G026082P05LogH1 q11EdgeS000G026082P05LogH0 q11EdgeS000G026082P05LogH1_exact hBridge32
theorem q11EdgeS000G026082P05LogP0_exact : (q11EdgeS000G026082P05LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G026082P05LogP0 := by
  have hBridge1 : q11EdgeS000G026082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G026082P05LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G026082P05LogP1_exact : (q11EdgeS000G026082P05LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G026082P05LogP1 := by
  have hBridge1 : q11EdgeS000G026082P05LogP1 = N3.frac (8947345588106591340801) (1425879675663125896890625) := rfl
  have hBridge2 : q11EdgeS000G026082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G026082P05LogY = N3.frac (94590409599) (1194102037375) := rfl
  have hInt4 : (1194102037375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1194102037375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1425879675663125896890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (94590409599 : Int) * (94590409599 : Int) * (1425879675663125896890625 : Int) = (8947345588106591340801 : Int) * 1194102037375 * 1194102037375 := rfl
  have hBridge8 : (q11EdgeS000G026082P05LogY * q11EdgeS000G026082P05LogY) = N3.frac (8947345588106591340801) (1425879675663125896890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G026082P05LogY ^ 2) = (q11EdgeS000G026082P05LogY * q11EdgeS000G026082P05LogY) := pow_two q11EdgeS000G026082P05LogY
  have hBridge10 : (q11EdgeS000G026082P05LogY ^ 2) = N3.frac (8947345588106591340801) (1425879675663125896890625) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1425879675663125896890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1425879675663125896890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (8947345588106591340801 : Int) * (1425879675663125896890625 : Int) = (8947345588106591340801 : Int) * 1 * 1425879675663125896890625 := rfl
  have hBridge15 : (q11EdgeS000G026082P05LogP0 * (q11EdgeS000G026082P05LogY ^ 2)) = N3.frac (8947345588106591340801) (1425879675663125896890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1425879675663125896890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1425879675663125896890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8947345588106591340801 : Int) * 1425879675663125896890625 = (8947345588106591340801 : Int) * 1425879675663125896890625 := rfl
  have hBridge19 : (q11EdgeS000G026082P05LogP0 * (q11EdgeS000G026082P05LogY ^ 2)) = q11EdgeS000G026082P05LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G026082P05LogY ^ 2) 0 q11EdgeS000G026082P05LogP0 q11EdgeS000G026082P05LogP1 q11EdgeS000G026082P05LogP0_exact hBridge19
theorem q11EdgeS000G026082P05LogP2_exact : (q11EdgeS000G026082P05LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G026082P05LogP2 := by
  have hBridge1 : q11EdgeS000G026082P05LogP2 = N3.frac (80054993073010484869681025185909754927321601) (2033132849469181102124711726220745819043212890625) := rfl
  have hBridge2 : q11EdgeS000G026082P05LogP1 = N3.frac (8947345588106591340801) (1425879675663125896890625) := rfl
  have hBridge3 : q11EdgeS000G026082P05LogY = N3.frac (94590409599) (1194102037375) := rfl
  have hInt4 : (1194102037375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1194102037375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1425879675663125896890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (94590409599 : Int) * (94590409599 : Int) * (1425879675663125896890625 : Int) = (8947345588106591340801 : Int) * 1194102037375 * 1194102037375 := rfl
  have hBridge8 : (q11EdgeS000G026082P05LogY * q11EdgeS000G026082P05LogY) = N3.frac (8947345588106591340801) (1425879675663125896890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G026082P05LogY ^ 2) = (q11EdgeS000G026082P05LogY * q11EdgeS000G026082P05LogY) := pow_two q11EdgeS000G026082P05LogY
  have hBridge10 : (q11EdgeS000G026082P05LogY ^ 2) = N3.frac (8947345588106591340801) (1425879675663125896890625) := hBridge9.trans hBridge8
  have hInt11 : (1425879675663125896890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1425879675663125896890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2033132849469181102124711726220745819043212890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8947345588106591340801 : Int) * (8947345588106591340801 : Int) * (2033132849469181102124711726220745819043212890625 : Int) = (80054993073010484869681025185909754927321601 : Int) * 1425879675663125896890625 * 1425879675663125896890625 := rfl
  have hBridge15 : (q11EdgeS000G026082P05LogP1 * (q11EdgeS000G026082P05LogY ^ 2)) = N3.frac (80054993073010484869681025185909754927321601) (2033132849469181102124711726220745819043212890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2033132849469181102124711726220745819043212890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2033132849469181102124711726220745819043212890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (80054993073010484869681025185909754927321601 : Int) * 2033132849469181102124711726220745819043212890625 = (80054993073010484869681025185909754927321601 : Int) * 2033132849469181102124711726220745819043212890625 := rfl
  have hBridge19 : (q11EdgeS000G026082P05LogP1 * (q11EdgeS000G026082P05LogY ^ 2)) = q11EdgeS000G026082P05LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G026082P05LogY ^ 2) 1 q11EdgeS000G026082P05LogP1 q11EdgeS000G026082P05LogP2 q11EdgeS000G026082P05LogP1_exact hBridge19
theorem q11EdgeS000G026082P05LogP3_exact : (q11EdgeS000G026082P05LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G026082P05LogP3 := by
  have hBridge1 : q11EdgeS000G026082P05LogP3 = N3.frac (716279689077704092725948230532256949742886558435134913758319942401) (2899002807981162916715768552443532412986605353646821702774814605712890625) := rfl
  have hBridge2 : q11EdgeS000G026082P05LogP2 = N3.frac (80054993073010484869681025185909754927321601) (2033132849469181102124711726220745819043212890625) := rfl
  have hBridge3 : q11EdgeS000G026082P05LogY = N3.frac (94590409599) (1194102037375) := rfl
  have hInt4 : (1194102037375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1194102037375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1425879675663125896890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (94590409599 : Int) * (94590409599 : Int) * (1425879675663125896890625 : Int) = (8947345588106591340801 : Int) * 1194102037375 * 1194102037375 := rfl
  have hBridge8 : (q11EdgeS000G026082P05LogY * q11EdgeS000G026082P05LogY) = N3.frac (8947345588106591340801) (1425879675663125896890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G026082P05LogY ^ 2) = (q11EdgeS000G026082P05LogY * q11EdgeS000G026082P05LogY) := pow_two q11EdgeS000G026082P05LogY
  have hBridge10 : (q11EdgeS000G026082P05LogY ^ 2) = N3.frac (8947345588106591340801) (1425879675663125896890625) := hBridge9.trans hBridge8
  have hInt11 : (2033132849469181102124711726220745819043212890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1425879675663125896890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2899002807981162916715768552443532412986605353646821702774814605712890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (80054993073010484869681025185909754927321601 : Int) * (8947345588106591340801 : Int) * (2899002807981162916715768552443532412986605353646821702774814605712890625 : Int) = (716279689077704092725948230532256949742886558435134913758319942401 : Int) * 2033132849469181102124711726220745819043212890625 * 1425879675663125896890625 := rfl
  have hBridge15 : (q11EdgeS000G026082P05LogP2 * (q11EdgeS000G026082P05LogY ^ 2)) = N3.frac (716279689077704092725948230532256949742886558435134913758319942401) (2899002807981162916715768552443532412986605353646821702774814605712890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2899002807981162916715768552443532412986605353646821702774814605712890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2899002807981162916715768552443532412986605353646821702774814605712890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (716279689077704092725948230532256949742886558435134913758319942401 : Int) * 2899002807981162916715768552443532412986605353646821702774814605712890625 = (716279689077704092725948230532256949742886558435134913758319942401 : Int) * 2899002807981162916715768552443532412986605353646821702774814605712890625 := rfl
  have hBridge19 : (q11EdgeS000G026082P05LogP2 * (q11EdgeS000G026082P05LogY ^ 2)) = q11EdgeS000G026082P05LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G026082P05LogY ^ 2) 2 q11EdgeS000G026082P05LogP2 q11EdgeS000G026082P05LogP3 q11EdgeS000G026082P05LogP2_exact hBridge19
theorem q11EdgeS000G026082P05LogP4_exact : (q11EdgeS000G026082P05LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G026082P05LogP4 := by
  have hBridge1 : q11EdgeS000G026082P05LogP4 = N3.frac (6408801915919756715668371667887580163900900497152853305275905901778828301517659681203201) (4133629183590671822939681117060745074249028408797995960787140150475644828366613447666168212890625) := rfl
  have hBridge2 : q11EdgeS000G026082P05LogP3 = N3.frac (716279689077704092725948230532256949742886558435134913758319942401) (2899002807981162916715768552443532412986605353646821702774814605712890625) := rfl
  have hBridge3 : q11EdgeS000G026082P05LogY = N3.frac (94590409599) (1194102037375) := rfl
  have hInt4 : (1194102037375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1194102037375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1425879675663125896890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (94590409599 : Int) * (94590409599 : Int) * (1425879675663125896890625 : Int) = (8947345588106591340801 : Int) * 1194102037375 * 1194102037375 := rfl
  have hBridge8 : (q11EdgeS000G026082P05LogY * q11EdgeS000G026082P05LogY) = N3.frac (8947345588106591340801) (1425879675663125896890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G026082P05LogY ^ 2) = (q11EdgeS000G026082P05LogY * q11EdgeS000G026082P05LogY) := pow_two q11EdgeS000G026082P05LogY
  have hBridge10 : (q11EdgeS000G026082P05LogY ^ 2) = N3.frac (8947345588106591340801) (1425879675663125896890625) := hBridge9.trans hBridge8
  have hInt11 : (2899002807981162916715768552443532412986605353646821702774814605712890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1425879675663125896890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4133629183590671822939681117060745074249028408797995960787140150475644828366613447666168212890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (716279689077704092725948230532256949742886558435134913758319942401 : Int) * (8947345588106591340801 : Int) * (4133629183590671822939681117060745074249028408797995960787140150475644828366613447666168212890625 : Int) = (6408801915919756715668371667887580163900900497152853305275905901778828301517659681203201 : Int) * 2899002807981162916715768552443532412986605353646821702774814605712890625 * 1425879675663125896890625 := rfl
  have hBridge15 : (q11EdgeS000G026082P05LogP3 * (q11EdgeS000G026082P05LogY ^ 2)) = N3.frac (6408801915919756715668371667887580163900900497152853305275905901778828301517659681203201) (4133629183590671822939681117060745074249028408797995960787140150475644828366613447666168212890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4133629183590671822939681117060745074249028408797995960787140150475644828366613447666168212890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4133629183590671822939681117060745074249028408797995960787140150475644828366613447666168212890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6408801915919756715668371667887580163900900497152853305275905901778828301517659681203201 : Int) * 4133629183590671822939681117060745074249028408797995960787140150475644828366613447666168212890625 = (6408801915919756715668371667887580163900900497152853305275905901778828301517659681203201 : Int) * 4133629183590671822939681117060745074249028408797995960787140150475644828366613447666168212890625 := rfl
  have hBridge19 : (q11EdgeS000G026082P05LogP3 * (q11EdgeS000G026082P05LogY ^ 2)) = q11EdgeS000G026082P05LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G026082P05LogY ^ 2) 3 q11EdgeS000G026082P05LogP3 q11EdgeS000G026082P05LogP4 q11EdgeS000G026082P05LogP3_exact hBridge19
theorem q11EdgeS000G026082P05LogP5_exact : (q11EdgeS000G026082P05LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G026082P05LogP5 := by
  have hBridge1 : q11EdgeS000G026082P05LogP5 = N3.frac (57341765547453705001114680249266957520423576777433156905054403909836184132704080372312479847426255411523104001) (5894057839609899031706716297262483628738896455273853193685146423026731873424601063114613374125107192434370517730712890625) := rfl
  have hBridge2 : q11EdgeS000G026082P05LogP4 = N3.frac (6408801915919756715668371667887580163900900497152853305275905901778828301517659681203201) (4133629183590671822939681117060745074249028408797995960787140150475644828366613447666168212890625) := rfl
  have hBridge3 : q11EdgeS000G026082P05LogY = N3.frac (94590409599) (1194102037375) := rfl
  have hInt4 : (1194102037375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1194102037375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1425879675663125896890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (94590409599 : Int) * (94590409599 : Int) * (1425879675663125896890625 : Int) = (8947345588106591340801 : Int) * 1194102037375 * 1194102037375 := rfl
  have hBridge8 : (q11EdgeS000G026082P05LogY * q11EdgeS000G026082P05LogY) = N3.frac (8947345588106591340801) (1425879675663125896890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G026082P05LogY ^ 2) = (q11EdgeS000G026082P05LogY * q11EdgeS000G026082P05LogY) := pow_two q11EdgeS000G026082P05LogY
  have hBridge10 : (q11EdgeS000G026082P05LogY ^ 2) = N3.frac (8947345588106591340801) (1425879675663125896890625) := hBridge9.trans hBridge8
  have hInt11 : (4133629183590671822939681117060745074249028408797995960787140150475644828366613447666168212890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1425879675663125896890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5894057839609899031706716297262483628738896455273853193685146423026731873424601063114613374125107192434370517730712890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6408801915919756715668371667887580163900900497152853305275905901778828301517659681203201 : Int) * (8947345588106591340801 : Int) * (5894057839609899031706716297262483628738896455273853193685146423026731873424601063114613374125107192434370517730712890625 : Int) = (57341765547453705001114680249266957520423576777433156905054403909836184132704080372312479847426255411523104001 : Int) * 4133629183590671822939681117060745074249028408797995960787140150475644828366613447666168212890625 * 1425879675663125896890625 := rfl
  have hBridge15 : (q11EdgeS000G026082P05LogP4 * (q11EdgeS000G026082P05LogY ^ 2)) = N3.frac (57341765547453705001114680249266957520423576777433156905054403909836184132704080372312479847426255411523104001) (5894057839609899031706716297262483628738896455273853193685146423026731873424601063114613374125107192434370517730712890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5894057839609899031706716297262483628738896455273853193685146423026731873424601063114613374125107192434370517730712890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5894057839609899031706716297262483628738896455273853193685146423026731873424601063114613374125107192434370517730712890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (57341765547453705001114680249266957520423576777433156905054403909836184132704080372312479847426255411523104001 : Int) * 5894057839609899031706716297262483628738896455273853193685146423026731873424601063114613374125107192434370517730712890625 = (57341765547453705001114680249266957520423576777433156905054403909836184132704080372312479847426255411523104001 : Int) * 5894057839609899031706716297262483628738896455273853193685146423026731873424601063114613374125107192434370517730712890625 := rfl
  have hBridge19 : (q11EdgeS000G026082P05LogP4 * (q11EdgeS000G026082P05LogY ^ 2)) = q11EdgeS000G026082P05LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G026082P05LogY ^ 2) 4 q11EdgeS000G026082P05LogP4 q11EdgeS000G026082P05LogP5 q11EdgeS000G026082P05LogP4_exact hBridge19
theorem q11EdgeS000G026082P05LogP6_exact : (q11EdgeS000G026082P05LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G026082P05LogP6 := by
  have hBridge1 : q11EdgeS000G026082P05LogP6 = N3.frac (513056592985252447749576647617853385571879067470233673789509022676306692269104715607777913160856674015534825416697427269055957644801) (8404217280682667349329321178530448525192819343246745371609766113905968724277441439403149648837377119135230152060710598030709661543369293212890625) := rfl
  have hBridge2 : q11EdgeS000G026082P05LogP5 = N3.frac (57341765547453705001114680249266957520423576777433156905054403909836184132704080372312479847426255411523104001) (5894057839609899031706716297262483628738896455273853193685146423026731873424601063114613374125107192434370517730712890625) := rfl
  have hBridge3 : q11EdgeS000G026082P05LogY = N3.frac (94590409599) (1194102037375) := rfl
  have hInt4 : (1194102037375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1194102037375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1425879675663125896890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (94590409599 : Int) * (94590409599 : Int) * (1425879675663125896890625 : Int) = (8947345588106591340801 : Int) * 1194102037375 * 1194102037375 := rfl
  have hBridge8 : (q11EdgeS000G026082P05LogY * q11EdgeS000G026082P05LogY) = N3.frac (8947345588106591340801) (1425879675663125896890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G026082P05LogY ^ 2) = (q11EdgeS000G026082P05LogY * q11EdgeS000G026082P05LogY) := pow_two q11EdgeS000G026082P05LogY
  have hBridge10 : (q11EdgeS000G026082P05LogY ^ 2) = N3.frac (8947345588106591340801) (1425879675663125896890625) := hBridge9.trans hBridge8
  have hInt11 : (5894057839609899031706716297262483628738896455273853193685146423026731873424601063114613374125107192434370517730712890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1425879675663125896890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8404217280682667349329321178530448525192819343246745371609766113905968724277441439403149648837377119135230152060710598030709661543369293212890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (57341765547453705001114680249266957520423576777433156905054403909836184132704080372312479847426255411523104001 : Int) * (8947345588106591340801 : Int) * (8404217280682667349329321178530448525192819343246745371609766113905968724277441439403149648837377119135230152060710598030709661543369293212890625 : Int) = (513056592985252447749576647617853385571879067470233673789509022676306692269104715607777913160856674015534825416697427269055957644801 : Int) * 5894057839609899031706716297262483628738896455273853193685146423026731873424601063114613374125107192434370517730712890625 * 1425879675663125896890625 := rfl
  have hBridge15 : (q11EdgeS000G026082P05LogP5 * (q11EdgeS000G026082P05LogY ^ 2)) = N3.frac (513056592985252447749576647617853385571879067470233673789509022676306692269104715607777913160856674015534825416697427269055957644801) (8404217280682667349329321178530448525192819343246745371609766113905968724277441439403149648837377119135230152060710598030709661543369293212890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (8404217280682667349329321178530448525192819343246745371609766113905968724277441439403149648837377119135230152060710598030709661543369293212890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (8404217280682667349329321178530448525192819343246745371609766113905968724277441439403149648837377119135230152060710598030709661543369293212890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (513056592985252447749576647617853385571879067470233673789509022676306692269104715607777913160856674015534825416697427269055957644801 : Int) * 8404217280682667349329321178530448525192819343246745371609766113905968724277441439403149648837377119135230152060710598030709661543369293212890625 = (513056592985252447749576647617853385571879067470233673789509022676306692269104715607777913160856674015534825416697427269055957644801 : Int) * 8404217280682667349329321178530448525192819343246745371609766113905968724277441439403149648837377119135230152060710598030709661543369293212890625 := rfl
  have hBridge19 : (q11EdgeS000G026082P05LogP5 * (q11EdgeS000G026082P05LogY ^ 2)) = q11EdgeS000G026082P05LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G026082P05LogY ^ 2) 5 q11EdgeS000G026082P05LogP5 q11EdgeS000G026082P05LogP6 q11EdgeS000G026082P05LogP5_exact hBridge19
def q11EdgeS000G026082P05LogPositive : QI := ⟨((936684039785 : Rat) / 1099511627776), ((936684039787 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G026082P05LogPositive_exact : logPos q11EdgeS000G026082P05LogArgument q11EdgeS000G026082P05LogK = q11EdgeS000G026082P05LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G026082P05LogArgument q11EdgeS000G026082P05LogK q11EdgeS000G026082P05LogDown q11EdgeS000G026082P05LogUp q11EdgeS000G026082P05LogY q11EdgeS000G026082P05LogH0 q11EdgeS000G026082P05LogP6 q11EdgeS000G026082P05LogPositive
    q11EdgeS000G026082P05LogDown_exact q11EdgeS000G026082P05LogUp_exact q11EdgeS000G026082P05LogY_exact q11EdgeS000G026082P05LogH0_exact q11EdgeS000G026082P05LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G026082P05LogDown = N3.frac (644346223487) (549755813888) := rfl
  have hBridge5 : q11EdgeS000G026082P05LogUp = N3.frac (1288692446975) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G026082P05LogY = N3.frac (94590409599) (1194102037375) := rfl
  have hBridge7 : q11EdgeS000G026082P05LogH0 = N3.frac (64970760809698090382347930222294501733479542104346141606339792075791875511339683688461541917878508802161829139488947775876) (64834636235708889348773879269887319916127861008012385130536610653294050607670611694260747115376179116778075695037841796875) := rfl
  have hBridge8 : q11EdgeS000G026082P05LogP6 = N3.frac (513056592985252447749576647617853385571879067470233673789509022676306692269104715607777913160856674015534825416697427269055957644801) (8404217280682667349329321178530448525192819343246745371609766113905968724277441439403149648837377119135230152060710598030709661543369293212890625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (644346223487 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 644346223486 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G026082P05LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (1194102037375 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1194102037374 rfl
  have hInt15 : (0 : Int) * 1194102037375 ≤ (94590409599 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 94590409599 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS000G026082P05LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (1194102037375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (64834636235708889348773879269887319916127861008012385130536610653294050607670611694260747115376179116778075695037841796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (77419171221526985498769326194354726198526692950668410283606922108125555585585834227029258724960349672887628233176656067371368408203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (94590409599 : Int) * (64970760809698090382347930222294501733479542104346141606339792075791875511339683688461541917878508802161829139488947775876 : Int) * (77419171221526985498769326194354726198526692950668410283606922108125555585585834227029258724960349672887628233176656067371368408203125 : Int) = (6145610876947999260794413239056708040575445419137067932618936747621647956894038249314676360171236168715814274987313275653630891033724 : Int) * 1194102037375 * 64834636235708889348773879269887319916127861008012385130536610653294050607670611694260747115376179116778075695037841796875 := rfl
  have hBridge21 : (q11EdgeS000G026082P05LogY * q11EdgeS000G026082P05LogH0) = N3.frac (6145610876947999260794413239056708040575445419137067932618936747621647956894038249314676360171236168715814274987313275653630891033724) (77419171221526985498769326194354726198526692950668410283606922108125555585585834227029258724960349672887628233176656067371368408203125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (77419171221526985498769326194354726198526692950668410283606922108125555585585834227029258724960349672887628233176656067371368408203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (77419171221526985498769326194354726198526692950668410283606922108125555585585834227029258724960349672887628233176656067371368408203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (6145610876947999260794413239056708040575445419137067932618936747621647956894038249314676360171236168715814274987313275653630891033724 : Int) * (77419171221526985498769326194354726198526692950668410283606922108125555585585834227029258724960349672887628233176656067371368408203125 : Int) = (12291221753895998521588826478113416081150890838274135865237873495243295913788076498629352720342472337431628549974626551307261782067448 : Int) * 1 * 77419171221526985498769326194354726198526692950668410283606922108125555585585834227029258724960349672887628233176656067371368408203125 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS000G026082P05LogY * q11EdgeS000G026082P05LogH0)) = N3.frac (12291221753895998521588826478113416081150890838274135865237873495243295913788076498629352720342472337431628549974626551307261782067448) (77419171221526985498769326194354726198526692950668410283606922108125555585585834227029258724960349672887628233176656067371368408203125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (1194102037375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (8404217280682667349329321178530448525192819343246745371609766113905968724277441439403149648837377119135230152060710598030709661543369293212890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (10035492977405355312683533259108944692405309592491248095577073200062353572832722447543553599668727818010586422715225579798725069666033959947526454925537109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (94590409599 : Int) * (513056592985252447749576647617853385571879067470233673789509022676306692269104715607777913160856674015534825416697427269055957644801 : Int) * (10035492977405355312683533259108944692405309592491248095577073200062353572832722447543553599668727818010586422715225579798725069666033959947526454925537109375 : Int) = (48530233277942459199049800877018039366372917848103559943992208964058029214279461782362121036110885568862259225214365499229515011672921942844799 : Int) * 1194102037375 * 8404217280682667349329321178530448525192819343246745371609766113905968724277441439403149648837377119135230152060710598030709661543369293212890625 := rfl
  have hBridge31 : (q11EdgeS000G026082P05LogY * q11EdgeS000G026082P05LogP6) = N3.frac (48530233277942459199049800877018039366372917848103559943992208964058029214279461782362121036110885568862259225214365499229515011672921942844799) (10035492977405355312683533259108944692405309592491248095577073200062353572832722447543553599668727818010586422715225579798725069666033959947526454925537109375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (1194102037375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1194102037375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1425879675663125896890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (94590409599 : Int) * (94590409599 : Int) * (1425879675663125896890625 : Int) = (8947345588106591340801 : Int) * 1194102037375 * 1194102037375 := rfl
  have hBridge36 : (q11EdgeS000G026082P05LogY * q11EdgeS000G026082P05LogY) = N3.frac (8947345588106591340801) (1425879675663125896890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS000G026082P05LogY ^ 2) = (q11EdgeS000G026082P05LogY * q11EdgeS000G026082P05LogY) := pow_two q11EdgeS000G026082P05LogY
  have hBridge38 : (q11EdgeS000G026082P05LogY ^ 2) = N3.frac (8947345588106591340801) (1425879675663125896890625) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1425879675663125896890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1425879675663125896890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 1425879675663125896890625 - (8947345588106591340801 : Int) * 1) * (1425879675663125896890625 : Int) = (1416932330075019305549824 : Int) * 1 * 1425879675663125896890625 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS000G026082P05LogY ^ 2)) = N3.frac (1416932330075019305549824) (1425879675663125896890625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (10035492977405355312683533259108944692405309592491248095577073200062353572832722447543553599668727818010586422715225579798725069666033959947526454925537109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1425879675663125896890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (9972520606490464561993573398696789229116782008922620286093945526966746146722114261840532665379726394715750148619853554076928000000000000000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1416932330075019305549824 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (48530233277942459199049800877018039366372917848103559943992208964058029214279461782362121036110885568862259225214365499229515011672921942844799 : Int) * 1425879675663125896890625 * (9972520606490464561993573398696789229116782008922620286093945526966746146722114261840532665379726394715750148619853554076928000000000000000000000000000000000 : Int) = (48530233277942459199049800877018039366372917848103559943992208964058029214279461782362121036110885568862259225214365499229515011672921942844799 : Int) * 10035492977405355312683533259108944692405309592491248095577073200062353572832722447543553599668727818010586422715225579798725069666033959947526454925537109375 * (1416932330075019305549824 : Int) := rfl
  have hBridge49 : ((q11EdgeS000G026082P05LogY * q11EdgeS000G026082P05LogP6) / ((1 : Rat) - (q11EdgeS000G026082P05LogY ^ 2))) = N3.frac (48530233277942459199049800877018039366372917848103559943992208964058029214279461782362121036110885568862259225214365499229515011672921942844799) (9972520606490464561993573398696789229116782008922620286093945526966746146722114261840532665379726394715750148619853554076928000000000000000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (9972520606490464561993573398696789229116782008922620286093945526966746146722114261840532665379726394715750148619853554076928000000000000000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (4986260303245232280996786699348394614558391004461310143046972763483373073361057130920266332689863197357875074309926777038464000000000000000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (48530233277942459199049800877018039366372917848103559943992208964058029214279461782362121036110885568862259225214365499229515011672921942844799 : Int) * (4986260303245232280996786699348394614558391004461310143046972763483373073361057130920266332689863197357875074309926777038464000000000000000000000000000000000 : Int) = (48530233277942459199049800877018039366372917848103559943992208964058029214279461782362121036110885568862259225214365499229515011672921942844799 : Int) * 1 * 9972520606490464561993573398696789229116782008922620286093945526966746146722114261840532665379726394715750148619853554076928000000000000000000000000000000000 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS000G026082P05LogY * q11EdgeS000G026082P05LogP6) / ((1 : Rat) - (q11EdgeS000G026082P05LogY ^ 2)))) = N3.frac (48530233277942459199049800877018039366372917848103559943992208964058029214279461782362121036110885568862259225214365499229515011672921942844799) (4986260303245232280996786699348394614558391004461310143046972763483373073361057130920266332689863197357875074309926777038464000000000000000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge60 : (q11EdgeS000G026082P05LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS000G026082P05LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge61 : (q11EdgeS000G026082P05LogK : Rat) = N3.frac (1) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS000G026082P05LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1288692446975 : Int) * 549755813888 - (644346223487 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge70 : (q11EdgeS000G026082P05LogUp - q11EdgeS000G026082P05LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1288692446974 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (644346223487 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 549755813888 * (1288692446974 : Int) = (1 : Int) * 1099511627776 * (644346223487 : Int) := rfl
  have hBridge76 : ((q11EdgeS000G026082P05LogUp - q11EdgeS000G026082P05LogDown) / q11EdgeS000G026082P05LogDown) = N3.frac (1) (1288692446974) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (77419171221526985498769326194354726198526692950668410283606922108125555585585834227029258724960349672887628233176656067371368408203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (4986260303245232280996786699348394614558391004461310143046972763483373073361057130920266332689863197357875074309926777038464000000000000000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (54848863335697555090964653692832340760142301049074411573516700398317103806971628440122929659588495170936625817409194547423104000000000000000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((12291221753895998521588826478113416081150890838274135865237873495243295913788076498629352720342472337431628549974626551307261782067448 : Int) * 4986260303245232280996786699348394614558391004461310143046972763483373073361057130920266332689863197357875074309926777038464000000000000000000000000000000000 - (48530233277942459199049800877018039366372917848103559943992208964058029214279461782362121036110885568862259225214365499229515011672921942844799 : Int) * 77419171221526985498769326194354726198526692950668410283606922108125555585585834227029258724960349672887628233176656067371368408203125) * (54848863335697555090964653692832340760142301049074411573516700398317103806971628440122929659588495170936625817409194547423104000000000000000000000000000000000 : Int) = (8707914739607777509037732015240646152896513777635679310148154146945258387332815252394393878492054313418543042186489919906985127059332475876654254932174971787 : Int) * 77419171221526985498769326194354726198526692950668410283606922108125555585585834227029258724960349672887628233176656067371368408203125 * 4986260303245232280996786699348394614558391004461310143046972763483373073361057130920266332689863197357875074309926777038464000000000000000000000000000000000 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS000G026082P05LogY * q11EdgeS000G026082P05LogH0)) - ((2 : Rat) * ((q11EdgeS000G026082P05LogY * q11EdgeS000G026082P05LogP6) / ((1 : Rat) - (q11EdgeS000G026082P05LogY ^ 2))))) = N3.frac (8707914739607777509037732015240646152896513777635679310148154146945258387332815252394393878492054313418543042186489919906985127059332475876654254932174971787) (54848863335697555090964653692832340760142301049074411573516700398317103806971628440122929659588495170936625817409194547423104000000000000000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS000G026082P05LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (54848863335697555090964653692832340760142301049074411573516700398317103806971628440122929659588495170936625817409194547423104000000000000000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (54848863335697555090964653692832340760142301049074411573516700398317103806971628440122929659588495170936625817409194547423104000000000000000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((8707914739607777509037732015240646152896513777635679310148154146945258387332815252394393878492054313418543042186489919906985127059332475876654254932174971787 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 54848863335697555090964653692832340760142301049074411573516700398317103806971628440122929659588495170936625817409194547423104000000000000000000000000000000000) * (54848863335697555090964653692832340760142301049074411573516700398317103806971628440122929659588495170936625817409194547423104000000000000000000000000000000000 : Int) = (46726249717664294904912439429044575956631462870554911044364952800933650284255021682951438554019170607351689595622387275551827917663631725171224622932174971787 : Int) * 54848863335697555090964653692832340760142301049074411573516700398317103806971628440122929659588495170936625817409194547423104000000000000000000000000000000000 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS000G026082P05LogY * q11EdgeS000G026082P05LogH0)) - ((2 : Rat) * ((q11EdgeS000G026082P05LogY * q11EdgeS000G026082P05LogP6) / ((1 : Rat) - (q11EdgeS000G026082P05LogY ^ 2))))) + ((q11EdgeS000G026082P05LogK : Rat) * L2.lo)) = N3.frac (46726249717664294904912439429044575956631462870554911044364952800933650284255021682951438554019170607351689595622387275551827917663631725171224622932174971787) (54848863335697555090964653692832340760142301049074411573516700398317103806971628440122929659588495170936625817409194547423104000000000000000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (77419171221526985498769326194354726198526692950668410283606922108125555585585834227029258724960349672887628233176656067371368408203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (4986260303245232280996786699348394614558391004461310143046972763483373073361057130920266332689863197357875074309926777038464000000000000000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (10969772667139511018192930738566468152028460209814882314703340079663420761394325688024585931917699034187325163481838909484620800000000000000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((12291221753895998521588826478113416081150890838274135865237873495243295913788076498629352720342472337431628549974626551307261782067448 : Int) * 4986260303245232280996786699348394614558391004461310143046972763483373073361057130920266332689863197357875074309926777038464000000000000000000000000000000000 + (48530233277942459199049800877018039366372917848103559943992208964058029214279461782362121036110885568862259225214365499229515011672921942844799 : Int) * 77419171221526985498769326194354726198526692950668410283606922108125555585585834227029258724960349672887628233176656067371368408203125) * (10969772667139511018192930738566468152028460209814882314703340079663420761394325688024585931917699034187325163481838909484620800000000000000000000000000000000 : Int) = (1741582947921769034833969349868605049703161634900347902868162485052805243186004905807421605330253256016267496333800977921987968620063105041382211842983511473 : Int) * 77419171221526985498769326194354726198526692950668410283606922108125555585585834227029258724960349672887628233176656067371368408203125 * 4986260303245232280996786699348394614558391004461310143046972763483373073361057130920266332689863197357875074309926777038464000000000000000000000000000000000 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS000G026082P05LogY * q11EdgeS000G026082P05LogH0)) + ((2 : Rat) * ((q11EdgeS000G026082P05LogY * q11EdgeS000G026082P05LogP6) / ((1 : Rat) - (q11EdgeS000G026082P05LogY ^ 2))))) = N3.frac (1741582947921769034833969349868605049703161634900347902868162485052805243186004905807421605330253256016267496333800977921987968620063105041382211842983511473) (10969772667139511018192930738566468152028460209814882314703340079663420761394325688024585931917699034187325163481838909484620800000000000000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (10969772667139511018192930738566468152028460209814882314703340079663420761394325688024585931917699034187325163481838909484620800000000000000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1288692446974 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (10969772667139511018192930738566468152028460209814882314703340079663420761394325688024585931917699034187325163481838909484620800000000000000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((1741582947921769034833969349868605049703161634900347902868162485052805243186004905807421605330253256016267496333800977921987968620063105041382211842983511473 : Int) * 1288692446974 + (1 : Int) * 10969772667139511018192930738566468152028460209814882314703340079663420761394325688024585931917699034187325163481838909484620800000000000000000000000000000000) * (10969772667139511018192930738566468152028460209814882314703340079663420761394325688024585931917699034187325163481838909484620800000000000000000000000000000000 : Int) = (1741582947930281362731054348880411270612031002934797990538080041878620329659569542917230790277606039516013476768790460447287168620063105041382211842983511473 : Int) * 10969772667139511018192930738566468152028460209814882314703340079663420761394325688024585931917699034187325163481838909484620800000000000000000000000000000000 * 1288692446974 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS000G026082P05LogY * q11EdgeS000G026082P05LogH0)) + ((2 : Rat) * ((q11EdgeS000G026082P05LogY * q11EdgeS000G026082P05LogP6) / ((1 : Rat) - (q11EdgeS000G026082P05LogY ^ 2))))) + ((q11EdgeS000G026082P05LogUp - q11EdgeS000G026082P05LogDown) / q11EdgeS000G026082P05LogDown)) = N3.frac (1741582947930281362731054348880411270612031002934797990538080041878620329659569542917230790277606039516013476768790460447287168620063105041382211842983511473) (10969772667139511018192930738566468152028460209814882314703340079663420761394325688024585931917699034187325163481838909484620800000000000000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS000G026082P05LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (10969772667139511018192930738566468152028460209814882314703340079663420761394325688024585931917699034187325163481838909484620800000000000000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (10969772667139511018192930738566468152028460209814882314703340079663420761394325688024585931917699034187325163481838909484620800000000000000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((1741582947930281362731054348880411270612031002934797990538080041878620329659569542917230790277606039516013476768790460447287168620063105041382211842983511473 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 10969772667139511018192930738566468152028460209814882314703340079663420761394325688024585931917699034187325163481838909484620800000000000000000000000000000000) * (10969772667139511018192930738566468152028460209814882314703340079663420761394325688024585931917699034187325163481838909484620800000000000000000000000000000000 : Int) = (9345249943541584841916965604308336742377213752257210805533468232886113591358714169108303146144423623990667373387887630610443051904404793809780906242983511473 : Int) * 10969772667139511018192930738566468152028460209814882314703340079663420761394325688024585931917699034187325163481838909484620800000000000000000000000000000000 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS000G026082P05LogY * q11EdgeS000G026082P05LogH0)) + ((2 : Rat) * ((q11EdgeS000G026082P05LogY * q11EdgeS000G026082P05LogP6) / ((1 : Rat) - (q11EdgeS000G026082P05LogY ^ 2))))) + ((q11EdgeS000G026082P05LogUp - q11EdgeS000G026082P05LogDown) / q11EdgeS000G026082P05LogDown)) + ((q11EdgeS000G026082P05LogK : Rat) * L2.hi)) = N3.frac (9345249943541584841916965604308336742377213752257210805533468232886113591358714169108303146144423623990667373387887630610443051904404793809780906242983511473) (10969772667139511018192930738566468152028460209814882314703340079663420761394325688024585931917699034187325163481838909484620800000000000000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (54848863335697555090964653692832340760142301049074411573516700398317103806971628440122929659588495170936625817409194547423104000000000000000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (936684039785 : Int) * 54848863335697555090964653692832340760142301049074411573516700398317103806971628440122929659588495170936625817409194547423104000000000000000000000000000000000 ≤ (46726249717664294904912439429044575956631462870554911044364952800933650284255021682951438554019170607351689595622387275551827917663631725171224622932174971787 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 40372808063214441734090320631723864427272455027207958100784907239376219949767456937715464176827986918882106085792346038387580978808257475487521273571245555712 rfl
  have hInt114 : (46726249717664294904912439429044575956631462870554911044364952800933650284255021682951438554019170607351689595622387275551827917663631725171224622932174971787 : Int) * 1099511627776 < ((936684039785 : Int)+1) * 54848863335697555090964653692832340760142301049074411573516700398317103806971628440122929659588495170936625817409194547423104000000000000000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14476055272483113356874333061108476332869846021866453472731793158940883857204171502407465482760508252054519731616848509035523021191742524512478726428754444287 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS000G026082P05LogY * q11EdgeS000G026082P05LogH0)) - ((2 : Rat) * ((q11EdgeS000G026082P05LogY * q11EdgeS000G026082P05LogP6) / ((1 : Rat) - (q11EdgeS000G026082P05LogY ^ 2))))) + ((q11EdgeS000G026082P05LogK : Rat) * L2.lo))) = N3.frac (936684039785) 1099511627776 := root129_rdn_cert (936684039785 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (10969772667139511018192930738566468152028460209814882314703340079663420761394325688024585931917699034187325163481838909484620800000000000000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((936684039787 : Int)-1) * 10969772667139511018192930738566468152028460209814882314703340079663420761394325688024585931917699034187325163481838909484620800000000000000000000000000000000 < (9345249943541584841916965604308336742377213752257210805533468232886113591358714169108303146144423623990667373387887630610443051904404793809780906242983511473 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6698974505317982076326831098191332781257513265188672820856987306516128002322653855943347782993391138548961194528642361638222786209852733147241278406601474047 rfl
  have hInt118 : (9345249943541584841916965604308336742377213752257210805533468232886113591358714169108303146144423623990667373387887630610443051904404793809780906242983511473 : Int) * 1099511627776 ≤ (936684039787 : Int) * 10969772667139511018192930738566468152028460209814882314703340079663420761394325688024585931917699034187325163481838909484620800000000000000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4270798161821528941866099640375135370770946944626209493846352773147292759071671832081238148924307895638363968953196547846398013790147266852758721593398525952 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS000G026082P05LogY * q11EdgeS000G026082P05LogH0)) + ((2 : Rat) * ((q11EdgeS000G026082P05LogY * q11EdgeS000G026082P05LogP6) / ((1 : Rat) - (q11EdgeS000G026082P05LogY ^ 2))))) + ((q11EdgeS000G026082P05LogUp - q11EdgeS000G026082P05LogDown) / q11EdgeS000G026082P05LogDown)) + ((q11EdgeS000G026082P05LogK : Rat) * L2.hi))) = N3.frac (936684039787) 1099511627776 := root129_rup_cert (936684039787 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS000G026082P05LogPositive.lo = N3.frac (936684039785) (1099511627776) := rfl
  have hBridge121 : q11EdgeS000G026082P05LogPositive.hi = N3.frac (936684039787) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (936684039785 : Int) * 1099511627776 = (936684039785 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS000G026082P05LogY * q11EdgeS000G026082P05LogH0)) - ((2 : Rat) * ((q11EdgeS000G026082P05LogY * q11EdgeS000G026082P05LogP6) / ((1 : Rat) - (q11EdgeS000G026082P05LogY ^ 2))))) + ((q11EdgeS000G026082P05LogK : Rat) * L2.lo))) = q11EdgeS000G026082P05LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (936684039787 : Int) * 1099511627776 = (936684039787 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS000G026082P05LogY * q11EdgeS000G026082P05LogH0)) + ((2 : Rat) * ((q11EdgeS000G026082P05LogY * q11EdgeS000G026082P05LogP6) / ((1 : Rat) - (q11EdgeS000G026082P05LogY ^ 2))))) + ((q11EdgeS000G026082P05LogUp - q11EdgeS000G026082P05LogDown) / q11EdgeS000G026082P05LogDown)) + ((q11EdgeS000G026082P05LogK : Rat) * L2.hi))) = q11EdgeS000G026082P05LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS000G026082P05LogValue : QI := ⟨((936684039785 : Rat) / 1099511627776), ((936684039787 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G026082P05LogValue_exact : logI q11EdgeS000G026082P05LogArgument = q11EdgeS000G026082P05LogValue := by
  refine q11LogI082_exact q11EdgeS000G026082P05LogArgument q11EdgeS000G026082P05LogK q11EdgeS000G026082P05LogPositive q11EdgeS000G026082P05LogValue q11EdgeS000G026082P05LogK_exact q11EdgeS000G026082P05LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G026082P05LogArgument = N3.frac (23460556226889302020998670249298129668009) (10008266295855922497567379151601006250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (10008266295855922497567379151601006250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10008266295855922497567379151601006249999 rfl
  have hInt7 : (0 : Int) * 10008266295855922497567379151601006250000 < (23460556226889302020998670249298129668009 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23460556226889302020998670249298129668008 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G026082P05LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G026082P05LogPositive.lo = N3.frac (936684039785) (1099511627776) := rfl
  have hBridge10 : q11EdgeS000G026082P05LogPositive.hi = N3.frac (936684039787) (1099511627776) := rfl
  have hBridge11 : q11EdgeS000G026082P05LogValue.lo = N3.frac (936684039785) (1099511627776) := rfl
  have hBridge12 : q11EdgeS000G026082P05LogValue.hi = N3.frac (936684039787) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (936684039785 : Int) * 1099511627776 = (936684039785 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS000G026082P05LogPositive.lo = q11EdgeS000G026082P05LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (936684039787 : Int) * 1099511627776 = (936684039787 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS000G026082P05LogPositive.hi = q11EdgeS000G026082P05LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G026082P05AtanMagnitude : Rat := ((153097635720525721997 : Rat) / 4655122305000000000)
def q11EdgeS000G026082P05AtanReduced : Rat := ((4655122305000000000 : Rat) / 153097635720525721997)
def q11EdgeS000G026082P05AtanRatio : Rat := ((4655122305000000000 : Rat) / 153097635720525721997)
def q11EdgeS000G026082P05AtanDown : Rat := ((1044750193 : Rat) / 34359738368)
def q11EdgeS000G026082P05AtanUp : Rat := ((33432006177 : Rat) / 1099511627776)
def q11EdgeS000G026082P05AtanIndex : Nat := 0
theorem q11EdgeS000G026082P05AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G026082P05AtanArgument = q11EdgeS000G026082P05AtanMagnitude := by
  have hBridge1 : q11EdgeS000G026082P05AtanArgument = N3.frac (153097635720525721997) (4655122305000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (4655122305000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4655122304999999999 rfl
  have hInt5 : (0 : Int) * 4655122305000000000 ≤ (153097635720525721997 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 153097635720525721997 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G026082P05AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G026082P05AtanMagnitude = N3.frac (153097635720525721997) (4655122305000000000) := rfl
  have hInt8 : (4655122305000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4655122305000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (153097635720525721997 : Int) * 4655122305000000000 = (153097635720525721997 : Int) * 4655122305000000000 := rfl
  have hBridge11 : q11EdgeS000G026082P05AtanArgument = q11EdgeS000G026082P05AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G026082P05AtanReduced_exact : q11AtanPArg082 q11EdgeS000G026082P05AtanMagnitude = q11EdgeS000G026082P05AtanReduced := by
  have hBridge1 : q11EdgeS000G026082P05AtanMagnitude = N3.frac (153097635720525721997) (4655122305000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (4655122305000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4655122304999999999 rfl
  have hInt5 : (1 : Int) * 4655122305000000000 < (153097635720525721997 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 148442513415525721996 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G026082P05AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4655122305000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (153097635720525721997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (153097635720525721997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 4655122305000000000 * (153097635720525721997 : Int) = (4655122305000000000 : Int) * 1 * (153097635720525721997 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G026082P05AtanMagnitude) = N3.frac (4655122305000000000) (153097635720525721997) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G026082P05AtanReduced = N3.frac (4655122305000000000) (153097635720525721997) := rfl
  have hInt14 : (153097635720525721997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (153097635720525721997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (4655122305000000000 : Int) * 153097635720525721997 = (4655122305000000000 : Int) * 153097635720525721997 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G026082P05AtanMagnitude) = q11EdgeS000G026082P05AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G026082P05AtanIndex_exact : atIdx q11EdgeS000G026082P05AtanReduced = q11EdgeS000G026082P05AtanIndex := by
  have hBridge1 : q11EdgeS000G026082P05AtanReduced = N3.frac (4655122305000000000) (153097635720525721997) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (153097635720525721997 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 153097635720525721996 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (4655122305000000000 : Int) * 8 < (1 : Int) * 153097635720525721997 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 115856657280525721996 rfl
  have hBridge13 : q11EdgeS000G026082P05AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G026082P05AtanIndex]
theorem q11EdgeS000G026082P05AtanRatio_exact : (q11EdgeS000G026082P05AtanReduced - (q11EdgeS000G026082P05AtanIndex : Rat) / 4) / (1 + q11EdgeS000G026082P05AtanReduced * ((q11EdgeS000G026082P05AtanIndex : Rat) / 4)) = q11EdgeS000G026082P05AtanRatio := by
  have hBridge1 : q11EdgeS000G026082P05AtanReduced = N3.frac (4655122305000000000) (153097635720525721997) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G026082P05AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G026082P05AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G026082P05AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G026082P05AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (153097635720525721997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (153097635720525721997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((4655122305000000000 : Int) * 1 - (0 : Int) * 153097635720525721997) * (153097635720525721997 : Int) = (4655122305000000000 : Int) * 153097635720525721997 * 1 := rfl
  have hBridge16 : (q11EdgeS000G026082P05AtanReduced - ((q11EdgeS000G026082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (4655122305000000000) (153097635720525721997) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (153097635720525721997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4655122305000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 153097635720525721997 * 1 := rfl
  have hBridge22 : (q11EdgeS000G026082P05AtanReduced * ((q11EdgeS000G026082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G026082P05AtanReduced * ((q11EdgeS000G026082P05AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (153097635720525721997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (153097635720525721997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (4655122305000000000 : Int) * 1 * (153097635720525721997 : Int) = (4655122305000000000 : Int) * 153097635720525721997 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G026082P05AtanReduced - ((q11EdgeS000G026082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G026082P05AtanReduced * ((q11EdgeS000G026082P05AtanIndex : Rat) / (4 : Rat))))) = N3.frac (4655122305000000000) (153097635720525721997) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G026082P05AtanRatio = N3.frac (4655122305000000000) (153097635720525721997) := rfl
  have hInt35 : (153097635720525721997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (153097635720525721997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (4655122305000000000 : Int) * 153097635720525721997 = (4655122305000000000 : Int) * 153097635720525721997 := rfl
  have hBridge38 : ((q11EdgeS000G026082P05AtanReduced - ((q11EdgeS000G026082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G026082P05AtanReduced * ((q11EdgeS000G026082P05AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G026082P05AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G026082P05AtanDown_exact : rdn q11EdgeS000G026082P05AtanRatio = q11EdgeS000G026082P05AtanDown := by
  have hBridge1 : q11EdgeS000G026082P05AtanRatio = N3.frac (4655122305000000000) (153097635720525721997) := rfl
  have hInt2 : 0 < (153097635720525721997 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (33432006176 : Int) * 153097635720525721997 ≤ (4655122305000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 127300995909436946528 rfl
  have hInt4 : (4655122305000000000 : Int) * 1099511627776 < ((33432006176 : Int)+1) * 153097635720525721997 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25796639811088775468 rfl
  have hBridge5 : (rdn q11EdgeS000G026082P05AtanRatio) = N3.frac (33432006176) 1099511627776 := root129_rdn_cert (33432006176 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G026082P05AtanDown = N3.frac (1044750193) (34359738368) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (33432006176 : Int) * 34359738368 = (1044750193 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G026082P05AtanRatio) = q11EdgeS000G026082P05AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G026082P05AtanUp_exact : rup q11EdgeS000G026082P05AtanRatio = q11EdgeS000G026082P05AtanUp := by
  have hBridge1 : q11EdgeS000G026082P05AtanRatio = N3.frac (4655122305000000000) (153097635720525721997) := rfl
  have hInt2 : 0 < (153097635720525721997 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((33432006177 : Int)-1) * 153097635720525721997 < (4655122305000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 127300995909436946527 rfl
  have hInt4 : (4655122305000000000 : Int) * 1099511627776 ≤ (33432006177 : Int) * 153097635720525721997 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 25796639811088775469 rfl
  have hBridge5 : (rup q11EdgeS000G026082P05AtanRatio) = N3.frac (33432006177) 1099511627776 := root129_rup_cert (33432006177 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G026082P05AtanUp = N3.frac (33432006177) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (33432006177 : Int) * 1099511627776 = (33432006177 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G026082P05AtanRatio) = q11EdgeS000G026082P05AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G026082P05AtanH0 : Rat := ((7944524966749238974339590575708086885117841568208633680816175973609556752691787822450008493179197777930328997 : Rat) / (3465 * 2 ^ 350))
def q11EdgeS000G026082P05AtanH1 : Rat := ((2242538713235768594445760563459572861796954756995038813537211999840251487842564804422587 : Rat) / (3465 * 2 ^ 280))
def q11EdgeS000G026082P05AtanH2 : Rat := ((1139582139446568734754564555873669860605203884787954396906605027557 : Rat) / (3465 * 2 ^ 210))
def q11EdgeS000G026082P05AtanH3 : Rat := ((137886712290103567118827134363875476915473535 : Rat) / (693 * 2 ^ 140))
def q11EdgeS000G026082P05AtanH4 : Rat := ((12976684301199562502423 : Rat) / (99 * 2 ^ 70))
def q11EdgeS000G026082P05AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G026082P05AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G026082P05AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G026082P05AtanP1 : Rat := ((1091502965773537249 : Rat) / (1 * 2 ^ 70))
def q11EdgeS000G026082P05AtanP2 : Rat := ((1191378724292427627241246445590488001 : Rat) / (1 * 2 ^ 140))
def q11EdgeS000G026082P05AtanP3 : Rat := ((1300393410924678103088029203965520063741517233861049249 : Rat) / (1 * 2 ^ 210))
def q11EdgeS000G026082P05AtanP4 : Rat := ((1419383264696652282895561578208207422608003335318851541461488969324976001 : Rat) / (1 * 2 ^ 280))
def q11EdgeS000G026082P05AtanP5 : Rat := ((1549261042985721618204611474374940246628918792135990983285404602554534970420830287804561249 : Rat) / (1 * 2 ^ 350))
def q11EdgeS000G026082P05AtanP6 : Rat := ((1691023023176318724108977247779092279895121389277368207782561864012318352522496910394107376931821843203464001 : Rat) / (1 * 2 ^ 420))
theorem q11EdgeS000G026082P05AtanH6_exact : hsum (-q11EdgeS000G026082P05AtanDown ^ 2) 6 0 = q11EdgeS000G026082P05AtanH6 := by
  have hBridge1 : q11EdgeS000G026082P05AtanDown = N3.frac (1044750193) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1044750193 : Int) * (1044750193 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (1091502965773537249 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS000G026082P05AtanDown * q11EdgeS000G026082P05AtanDown) = N3.frac (1091502965773537249) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G026082P05AtanDown ^ 2) = (q11EdgeS000G026082P05AtanDown * q11EdgeS000G026082P05AtanDown) := pow_two q11EdgeS000G026082P05AtanDown
  have hBridge8 : (q11EdgeS000G026082P05AtanDown ^ 2) = N3.frac (1091502965773537249) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G026082P05AtanDown ^ 2)) = N3.frac (-1091502965773537249) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1091502965773537249) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G026082P05AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G026082P05AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G026082P05AtanH5_exact : hsum (-q11EdgeS000G026082P05AtanDown ^ 2) 5 1 = q11EdgeS000G026082P05AtanH5 := by
  have hBridge1 : q11EdgeS000G026082P05AtanDown = N3.frac (1044750193) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1044750193 : Int) * (1044750193 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (1091502965773537249 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS000G026082P05AtanDown * q11EdgeS000G026082P05AtanDown) = N3.frac (1091502965773537249) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G026082P05AtanDown ^ 2) = (q11EdgeS000G026082P05AtanDown * q11EdgeS000G026082P05AtanDown) := pow_two q11EdgeS000G026082P05AtanDown
  have hBridge8 : (q11EdgeS000G026082P05AtanDown ^ 2) = N3.frac (1091502965773537249) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G026082P05AtanDown ^ 2)) = N3.frac (-1091502965773537249) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1091502965773537249) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G026082P05AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G026082P05AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1091502965773537249 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G026082P05AtanDown ^ 2)) * q11EdgeS000G026082P05AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G026082P05AtanDown ^ 2)) * q11EdgeS000G026082P05AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G026082P05AtanDown ^ 2)) * q11EdgeS000G026082P05AtanH6)) = q11EdgeS000G026082P05AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G026082P05AtanDown ^ 2) 5 0 q11EdgeS000G026082P05AtanH6 q11EdgeS000G026082P05AtanH5 q11EdgeS000G026082P05AtanH6_exact hBridge33
private theorem root158SharedFracBridge_a7eeda130bb6e0b0 : q11EdgeS000G026082P05AtanH4 = N3.frac (12976684301199562502423) (((99 * 2 ^ 70 : Nat) : Int)) := by simp only [q11EdgeS000G026082P05AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G026082P05AtanH4_exact : hsum (-q11EdgeS000G026082P05AtanDown ^ 2) 4 2 = q11EdgeS000G026082P05AtanH4 := by
  have hBridge1 : q11EdgeS000G026082P05AtanDown = N3.frac (1044750193) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1044750193 : Int) * (1044750193 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (1091502965773537249 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS000G026082P05AtanDown * q11EdgeS000G026082P05AtanDown) = N3.frac (1091502965773537249) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G026082P05AtanDown ^ 2) = (q11EdgeS000G026082P05AtanDown * q11EdgeS000G026082P05AtanDown) := pow_two q11EdgeS000G026082P05AtanDown
  have hBridge8 : (q11EdgeS000G026082P05AtanDown ^ 2) = N3.frac (1091502965773537249) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G026082P05AtanDown ^ 2)) = N3.frac (-1091502965773537249) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1091502965773537249) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G026082P05AtanH4 = N3.frac (12976684301199562502423) (((99 * 2 ^ 70 : Nat) : Int)) := root158SharedFracBridge_a7eeda130bb6e0b0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G026082P05AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1091502965773537249 : Int) * (1 : Int) * (((11 * 2 ^ 70 : Nat) : Int) : Int) = (-1091502965773537249 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G026082P05AtanDown ^ 2)) * q11EdgeS000G026082P05AtanH5) = N3.frac (-1091502965773537249) (((11 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 70 : Nat) : Int) + (-1091502965773537249 : Int) * 9) * (((99 * 2 ^ 70 : Nat) : Int) : Int) = (12976684301199562502423 : Int) * 9 * ((11 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G026082P05AtanDown ^ 2)) * q11EdgeS000G026082P05AtanH5)) = N3.frac (12976684301199562502423) (((99 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (12976684301199562502423 : Int) * ((99 * 2 ^ 70 : Nat) : Int) = (12976684301199562502423 : Int) * ((99 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G026082P05AtanDown ^ 2)) * q11EdgeS000G026082P05AtanH5)) = q11EdgeS000G026082P05AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G026082P05AtanDown ^ 2) 4 1 q11EdgeS000G026082P05AtanH5 q11EdgeS000G026082P05AtanH4 q11EdgeS000G026082P05AtanH5_exact hBridge33
private theorem root158SharedFracBridge_00e21acd7e9ce8c5 : q11EdgeS000G026082P05AtanH3 = N3.frac (137886712290103567118827134363875476915473535) (((693 * 2 ^ 140 : Nat) : Int)) := by simp only [q11EdgeS000G026082P05AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G026082P05AtanH3_exact : hsum (-q11EdgeS000G026082P05AtanDown ^ 2) 3 3 = q11EdgeS000G026082P05AtanH3 := by
  have hBridge1 : q11EdgeS000G026082P05AtanDown = N3.frac (1044750193) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1044750193 : Int) * (1044750193 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (1091502965773537249 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS000G026082P05AtanDown * q11EdgeS000G026082P05AtanDown) = N3.frac (1091502965773537249) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G026082P05AtanDown ^ 2) = (q11EdgeS000G026082P05AtanDown * q11EdgeS000G026082P05AtanDown) := pow_two q11EdgeS000G026082P05AtanDown
  have hBridge8 : (q11EdgeS000G026082P05AtanDown ^ 2) = N3.frac (1091502965773537249) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G026082P05AtanDown ^ 2)) = N3.frac (-1091502965773537249) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1091502965773537249) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G026082P05AtanH3 = N3.frac (137886712290103567118827134363875476915473535) (((693 * 2 ^ 140 : Nat) : Int)) := root158SharedFracBridge_00e21acd7e9ce8c5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G026082P05AtanH4 = N3.frac (12976684301199562502423) (((99 * 2 ^ 70 : Nat) : Int)) := root158SharedFracBridge_a7eeda130bb6e0b0
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-1091502965773537249 : Int) * (12976684301199562502423 : Int) * (((99 * 2 ^ 140 : Nat) : Int) : Int) = (-14164089400666224203588921162322843254327 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * ((99 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G026082P05AtanDown ^ 2)) * q11EdgeS000G026082P05AtanH4) = N3.frac (-14164089400666224203588921162322843254327) (((99 * 2 ^ 140 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 140 : Nat) : Int) + (-14164089400666224203588921162322843254327 : Int) * 7) * (((693 * 2 ^ 140 : Nat) : Int) : Int) = (137886712290103567118827134363875476915473535 : Int) * 7 * ((99 * 2 ^ 140 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G026082P05AtanDown ^ 2)) * q11EdgeS000G026082P05AtanH4)) = N3.frac (137886712290103567118827134363875476915473535) (((693 * 2 ^ 140 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (137886712290103567118827134363875476915473535 : Int) * ((693 * 2 ^ 140 : Nat) : Int) = (137886712290103567118827134363875476915473535 : Int) * ((693 * 2 ^ 140 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G026082P05AtanDown ^ 2)) * q11EdgeS000G026082P05AtanH4)) = q11EdgeS000G026082P05AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G026082P05AtanDown ^ 2) 3 2 q11EdgeS000G026082P05AtanH4 q11EdgeS000G026082P05AtanH3 q11EdgeS000G026082P05AtanH4_exact hBridge33
private theorem root158SharedFracBridge_2d8f5d5705e16acc : q11EdgeS000G026082P05AtanH2 = N3.frac (1139582139446568734754564555873669860605203884787954396906605027557) (((3465 * 2 ^ 210 : Nat) : Int)) := by simp only [q11EdgeS000G026082P05AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G026082P05AtanH2_exact : hsum (-q11EdgeS000G026082P05AtanDown ^ 2) 2 4 = q11EdgeS000G026082P05AtanH2 := by
  have hBridge1 : q11EdgeS000G026082P05AtanDown = N3.frac (1044750193) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1044750193 : Int) * (1044750193 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (1091502965773537249 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS000G026082P05AtanDown * q11EdgeS000G026082P05AtanDown) = N3.frac (1091502965773537249) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G026082P05AtanDown ^ 2) = (q11EdgeS000G026082P05AtanDown * q11EdgeS000G026082P05AtanDown) := pow_two q11EdgeS000G026082P05AtanDown
  have hBridge8 : (q11EdgeS000G026082P05AtanDown ^ 2) = N3.frac (1091502965773537249) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G026082P05AtanDown ^ 2)) = N3.frac (-1091502965773537249) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1091502965773537249) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G026082P05AtanH2 = N3.frac (1139582139446568734754564555873669860605203884787954396906605027557) (((3465 * 2 ^ 210 : Nat) : Int)) := root158SharedFracBridge_2d8f5d5705e16acc
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G026082P05AtanH3 = N3.frac (137886712290103567118827134363875476915473535) (((693 * 2 ^ 140 : Nat) : Int)) := root158SharedFracBridge_00e21acd7e9ce8c5
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-1091502965773537249 : Int) * (137886712290103567118827134363875476915473535 : Int) * (((693 * 2 ^ 210 : Nat) : Int) : Int) = (-150503755405410491765817527714807869566414019223289678796205215 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * ((693 * 2 ^ 140 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G026082P05AtanDown ^ 2)) * q11EdgeS000G026082P05AtanH3) = N3.frac (-150503755405410491765817527714807869566414019223289678796205215) (((693 * 2 ^ 210 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 210 : Nat) : Int) + (-150503755405410491765817527714807869566414019223289678796205215 : Int) * 5) * (((3465 * 2 ^ 210 : Nat) : Int) : Int) = (1139582139446568734754564555873669860605203884787954396906605027557 : Int) * 5 * ((693 * 2 ^ 210 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G026082P05AtanDown ^ 2)) * q11EdgeS000G026082P05AtanH3)) = N3.frac (1139582139446568734754564555873669860605203884787954396906605027557) (((3465 * 2 ^ 210 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1139582139446568734754564555873669860605203884787954396906605027557 : Int) * ((3465 * 2 ^ 210 : Nat) : Int) = (1139582139446568734754564555873669860605203884787954396906605027557 : Int) * ((3465 * 2 ^ 210 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G026082P05AtanDown ^ 2)) * q11EdgeS000G026082P05AtanH3)) = q11EdgeS000G026082P05AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G026082P05AtanDown ^ 2) 2 3 q11EdgeS000G026082P05AtanH3 q11EdgeS000G026082P05AtanH2 q11EdgeS000G026082P05AtanH3_exact hBridge33
private theorem root158SharedFracBridge_5bc318c5621a9163 : q11EdgeS000G026082P05AtanH1 = N3.frac (2242538713235768594445760563459572861796954756995038813537211999840251487842564804422587) (((3465 * 2 ^ 280 : Nat) : Int)) := by simp only [q11EdgeS000G026082P05AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G026082P05AtanH1_exact : hsum (-q11EdgeS000G026082P05AtanDown ^ 2) 1 5 = q11EdgeS000G026082P05AtanH1 := by
  have hBridge1 : q11EdgeS000G026082P05AtanDown = N3.frac (1044750193) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1044750193 : Int) * (1044750193 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (1091502965773537249 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS000G026082P05AtanDown * q11EdgeS000G026082P05AtanDown) = N3.frac (1091502965773537249) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G026082P05AtanDown ^ 2) = (q11EdgeS000G026082P05AtanDown * q11EdgeS000G026082P05AtanDown) := pow_two q11EdgeS000G026082P05AtanDown
  have hBridge8 : (q11EdgeS000G026082P05AtanDown ^ 2) = N3.frac (1091502965773537249) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G026082P05AtanDown ^ 2)) = N3.frac (-1091502965773537249) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1091502965773537249) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G026082P05AtanH1 = N3.frac (2242538713235768594445760563459572861796954756995038813537211999840251487842564804422587) (((3465 * 2 ^ 280 : Nat) : Int)) := root158SharedFracBridge_5bc318c5621a9163
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G026082P05AtanH2 = N3.frac (1139582139446568734754564555873669860605203884787954396906605027557) (((3465 * 2 ^ 210 : Nat) : Int)) := root158SharedFracBridge_2d8f5d5705e16acc
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1091502965773537249 : Int) * (1139582139446568734754564555873669860605203884787954396906605027557 : Int) * (((3465 * 2 ^ 280 : Nat) : Int) : Int) = (-1243857284948482466217938921591475375025142110182333508631333408182961569451010970693 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * ((3465 * 2 ^ 210 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G026082P05AtanDown ^ 2)) * q11EdgeS000G026082P05AtanH2) = N3.frac (-1243857284948482466217938921591475375025142110182333508631333408182961569451010970693) (((3465 * 2 ^ 280 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 280 : Nat) : Int) + (-1243857284948482466217938921591475375025142110182333508631333408182961569451010970693 : Int) * 3) * (((3465 * 2 ^ 280 : Nat) : Int) : Int) = (2242538713235768594445760563459572861796954756995038813537211999840251487842564804422587 : Int) * 3 * ((3465 * 2 ^ 280 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G026082P05AtanDown ^ 2)) * q11EdgeS000G026082P05AtanH2)) = N3.frac (2242538713235768594445760563459572861796954756995038813537211999840251487842564804422587) (((3465 * 2 ^ 280 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2242538713235768594445760563459572861796954756995038813537211999840251487842564804422587 : Int) * ((3465 * 2 ^ 280 : Nat) : Int) = (2242538713235768594445760563459572861796954756995038813537211999840251487842564804422587 : Int) * ((3465 * 2 ^ 280 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G026082P05AtanDown ^ 2)) * q11EdgeS000G026082P05AtanH2)) = q11EdgeS000G026082P05AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G026082P05AtanDown ^ 2) 1 4 q11EdgeS000G026082P05AtanH2 q11EdgeS000G026082P05AtanH1 q11EdgeS000G026082P05AtanH2_exact hBridge33
private theorem root158SharedFracBridge_ed25895783c3b3cc : q11EdgeS000G026082P05AtanH0 = N3.frac (7944524966749238974339590575708086885117841568208633680816175973609556752691787822450008493179197777930328997) (((3465 * 2 ^ 350 : Nat) : Int)) := by simp only [q11EdgeS000G026082P05AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G026082P05AtanH0_exact : hsum (-q11EdgeS000G026082P05AtanDown ^ 2) 0 6 = q11EdgeS000G026082P05AtanH0 := by
  have hBridge1 : q11EdgeS000G026082P05AtanDown = N3.frac (1044750193) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1044750193 : Int) * (1044750193 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (1091502965773537249 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS000G026082P05AtanDown * q11EdgeS000G026082P05AtanDown) = N3.frac (1091502965773537249) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G026082P05AtanDown ^ 2) = (q11EdgeS000G026082P05AtanDown * q11EdgeS000G026082P05AtanDown) := pow_two q11EdgeS000G026082P05AtanDown
  have hBridge8 : (q11EdgeS000G026082P05AtanDown ^ 2) = N3.frac (1091502965773537249) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G026082P05AtanDown ^ 2)) = N3.frac (-1091502965773537249) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1091502965773537249) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G026082P05AtanH0 = N3.frac (7944524966749238974339590575708086885117841568208633680816175973609556752691787822450008493179197777930328997) (((3465 * 2 ^ 350 : Nat) : Int)) := root158SharedFracBridge_ed25895783c3b3cc
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G026082P05AtanH1 = N3.frac (2242538713235768594445760563459572861796954756995038813537211999840251487842564804422587) (((3465 * 2 ^ 280 : Nat) : Int)) := root158SharedFracBridge_5bc318c5621a9163
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1091502965773537249 : Int) * (2242538713235768594445760563459572861796954756995038813537211999840251487842564804422587 : Int) * (((3465 * 2 ^ 350 : Nat) : Int) : Int) = (-2447737656358813391903826513644364742256119259460412934569354866131012954812037512605793347387725981443163 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * ((3465 * 2 ^ 280 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G026082P05AtanDown ^ 2)) * q11EdgeS000G026082P05AtanH1) = N3.frac (-2447737656358813391903826513644364742256119259460412934569354866131012954812037512605793347387725981443163) (((3465 * 2 ^ 350 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 350 : Nat) : Int) + (-2447737656358813391903826513644364742256119259460412934569354866131012954812037512605793347387725981443163 : Int) * 1) * (((3465 * 2 ^ 350 : Nat) : Int) : Int) = (7944524966749238974339590575708086885117841568208633680816175973609556752691787822450008493179197777930328997 : Int) * 1 * ((3465 * 2 ^ 350 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G026082P05AtanDown ^ 2)) * q11EdgeS000G026082P05AtanH1)) = N3.frac (7944524966749238974339590575708086885117841568208633680816175973609556752691787822450008493179197777930328997) (((3465 * 2 ^ 350 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (7944524966749238974339590575708086885117841568208633680816175973609556752691787822450008493179197777930328997 : Int) * ((3465 * 2 ^ 350 : Nat) : Int) = (7944524966749238974339590575708086885117841568208633680816175973609556752691787822450008493179197777930328997 : Int) * ((3465 * 2 ^ 350 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G026082P05AtanDown ^ 2)) * q11EdgeS000G026082P05AtanH1)) = q11EdgeS000G026082P05AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G026082P05AtanDown ^ 2) 0 5 q11EdgeS000G026082P05AtanH1 q11EdgeS000G026082P05AtanH0 q11EdgeS000G026082P05AtanH1_exact hBridge33
theorem q11EdgeS000G026082P05AtanP0_exact : (q11EdgeS000G026082P05AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G026082P05AtanP0 := by
  have hBridge1 : q11EdgeS000G026082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G026082P05AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_321cef185d566c75 : q11EdgeS000G026082P05AtanP1 = N3.frac (1091502965773537249) (((1 * 2 ^ 70 : Nat) : Int)) := by simp only [q11EdgeS000G026082P05AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G026082P05AtanP1_exact : (q11EdgeS000G026082P05AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G026082P05AtanP1 := by
  have hBridge1 : q11EdgeS000G026082P05AtanP1 = N3.frac (1091502965773537249) (((1 * 2 ^ 70 : Nat) : Int)) := root158SharedFracBridge_321cef185d566c75
  have hBridge2 : q11EdgeS000G026082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G026082P05AtanDown = N3.frac (1044750193) (34359738368) := rfl
  have hInt4 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1044750193 : Int) * (1044750193 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (1091502965773537249 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS000G026082P05AtanDown * q11EdgeS000G026082P05AtanDown) = N3.frac (1091502965773537249) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G026082P05AtanDown ^ 2) = (q11EdgeS000G026082P05AtanDown * q11EdgeS000G026082P05AtanDown) := pow_two q11EdgeS000G026082P05AtanDown
  have hBridge10 : (q11EdgeS000G026082P05AtanDown ^ 2) = N3.frac (1091502965773537249) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1091502965773537249 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (1091502965773537249 : Int) * 1 * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G026082P05AtanP0 * (q11EdgeS000G026082P05AtanDown ^ 2)) = N3.frac (1091502965773537249) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1091502965773537249 : Int) * ((1 * 2 ^ 70 : Nat) : Int) = (1091502965773537249 : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G026082P05AtanP0 * (q11EdgeS000G026082P05AtanDown ^ 2)) = q11EdgeS000G026082P05AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G026082P05AtanDown ^ 2) 0 q11EdgeS000G026082P05AtanP0 q11EdgeS000G026082P05AtanP1 q11EdgeS000G026082P05AtanP0_exact hBridge19
private theorem root158SharedFracBridge_15230b52c4873c2a : q11EdgeS000G026082P05AtanP2 = N3.frac (1191378724292427627241246445590488001) (((1 * 2 ^ 140 : Nat) : Int)) := by simp only [q11EdgeS000G026082P05AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G026082P05AtanP2_exact : (q11EdgeS000G026082P05AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G026082P05AtanP2 := by
  have hBridge1 : q11EdgeS000G026082P05AtanP2 = N3.frac (1191378724292427627241246445590488001) (((1 * 2 ^ 140 : Nat) : Int)) := root158SharedFracBridge_15230b52c4873c2a
  have hBridge2 : q11EdgeS000G026082P05AtanP1 = N3.frac (1091502965773537249) (((1 * 2 ^ 70 : Nat) : Int)) := root158SharedFracBridge_321cef185d566c75
  have hBridge3 : q11EdgeS000G026082P05AtanDown = N3.frac (1044750193) (34359738368) := rfl
  have hInt4 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1044750193 : Int) * (1044750193 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (1091502965773537249 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS000G026082P05AtanDown * q11EdgeS000G026082P05AtanDown) = N3.frac (1091502965773537249) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G026082P05AtanDown ^ 2) = (q11EdgeS000G026082P05AtanDown * q11EdgeS000G026082P05AtanDown) := pow_two q11EdgeS000G026082P05AtanDown
  have hBridge10 : (q11EdgeS000G026082P05AtanDown ^ 2) = N3.frac (1091502965773537249) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1091502965773537249 : Int) * (1091502965773537249 : Int) * (((1 * 2 ^ 140 : Nat) : Int) : Int) = (1191378724292427627241246445590488001 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G026082P05AtanP1 * (q11EdgeS000G026082P05AtanDown ^ 2)) = N3.frac (1191378724292427627241246445590488001) (((1 * 2 ^ 140 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1191378724292427627241246445590488001 : Int) * ((1 * 2 ^ 140 : Nat) : Int) = (1191378724292427627241246445590488001 : Int) * ((1 * 2 ^ 140 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G026082P05AtanP1 * (q11EdgeS000G026082P05AtanDown ^ 2)) = q11EdgeS000G026082P05AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G026082P05AtanDown ^ 2) 1 q11EdgeS000G026082P05AtanP1 q11EdgeS000G026082P05AtanP2 q11EdgeS000G026082P05AtanP1_exact hBridge19
private theorem root158SharedFracBridge_788f0c1befcde3f2 : q11EdgeS000G026082P05AtanP3 = N3.frac (1300393410924678103088029203965520063741517233861049249) (((1 * 2 ^ 210 : Nat) : Int)) := by simp only [q11EdgeS000G026082P05AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G026082P05AtanP3_exact : (q11EdgeS000G026082P05AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G026082P05AtanP3 := by
  have hBridge1 : q11EdgeS000G026082P05AtanP3 = N3.frac (1300393410924678103088029203965520063741517233861049249) (((1 * 2 ^ 210 : Nat) : Int)) := root158SharedFracBridge_788f0c1befcde3f2
  have hBridge2 : q11EdgeS000G026082P05AtanP2 = N3.frac (1191378724292427627241246445590488001) (((1 * 2 ^ 140 : Nat) : Int)) := root158SharedFracBridge_15230b52c4873c2a
  have hBridge3 : q11EdgeS000G026082P05AtanDown = N3.frac (1044750193) (34359738368) := rfl
  have hInt4 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1044750193 : Int) * (1044750193 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (1091502965773537249 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS000G026082P05AtanDown * q11EdgeS000G026082P05AtanDown) = N3.frac (1091502965773537249) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G026082P05AtanDown ^ 2) = (q11EdgeS000G026082P05AtanDown * q11EdgeS000G026082P05AtanDown) := pow_two q11EdgeS000G026082P05AtanDown
  have hBridge10 : (q11EdgeS000G026082P05AtanDown ^ 2) = N3.frac (1091502965773537249) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1191378724292427627241246445590488001 : Int) * (1091502965773537249 : Int) * (((1 * 2 ^ 210 : Nat) : Int) : Int) = (1300393410924678103088029203965520063741517233861049249 : Int) * ((1 * 2 ^ 140 : Nat) : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G026082P05AtanP2 * (q11EdgeS000G026082P05AtanDown ^ 2)) = N3.frac (1300393410924678103088029203965520063741517233861049249) (((1 * 2 ^ 210 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1300393410924678103088029203965520063741517233861049249 : Int) * ((1 * 2 ^ 210 : Nat) : Int) = (1300393410924678103088029203965520063741517233861049249 : Int) * ((1 * 2 ^ 210 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G026082P05AtanP2 * (q11EdgeS000G026082P05AtanDown ^ 2)) = q11EdgeS000G026082P05AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G026082P05AtanDown ^ 2) 2 q11EdgeS000G026082P05AtanP2 q11EdgeS000G026082P05AtanP3 q11EdgeS000G026082P05AtanP2_exact hBridge19
private theorem root158SharedFracBridge_a48d7a834e6e2ed2 : q11EdgeS000G026082P05AtanP4 = N3.frac (1419383264696652282895561578208207422608003335318851541461488969324976001) (((1 * 2 ^ 280 : Nat) : Int)) := by simp only [q11EdgeS000G026082P05AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G026082P05AtanP4_exact : (q11EdgeS000G026082P05AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G026082P05AtanP4 := by
  have hBridge1 : q11EdgeS000G026082P05AtanP4 = N3.frac (1419383264696652282895561578208207422608003335318851541461488969324976001) (((1 * 2 ^ 280 : Nat) : Int)) := root158SharedFracBridge_a48d7a834e6e2ed2
  have hBridge2 : q11EdgeS000G026082P05AtanP3 = N3.frac (1300393410924678103088029203965520063741517233861049249) (((1 * 2 ^ 210 : Nat) : Int)) := root158SharedFracBridge_788f0c1befcde3f2
  have hBridge3 : q11EdgeS000G026082P05AtanDown = N3.frac (1044750193) (34359738368) := rfl
  have hInt4 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1044750193 : Int) * (1044750193 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (1091502965773537249 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS000G026082P05AtanDown * q11EdgeS000G026082P05AtanDown) = N3.frac (1091502965773537249) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G026082P05AtanDown ^ 2) = (q11EdgeS000G026082P05AtanDown * q11EdgeS000G026082P05AtanDown) := pow_two q11EdgeS000G026082P05AtanDown
  have hBridge10 : (q11EdgeS000G026082P05AtanDown ^ 2) = N3.frac (1091502965773537249) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1300393410924678103088029203965520063741517233861049249 : Int) * (1091502965773537249 : Int) * (((1 * 2 ^ 280 : Nat) : Int) : Int) = (1419383264696652282895561578208207422608003335318851541461488969324976001 : Int) * ((1 * 2 ^ 210 : Nat) : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G026082P05AtanP3 * (q11EdgeS000G026082P05AtanDown ^ 2)) = N3.frac (1419383264696652282895561578208207422608003335318851541461488969324976001) (((1 * 2 ^ 280 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1419383264696652282895561578208207422608003335318851541461488969324976001 : Int) * ((1 * 2 ^ 280 : Nat) : Int) = (1419383264696652282895561578208207422608003335318851541461488969324976001 : Int) * ((1 * 2 ^ 280 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G026082P05AtanP3 * (q11EdgeS000G026082P05AtanDown ^ 2)) = q11EdgeS000G026082P05AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G026082P05AtanDown ^ 2) 3 q11EdgeS000G026082P05AtanP3 q11EdgeS000G026082P05AtanP4 q11EdgeS000G026082P05AtanP3_exact hBridge19
private theorem root158SharedFracBridge_719c8b7e863f2b43 : q11EdgeS000G026082P05AtanP5 = N3.frac (1549261042985721618204611474374940246628918792135990983285404602554534970420830287804561249) (((1 * 2 ^ 350 : Nat) : Int)) := by simp only [q11EdgeS000G026082P05AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G026082P05AtanP5_exact : (q11EdgeS000G026082P05AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G026082P05AtanP5 := by
  have hBridge1 : q11EdgeS000G026082P05AtanP5 = N3.frac (1549261042985721618204611474374940246628918792135990983285404602554534970420830287804561249) (((1 * 2 ^ 350 : Nat) : Int)) := root158SharedFracBridge_719c8b7e863f2b43
  have hBridge2 : q11EdgeS000G026082P05AtanP4 = N3.frac (1419383264696652282895561578208207422608003335318851541461488969324976001) (((1 * 2 ^ 280 : Nat) : Int)) := root158SharedFracBridge_a48d7a834e6e2ed2
  have hBridge3 : q11EdgeS000G026082P05AtanDown = N3.frac (1044750193) (34359738368) := rfl
  have hInt4 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1044750193 : Int) * (1044750193 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (1091502965773537249 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS000G026082P05AtanDown * q11EdgeS000G026082P05AtanDown) = N3.frac (1091502965773537249) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G026082P05AtanDown ^ 2) = (q11EdgeS000G026082P05AtanDown * q11EdgeS000G026082P05AtanDown) := pow_two q11EdgeS000G026082P05AtanDown
  have hBridge10 : (q11EdgeS000G026082P05AtanDown ^ 2) = N3.frac (1091502965773537249) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1419383264696652282895561578208207422608003335318851541461488969324976001 : Int) * (1091502965773537249 : Int) * (((1 * 2 ^ 350 : Nat) : Int) : Int) = (1549261042985721618204611474374940246628918792135990983285404602554534970420830287804561249 : Int) * ((1 * 2 ^ 280 : Nat) : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G026082P05AtanP4 * (q11EdgeS000G026082P05AtanDown ^ 2)) = N3.frac (1549261042985721618204611474374940246628918792135990983285404602554534970420830287804561249) (((1 * 2 ^ 350 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1549261042985721618204611474374940246628918792135990983285404602554534970420830287804561249 : Int) * ((1 * 2 ^ 350 : Nat) : Int) = (1549261042985721618204611474374940246628918792135990983285404602554534970420830287804561249 : Int) * ((1 * 2 ^ 350 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G026082P05AtanP4 * (q11EdgeS000G026082P05AtanDown ^ 2)) = q11EdgeS000G026082P05AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G026082P05AtanDown ^ 2) 4 q11EdgeS000G026082P05AtanP4 q11EdgeS000G026082P05AtanP5 q11EdgeS000G026082P05AtanP4_exact hBridge19
private theorem root158SharedFracBridge_7ab69e3e92dd2fc5 : q11EdgeS000G026082P05AtanP6 = N3.frac (1691023023176318724108977247779092279895121389277368207782561864012318352522496910394107376931821843203464001) (((1 * 2 ^ 420 : Nat) : Int)) := by simp only [q11EdgeS000G026082P05AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G026082P05AtanP6_exact : (q11EdgeS000G026082P05AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G026082P05AtanP6 := by
  have hBridge1 : q11EdgeS000G026082P05AtanP6 = N3.frac (1691023023176318724108977247779092279895121389277368207782561864012318352522496910394107376931821843203464001) (((1 * 2 ^ 420 : Nat) : Int)) := root158SharedFracBridge_7ab69e3e92dd2fc5
  have hBridge2 : q11EdgeS000G026082P05AtanP5 = N3.frac (1549261042985721618204611474374940246628918792135990983285404602554534970420830287804561249) (((1 * 2 ^ 350 : Nat) : Int)) := root158SharedFracBridge_719c8b7e863f2b43
  have hBridge3 : q11EdgeS000G026082P05AtanDown = N3.frac (1044750193) (34359738368) := rfl
  have hInt4 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1044750193 : Int) * (1044750193 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (1091502965773537249 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS000G026082P05AtanDown * q11EdgeS000G026082P05AtanDown) = N3.frac (1091502965773537249) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G026082P05AtanDown ^ 2) = (q11EdgeS000G026082P05AtanDown * q11EdgeS000G026082P05AtanDown) := pow_two q11EdgeS000G026082P05AtanDown
  have hBridge10 : (q11EdgeS000G026082P05AtanDown ^ 2) = N3.frac (1091502965773537249) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 420 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 420 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1549261042985721618204611474374940246628918792135990983285404602554534970420830287804561249 : Int) * (1091502965773537249 : Int) * (((1 * 2 ^ 420 : Nat) : Int) : Int) = (1691023023176318724108977247779092279895121389277368207782561864012318352522496910394107376931821843203464001 : Int) * ((1 * 2 ^ 350 : Nat) : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G026082P05AtanP5 * (q11EdgeS000G026082P05AtanDown ^ 2)) = N3.frac (1691023023176318724108977247779092279895121389277368207782561864012318352522496910394107376931821843203464001) (((1 * 2 ^ 420 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 420 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 420 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 420 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 420 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1691023023176318724108977247779092279895121389277368207782561864012318352522496910394107376931821843203464001 : Int) * ((1 * 2 ^ 420 : Nat) : Int) = (1691023023176318724108977247779092279895121389277368207782561864012318352522496910394107376931821843203464001 : Int) * ((1 * 2 ^ 420 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G026082P05AtanP5 * (q11EdgeS000G026082P05AtanDown ^ 2)) = q11EdgeS000G026082P05AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G026082P05AtanDown ^ 2) 5 q11EdgeS000G026082P05AtanP5 q11EdgeS000G026082P05AtanP6 q11EdgeS000G026082P05AtanP5_exact hBridge19
def q11EdgeS000G026082P05AtanSeries : QI := ⟨((127386511055708893286053885169518220360395861177113244771631176142084801718760917825480806525306156918171340933023758522857504289452349492807 : Rat) / (45045 * 2 ^ 455)), ((127386511059520383360909156576139369614932499514977488638321010197044751216299642333926354848116172200110935133404461235904955808289880764857 : Rat) / (45045 * 2 ^ 455))⟩
def q11EdgeS000G026082P05AtanShifted : QI := ⟨((127386511055708893286053885169518220360395861177113244771631176142084801718760917825480806525306156918171340933023758522857504289452349492807 : Rat) / (45045 * 2 ^ 455)), ((127386511059520383360909156576139369614932499514977488638321010197044751216299642333926354848116172200110935133404461235904955808289880764857 : Rat) / (45045 * 2 ^ 455))⟩
def q11EdgeS000G026082P05AtanPositive : QI := ⟨((123128349627888340191940937172713397493016819613930766188964178617229116639994619169279483359006062338723359432316288664072236032596410191046529549904911851 : Rat) / (859165191650390625 * 2 ^ 455)), ((123128349627961038596173137025115022958043770155059038226215919837969291970991738103197184359829532289092730670322835634284897052908152166114818015851700757 : Rat) / (859165191650390625 * 2 ^ 455))⟩
def q11EdgeS000G026082P05AtanValue : QI := ⟨((846843558677 : Rat) / 549755813888), ((423421779339 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_fc9b0364c7c37a24 : q11EdgeS000G026082P05AtanSeries.lo = N3.frac (127386511055708893286053885169518220360395861177113244771631176142084801718760917825480806525306156918171340933023758522857504289452349492807) (((45045 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS000G026082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b491a35105eecc7e : q11EdgeS000G026082P05AtanSeries.hi = N3.frac (127386511059520383360909156576139369614932499514977488638321010197044751216299642333926354848116172200110935133404461235904955808289880764857) (((45045 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS000G026082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G026082P05AtanSeries_exact : atser q11EdgeS000G026082P05AtanRatio = q11EdgeS000G026082P05AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G026082P05AtanRatio q11EdgeS000G026082P05AtanDown q11EdgeS000G026082P05AtanUp q11EdgeS000G026082P05AtanH0 q11EdgeS000G026082P05AtanP6 q11EdgeS000G026082P05AtanSeries
    q11EdgeS000G026082P05AtanDown_exact q11EdgeS000G026082P05AtanUp_exact q11EdgeS000G026082P05AtanH0_exact q11EdgeS000G026082P05AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G026082P05AtanDown = N3.frac (1044750193) (34359738368) := rfl
  have hBridge5 : q11EdgeS000G026082P05AtanUp = N3.frac (33432006177) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G026082P05AtanH0 = N3.frac (7944524966749238974339590575708086885117841568208633680816175973609556752691787822450008493179197777930328997) (((3465 * 2 ^ 350 : Nat) : Int)) := root158SharedFracBridge_ed25895783c3b3cc
  have hBridge7 : q11EdgeS000G026082P05AtanP6 = N3.frac (1691023023176318724108977247779092279895121389277368207782561864012318352522496910394107376931821843203464001) (((1 * 2 ^ 420 : Nat) : Int)) := root158SharedFracBridge_7ab69e3e92dd2fc5
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (34359738368 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34359738367 rfl
  have hInt10 : (0 : Int) * 34359738368 ≤ (1044750193 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1044750193 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G026082P05AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 385 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 385 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (1044750193 : Int) * (7944524966749238974339590575708086885117841568208633680816175973609556752691787822450008493179197777930328997 : Int) * (((3465 * 2 ^ 385 : Nat) : Int) : Int) = (8300043992304586001044409301512004884887633806129392702299000245950547324019198597019696106100606062077882360169246421 : Int) * 34359738368 * ((3465 * 2 ^ 350 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G026082P05AtanDown * q11EdgeS000G026082P05AtanH0) = N3.frac (8300043992304586001044409301512004884887633806129392702299000245950547324019198597019696106100606062077882360169246421) (((3465 * 2 ^ 385 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 420 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 420 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (1044750193 : Int) * (1691023023176318724108977247779092279895121389277368207782561864012318352522496910394107376931821843203464001 : Int) * (((1 * 2 ^ 455 : Nat) : Int) : Int) = (1766696629830902460042367732649815480785238091205958565612895609461309353175320683976147388112244618528434753313302193 : Int) * 34359738368 * ((1 * 2 ^ 420 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G026082P05AtanDown * q11EdgeS000G026082P05AtanP6) = N3.frac (1766696629830902460042367732649815480785238091205958565612895609461309353175320683976147388112244618528434753313302193) (((1 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1766696629830902460042367732649815480785238091205958565612895609461309353175320683976147388112244618528434753313302193 : Int) * 1 * (((13 * 2 ^ 455 : Nat) : Int) : Int) = (1766696629830902460042367732649815480785238091205958565612895609461309353175320683976147388112244618528434753313302193 : Int) * ((1 * 2 ^ 455 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G026082P05AtanDown * q11EdgeS000G026082P05AtanP6) / (13 : Rat)) = N3.frac (1766696629830902460042367732649815480785238091205958565612895609461309353175320683976147388112244618528434753313302193) (((13 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 385 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 385 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((8300043992304586001044409301512004884887633806129392702299000245950547324019198597019696106100606062077882360169246421 : Int) * ((13 * 2 ^ 455 : Nat) : Int) - (1766696629830902460042367732649815480785238091205958565612895609461309353175320683976147388112244618528434753313302193 : Int) * ((3465 * 2 ^ 385 : Nat) : Int)) * (((45045 * 2 ^ 455 : Nat) : Int) : Int) = (127386511055708893286053885169518220360395861177113244771631176142084801718760917825480806525306156918171340933023758522857504289452349492807 : Int) * ((3465 * 2 ^ 385 : Nat) : Int) * ((13 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G026082P05AtanDown * q11EdgeS000G026082P05AtanH0) - ((q11EdgeS000G026082P05AtanDown * q11EdgeS000G026082P05AtanP6) / (13 : Rat))) = N3.frac (127386511055708893286053885169518220360395861177113244771631176142084801718760917825480806525306156918171340933023758522857504289452349492807) (((45045 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 385 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 385 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((8300043992304586001044409301512004884887633806129392702299000245950547324019198597019696106100606062077882360169246421 : Int) * ((13 * 2 ^ 455 : Nat) : Int) + (1766696629830902460042367732649815480785238091205958565612895609461309353175320683976147388112244618528434753313302193 : Int) * ((3465 * 2 ^ 385 : Nat) : Int)) * (((45045 * 2 ^ 455 : Nat) : Int) : Int) = (127386511055708893298297092814246374408489469564376466053472876114142094578458284399047680342811129258126042332641613729259557129913533690297 : Int) * ((3465 * 2 ^ 385 : Nat) : Int) * ((13 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G026082P05AtanDown * q11EdgeS000G026082P05AtanH0) + ((q11EdgeS000G026082P05AtanDown * q11EdgeS000G026082P05AtanP6) / (13 : Rat))) = N3.frac (127386511055708893298297092814246374408489469564376466053472876114142094578458284399047680342811129258126042332641613729259557129913533690297) (((45045 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((33432006177 : Int) * 34359738368 - (1044750193 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 34359738368 := rfl
  have hBridge43 : (q11EdgeS000G026082P05AtanUp - q11EdgeS000G026082P05AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((127386511055708893298297092814246374408489469564376466053472876114142094578458284399047680342811129258126042332641613729259557129913533690297 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 455 : Nat) : Int)) * (((45045 * 2 ^ 455 : Nat) : Int) : Int) = (127386511059520383360909156576139369614932499514977488638321010197044751216299642333926354848116172200110935133404461235904955808289880764857 : Int) * ((45045 * 2 ^ 455 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G026082P05AtanDown * q11EdgeS000G026082P05AtanH0) + ((q11EdgeS000G026082P05AtanDown * q11EdgeS000G026082P05AtanP6) / (13 : Rat))) + (q11EdgeS000G026082P05AtanUp - q11EdgeS000G026082P05AtanDown)) = N3.frac (127386511059520383360909156576139369614932499514977488638321010197044751216299642333926354848116172200110935133404461235904955808289880764857) (((45045 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G026082P05AtanSeries.lo = N3.frac (127386511055708893286053885169518220360395861177113244771631176142084801718760917825480806525306156918171340933023758522857504289452349492807) (((45045 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_fc9b0364c7c37a24
  have hBridge52 : q11EdgeS000G026082P05AtanSeries.hi = N3.frac (127386511059520383360909156576139369614932499514977488638321010197044751216299642333926354848116172200110935133404461235904955808289880764857) (((45045 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_b491a35105eecc7e
  have hInt53 : (((45045 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (127386511055708893286053885169518220360395861177113244771631176142084801718760917825480806525306156918171340933023758522857504289452349492807 : Int) * ((45045 * 2 ^ 455 : Nat) : Int) = (127386511055708893286053885169518220360395861177113244771631176142084801718760917825480806525306156918171340933023758522857504289452349492807 : Int) * ((45045 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G026082P05AtanDown * q11EdgeS000G026082P05AtanH0) - ((q11EdgeS000G026082P05AtanDown * q11EdgeS000G026082P05AtanP6) / (13 : Rat))) = q11EdgeS000G026082P05AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (127386511059520383360909156576139369614932499514977488638321010197044751216299642333926354848116172200110935133404461235904955808289880764857 : Int) * ((45045 * 2 ^ 455 : Nat) : Int) = (127386511059520383360909156576139369614932499514977488638321010197044751216299642333926354848116172200110935133404461235904955808289880764857 : Int) * ((45045 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G026082P05AtanDown * q11EdgeS000G026082P05AtanH0) + ((q11EdgeS000G026082P05AtanDown * q11EdgeS000G026082P05AtanP6) / (13 : Rat))) + (q11EdgeS000G026082P05AtanUp - q11EdgeS000G026082P05AtanDown)) = q11EdgeS000G026082P05AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_e70d96d72507f44d : q11EdgeS000G026082P05AtanShifted.lo = N3.frac (127386511055708893286053885169518220360395861177113244771631176142084801718760917825480806525306156918171340933023758522857504289452349492807) (((45045 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS000G026082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_21ad260d64beb7b4 : q11EdgeS000G026082P05AtanShifted.hi = N3.frac (127386511059520383360909156576139369614932499514977488638321010197044751216299642333926354848116172200110935133404461235904955808289880764857) (((45045 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS000G026082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G026082P05AtanShifted_exact : atanS q11EdgeS000G026082P05AtanReduced = q11EdgeS000G026082P05AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G026082P05AtanReduced q11EdgeS000G026082P05AtanRatio q11EdgeS000G026082P05AtanIndex q11EdgeS000G026082P05AtanSeries q11EdgeS000G026082P05AtanShifted
    q11EdgeS000G026082P05AtanIndex_exact q11EdgeS000G026082P05AtanRatio_exact q11EdgeS000G026082P05AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G026082P05AtanSeries.lo = N3.frac (127386511055708893286053885169518220360395861177113244771631176142084801718760917825480806525306156918171340933023758522857504289452349492807) (((45045 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_fc9b0364c7c37a24
  have hBridge5 : q11EdgeS000G026082P05AtanSeries.hi = N3.frac (127386511059520383360909156576139369614932499514977488638321010197044751216299642333926354848116172200110935133404461235904955808289880764857) (((45045 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_b491a35105eecc7e
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 455 : Nat) : Int) + (127386511055708893286053885169518220360395861177113244771631176142084801718760917825480806525306156918171340933023758522857504289452349492807 : Int) * 1) * (((45045 * 2 ^ 455 : Nat) : Int) : Int) = (127386511055708893286053885169518220360395861177113244771631176142084801718760917825480806525306156918171340933023758522857504289452349492807 : Int) * 1 * ((45045 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G026082P05AtanSeries.lo) = N3.frac (127386511055708893286053885169518220360395861177113244771631176142084801718760917825480806525306156918171340933023758522857504289452349492807) (((45045 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 455 : Nat) : Int) + (127386511059520383360909156576139369614932499514977488638321010197044751216299642333926354848116172200110935133404461235904955808289880764857 : Int) * 1) * (((45045 * 2 ^ 455 : Nat) : Int) : Int) = (127386511059520383360909156576139369614932499514977488638321010197044751216299642333926354848116172200110935133404461235904955808289880764857 : Int) * 1 * ((45045 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G026082P05AtanSeries.hi) = N3.frac (127386511059520383360909156576139369614932499514977488638321010197044751216299642333926354848116172200110935133404461235904955808289880764857) (((45045 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G026082P05AtanShifted.lo = N3.frac (127386511055708893286053885169518220360395861177113244771631176142084801718760917825480806525306156918171340933023758522857504289452349492807) (((45045 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_e70d96d72507f44d
  have hBridge17 : q11EdgeS000G026082P05AtanShifted.hi = N3.frac (127386511059520383360909156576139369614932499514977488638321010197044751216299642333926354848116172200110935133404461235904955808289880764857) (((45045 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_21ad260d64beb7b4
  have hInt18 : (((45045 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (127386511055708893286053885169518220360395861177113244771631176142084801718760917825480806525306156918171340933023758522857504289452349492807 : Int) * ((45045 * 2 ^ 455 : Nat) : Int) = (127386511055708893286053885169518220360395861177113244771631176142084801718760917825480806525306156918171340933023758522857504289452349492807 : Int) * ((45045 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G026082P05AtanSeries.lo) = q11EdgeS000G026082P05AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (127386511059520383360909156576139369614932499514977488638321010197044751216299642333926354848116172200110935133404461235904955808289880764857 : Int) * ((45045 * 2 ^ 455 : Nat) : Int) = (127386511059520383360909156576139369614932499514977488638321010197044751216299642333926354848116172200110935133404461235904955808289880764857 : Int) * ((45045 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G026082P05AtanSeries.hi) = q11EdgeS000G026082P05AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G026082P05AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_b6da9f7525922080 : q11EdgeS000G026082P05AtanPositive.lo = N3.frac (123128349627888340191940937172713397493016819613930766188964178617229116639994619169279483359006062338723359432316288664072236032596410191046529549904911851) (((859165191650390625 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS000G026082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8dbcef017863c359 : q11EdgeS000G026082P05AtanPositive.hi = N3.frac (123128349627961038596173137025115022958043770155059038226215919837969291970991738103197184359829532289092730670322835634284897052908152166114818015851700757) (((859165191650390625 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS000G026082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G026082P05AtanPositive_exact : atanP q11EdgeS000G026082P05AtanMagnitude = q11EdgeS000G026082P05AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G026082P05AtanMagnitude q11EdgeS000G026082P05AtanReduced q11EdgeS000G026082P05AtanShifted q11EdgeS000G026082P05AtanPositive
    q11EdgeS000G026082P05AtanReduced_exact q11EdgeS000G026082P05AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G026082P05AtanMagnitude = N3.frac (153097635720525721997) (4655122305000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (4655122305000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4655122304999999999 rfl
  have hInt7 : (1 : Int) * 4655122305000000000 < (153097635720525721997 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 148442513415525721996 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G026082P05AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G026082P05AtanShifted.lo = N3.frac (127386511055708893286053885169518220360395861177113244771631176142084801718760917825480806525306156918171340933023758522857504289452349492807) (((45045 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_e70d96d72507f44d
  have hBridge24 : q11EdgeS000G026082P05AtanShifted.hi = N3.frac (127386511059520383360909156576139369614932499514977488638321010197044751216299642333926354848116172200110935133404461235904955808289880764857) (((45045 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_21ad260d64beb7b4
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 455 : Nat) : Int) - (127386511059520383360909156576139369614932499514977488638321010197044751216299642333926354848116172200110935133404461235904955808289880764857 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 455 : Nat) : Int) : Int) = (123128349627888340191940937172713397493016819613930766188964178617229116639994619169279483359006062338723359432316288664072236032596410191046529549904911851 : Int) * 100000000000000000000 * ((45045 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G026082P05AtanShifted.hi) = N3.frac (123128349627888340191940937172713397493016819613930766188964178617229116639994619169279483359006062338723359432316288664072236032596410191046529549904911851) (((859165191650390625 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 455 : Nat) : Int) - (127386511055708893286053885169518220360395861177113244771631176142084801718760917825480806525306156918171340933023758522857504289452349492807 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 455 : Nat) : Int) : Int) = (123128349627961038596173137025115022958043770155059038226215919837969291970991738103197184359829532289092730670322835634284897052908152166114818015851700757 : Int) * 200000000000000000000 * ((45045 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G026082P05AtanShifted.lo) = N3.frac (123128349627961038596173137025115022958043770155059038226215919837969291970991738103197184359829532289092730670322835634284897052908152166114818015851700757) (((859165191650390625 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G026082P05AtanPositive.lo = N3.frac (123128349627888340191940937172713397493016819613930766188964178617229116639994619169279483359006062338723359432316288664072236032596410191046529549904911851) (((859165191650390625 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_b6da9f7525922080
  have hBridge46 : q11EdgeS000G026082P05AtanPositive.hi = N3.frac (123128349627961038596173137025115022958043770155059038226215919837969291970991738103197184359829532289092730670322835634284897052908152166114818015851700757) (((859165191650390625 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_8dbcef017863c359
  have hInt47 : (((859165191650390625 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (123128349627888340191940937172713397493016819613930766188964178617229116639994619169279483359006062338723359432316288664072236032596410191046529549904911851 : Int) * ((859165191650390625 * 2 ^ 455 : Nat) : Int) = (123128349627888340191940937172713397493016819613930766188964178617229116639994619169279483359006062338723359432316288664072236032596410191046529549904911851 : Int) * ((859165191650390625 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G026082P05AtanShifted.hi) = q11EdgeS000G026082P05AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (123128349627961038596173137025115022958043770155059038226215919837969291970991738103197184359829532289092730670322835634284897052908152166114818015851700757 : Int) * ((859165191650390625 * 2 ^ 455 : Nat) : Int) = (123128349627961038596173137025115022958043770155059038226215919837969291970991738103197184359829532289092730670322835634284897052908152166114818015851700757 : Int) * ((859165191650390625 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G026082P05AtanShifted.lo) = q11EdgeS000G026082P05AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G026082P05AtanValue_exact : atanI q11EdgeS000G026082P05AtanArgument = q11EdgeS000G026082P05AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G026082P05AtanArgument q11EdgeS000G026082P05AtanMagnitude q11EdgeS000G026082P05AtanPositive q11EdgeS000G026082P05AtanValue
    q11EdgeS000G026082P05AtanMagnitude_exact q11EdgeS000G026082P05AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G026082P05AtanArgument = N3.frac (153097635720525721997) (4655122305000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (4655122305000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4655122304999999999 rfl
  have hInt7 : (0 : Int) * 4655122305000000000 ≤ (153097635720525721997 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 153097635720525721997 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G026082P05AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G026082P05AtanPositive.lo = N3.frac (123128349627888340191940937172713397493016819613930766188964178617229116639994619169279483359006062338723359432316288664072236032596410191046529549904911851) (((859165191650390625 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_b6da9f7525922080
  have hBridge10 : q11EdgeS000G026082P05AtanPositive.hi = N3.frac (123128349627961038596173137025115022958043770155059038226215919837969291970991738103197184359829532289092730670322835634284897052908152166114818015851700757) (((859165191650390625 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_8dbcef017863c359
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 455) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1693687117354 : Int) * ((859165191650390625 * 2 ^ 455 : Nat) : Int) ≤ (123128349627888340191940937172713397493016819613930766188964178617229116639994619169279483359006062338723359432316288664072236032596410191046529549904911851 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 37517331840964680699255709980673089025181202637361511462314161930202521456240571880948249997598969961488609204634620424950649142122401571634255310803173376 rfl
  have hInt13 : (123128349627888340191940937172713397493016819613930766188964178617229116639994619169279483359006062338723359432316288664072236032596410191046529549904911851 : Int) * 1099511627776 < ((1693687117354 : Int)+1) * ((859165191650390625 * 2 ^ 455 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 42415408236905466724558476851151042444447154521232829419960559803420273302226248080546564161096049107565462537929490866592481058954129628365744689196826623 rfl
  have hBridge14 : (rdn q11EdgeS000G026082P05AtanPositive.lo) = N3.frac (1693687117354) 1099511627776 := root129_rdn_cert (1693687117354 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 455) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1693687117356 : Int)-1) * ((859165191650390625 * 2 ^ 455 : Nat) : Int) < (123128349627961038596173137025115022958043770155059038226215919837969291970991738103197184359829532289092730670322835634284897052908152166114818015851700757 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 37517332537158240462899681108924306740943268771572869686386949940861554895894956154531197394153253246649314025594412460875936914484930323114070347121426431 rfl
  have hInt17 : (123128349627961038596173137025115022958043770155059038226215919837969291970991738103197184359829532289092730670322835634284897052908152166114818015851700757 : Int) * 1099511627776 ≤ (1693687117356 : Int) * ((859165191650390625 * 2 ^ 455 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 42415407540711906960914505722899824728685088387021471195887771792761239862571863806963616764541765822404757716969698830667193286591600876885929652878573568 rfl
  have hBridge18 : (rup q11EdgeS000G026082P05AtanPositive.hi) = N3.frac (1693687117356) 1099511627776 := root129_rup_cert (1693687117356 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G026082P05AtanValue.lo = N3.frac (846843558677) (549755813888) := rfl
  have hBridge20 : q11EdgeS000G026082P05AtanValue.hi = N3.frac (423421779339) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1693687117354 : Int) * 549755813888 = (846843558677 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G026082P05AtanPositive.lo) = q11EdgeS000G026082P05AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1693687117356 : Int) * 274877906944 = (423421779339 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G026082P05AtanPositive.hi) = q11EdgeS000G026082P05AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G026082P05 : EV := ⟨⟨((-443547983067 : Rat) / 549755813888), ((-887095966131 : Rat) / 1099511627776)⟩, ⟨((936684039785 : Rat) / 2199023255552), ((936684039787 : Rat) / 2199023255552)⟩, ⟨((846843558677 : Rat) / 549755813888), ((423421779339 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS000G026082P05AtU_exact : edge q11EdgeS000G026082P05U q11EdgeS000G026082Y = q11EdgeS000G026082P05 := by
  refine q11Edge082_exact q11EdgeS000G026082P05U q11EdgeS000G026082Y q11EdgeS000G026082P05LogArgument q11EdgeS000G026082P05AtanArgument q11EdgeS000G026082P05LogValue q11EdgeS000G026082P05AtanValue q11EdgeS000G026082P05
    q11EdgeS000G026082P05LogArgument_exact q11EdgeS000G026082P05AtanArgument_exact q11EdgeS000G026082P05LogValue_exact q11EdgeS000G026082P05AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G026082P05U = N3.frac (153097635720525721997) (100041322941352202500) := rfl
  have hBridge5 : q11EdgeS000G026082Y = N3.frac (1862048922000000) (40016529176540881) := rfl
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
  have hInt17 : 0 < (100041322941352202500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 100041322941352202499 rfl
  have hInt18 : (0 : Int) * 100041322941352202500 ≤ (153097635720525721997 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 153097635720525721997 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G026082P05U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (40016529176540881 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40016529176540880 rfl
  have hInt22 : (0 : Int) * 40016529176540881 ≤ (1862048922000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1862048922000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G026082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G026082P05LogValue.lo = N3.frac (936684039785) (1099511627776) := rfl
  have hBridge25 : q11EdgeS000G026082P05LogValue.hi = N3.frac (936684039787) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (936684039785 : Int) * (2199023255552 : Int) = (936684039785 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G026082P05LogValue.lo) = N3.frac (936684039785) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (936684039787 : Int) * (2199023255552 : Int) = (936684039787 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G026082P05LogValue.hi) = N3.frac (936684039787) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G026082P05AtanValue.lo = N3.frac (846843558677) (549755813888) := rfl
  have hBridge37 : q11EdgeS000G026082P05AtanValue.hi = N3.frac (423421779339) (274877906944) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((936684039785 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1262339215767 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G026082P05LogValue.lo) - (1 : Rat)) = N3.frac (-1262339215767) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (100041322941352202500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (219993195664221304706595553280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (153097635720525721997 : Int) * (-1262339215767 : Int) * (219993195664221304706595553280000 : Int) = (-193261149411230285890644441126699 : Int) * 100041322941352202500 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS000G026082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G026082P05LogValue.lo) - (1 : Rat))) = N3.frac (-193261149411230285890644441126699) (219993195664221304706595553280000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (40016529176540881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (10109981418392523194236928 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (1862048922000000 : Int) * (846843558677 : Int) * (10109981418392523194236928 : Int) = (724661826993176285015625 : Int) * 40016529176540881 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS000G026082Y * q11EdgeS000G026082P05AtanValue.lo) = N3.frac (724661826993176285015625) (10109981418392523194236928) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (219993195664221304706595553280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (10109981418392523194236928 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (219993195664221304706595553280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-193261149411230285890644441126699 : Int) * 10109981418392523194236928 + (724661826993176285015625 : Int) * 219993195664221304706595553280000) * (219993195664221304706595553280000 : Int) = (-177492508055858769928704441126699 : Int) * 219993195664221304706595553280000 * 10109981418392523194236928 := rfl
  have hBridge57 : ((q11EdgeS000G026082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G026082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS000G026082Y * q11EdgeS000G026082P05AtanValue.lo)) = N3.frac (-177492508055858769928704441126699) (219993195664221304706595553280000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((936684039787 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1262339215765 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G026082P05LogValue.hi) - (1 : Rat)) = N3.frac (-1262339215765) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (100041322941352202500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (43998639132844260941319110656000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (153097635720525721997 : Int) * (-1262339215765 : Int) * (43998639132844260941319110656000 : Int) = (-38652229882184818123840677936541 : Int) * 100041322941352202500 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS000G026082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G026082P05LogValue.hi) - (1 : Rat))) = N3.frac (-38652229882184818123840677936541) (43998639132844260941319110656000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (40016529176540881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (85934842056336447151013888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (1862048922000000 : Int) * (423421779339 : Int) * (85934842056336447151013888 : Int) = (6159625529449272051234375 : Int) * 40016529176540881 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS000G026082Y * q11EdgeS000G026082P05AtanValue.hi) = N3.frac (6159625529449272051234375) (85934842056336447151013888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (43998639132844260941319110656000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (85934842056336447151013888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (43998639132844260941319110656000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-38652229882184818123840677936541 : Int) * 85934842056336447151013888 + (6159625529449272051234375 : Int) * 43998639132844260941319110656000) * (43998639132844260941319110656000 : Int) = (-35498501611106790833608677936541 : Int) * 43998639132844260941319110656000 * 85934842056336447151013888 := rfl
  have hBridge77 : ((q11EdgeS000G026082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G026082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS000G026082Y * q11EdgeS000G026082P05AtanValue.hi)) = N3.frac (-35498501611106790833608677936541) (43998639132844260941319110656000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (219993195664221304706595553280000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-887095966134 : Int) * 219993195664221304706595553280000 ≤ (-177492508055858769928704441126699 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 116428897608484208892695675928576 rfl
  have hInt80 : (-177492508055858769928704441126699 : Int) * 1099511627776 < ((-887095966134 : Int)+1) * 219993195664221304706595553280000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 103564298055737095813899877351423 rfl
  have hBridge81 : (rdn ((q11EdgeS000G026082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G026082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS000G026082Y * q11EdgeS000G026082P05AtanValue.lo))) = N3.frac (-887095966134) 1099511627776 := root129_rdn_cert (-887095966134 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (43998639132844260941319110656000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-887095966131 : Int)-1) * 43998639132844260941319110656000 < (-35498501611106790833608677936541 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6716242402354779693804561629183 rfl
  have hInt84 : (-35498501611106790833608677936541 : Int) * 1099511627776 ≤ (-887095966131 : Int) * 43998639132844260941319110656000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 37282396730489481247514549026816 rfl
  have hBridge85 : (rup ((q11EdgeS000G026082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G026082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS000G026082Y * q11EdgeS000G026082P05AtanValue.hi))) = N3.frac (-887095966131) 1099511627776 := root129_rup_cert (-887095966131 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G026082P05.g.lo = N3.frac (-443547983067) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-887095966134 : Int) * 549755813888 = (-443547983067 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G026082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G026082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS000G026082Y * q11EdgeS000G026082P05AtanValue.lo))) = q11EdgeS000G026082P05.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G026082P05.g.hi = N3.frac (-887095966131) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-887095966131 : Int) * 1099511627776 = (-887095966131 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G026082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G026082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS000G026082Y * q11EdgeS000G026082P05AtanValue.hi))) = q11EdgeS000G026082P05.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G026082P05.l.lo = N3.frac (936684039785) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (936684039785 : Int) * 2199023255552 = (936684039785 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G026082P05LogValue.lo) = q11EdgeS000G026082P05.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G026082P05.l.hi = N3.frac (936684039787) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (936684039787 : Int) * 2199023255552 = (936684039787 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G026082P05LogValue.hi) = q11EdgeS000G026082P05.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G026082P05.a.lo = N3.frac (846843558677) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (846843558677 : Int) * 549755813888 = (846843558677 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS000G026082P05AtanValue.lo = q11EdgeS000G026082P05.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G026082P05.a.hi = N3.frac (423421779339) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (423421779339 : Int) * 274877906944 = (423421779339 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS000G026082P05AtanValue.hi = q11EdgeS000G026082P05.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G026082P05_exact : edge (q11EdgeS000G026082X - pinnedEdge 5) q11EdgeS000G026082Y = q11EdgeS000G026082P05 := by
  rw [q11EdgeS000G026082P05U_exact]
  exact q11EdgeS000G026082P05AtU_exact

end Li2Lean.P0.Q11Data
end
