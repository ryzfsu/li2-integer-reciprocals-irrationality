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
def q11EdgeS000G026082P01U : Rat := ((203118297191201823247 : Rat) / 100041322941352202500)
def q11EdgeS000G026082P01LogArgument : Rat := ((41278712817527894992034437930977029623009 : Rat) / 10008266295855922497567379151601006250000)
def q11EdgeS000G026082P01AtanArgument : Rat := ((203118297191201823247 : Rat) / 4655122305000000000)
theorem q11EdgeS000G026082P01U_exact : q11EdgeS000G026082X - pinnedEdge 1 = q11EdgeS000G026082P01U := by
  have hBridge1 : q11EdgeS000G026082X = N3.frac (481267586588417798369) (200082645882704405000) := rfl
  have hBridge2 : pinnedEdge 1 = N3.frac (12) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200082645882704405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (100041322941352202500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((481267586588417798369 : Int) * 32 - (12 : Int) * 200082645882704405000) * (100041322941352202500 : Int) = (203118297191201823247 : Int) * 200082645882704405000 * 32 := rfl
  have hBridge7 : (q11EdgeS000G026082X - pinnedEdge 1) = N3.frac (203118297191201823247) (100041322941352202500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G026082P01U = N3.frac (203118297191201823247) (100041322941352202500) := rfl
  have hInt9 : (100041322941352202500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (100041322941352202500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (203118297191201823247 : Int) * 100041322941352202500 = (203118297191201823247 : Int) * 100041322941352202500 := rfl
  have hBridge12 : (q11EdgeS000G026082X - pinnedEdge 1) = q11EdgeS000G026082P01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G026082P01LogArgument_exact : q11EdgeS000G026082P01U ^ 2 + q11EdgeS000G026082Y ^ 2 = q11EdgeS000G026082P01LogArgument := by
  have hBridge1 : q11EdgeS000G026082P01U = N3.frac (203118297191201823247) (100041322941352202500) := rfl
  have hInt2 : (100041322941352202500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (100041322941352202500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (10008266295855922497567379151601006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (203118297191201823247 : Int) * (203118297191201823247 : Int) * (10008266295855922497567379151601006250000 : Int) = (41257042653853386479009437930977029623009 : Int) * 100041322941352202500 * 100041322941352202500 := rfl
  have hBridge6 : (q11EdgeS000G026082P01U * q11EdgeS000G026082P01U) = N3.frac (41257042653853386479009437930977029623009) (10008266295855922497567379151601006250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G026082P01U ^ 2) = (q11EdgeS000G026082P01U * q11EdgeS000G026082P01U) := pow_two q11EdgeS000G026082P01U
  have hBridge8 : (q11EdgeS000G026082P01U ^ 2) = N3.frac (41257042653853386479009437930977029623009) (10008266295855922497567379151601006250000) := hBridge7.trans hBridge6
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
  have hInt20 : ((41257042653853386479009437930977029623009 : Int) * 1601322607336947599610780664256161 + (3467226187921362084000000000000 : Int) * 10008266295855922497567379151601006250000) * (10008266295855922497567379151601006250000 : Int) = (41278712817527894992034437930977029623009 : Int) * 10008266295855922497567379151601006250000 * 1601322607336947599610780664256161 := rfl
  have hBridge21 : ((q11EdgeS000G026082P01U ^ 2) + (q11EdgeS000G026082Y ^ 2)) = N3.frac (41278712817527894992034437930977029623009) (10008266295855922497567379151601006250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G026082P01LogArgument = N3.frac (41278712817527894992034437930977029623009) (10008266295855922497567379151601006250000) := rfl
  have hInt23 : (10008266295855922497567379151601006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (10008266295855922497567379151601006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (41278712817527894992034437930977029623009 : Int) * 10008266295855922497567379151601006250000 = (41278712817527894992034437930977029623009 : Int) * 10008266295855922497567379151601006250000 := rfl
  have hBridge26 : ((q11EdgeS000G026082P01U ^ 2) + (q11EdgeS000G026082Y ^ 2)) = q11EdgeS000G026082P01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G026082P01AtanArgument_exact : q11EdgeS000G026082P01U / q11EdgeS000G026082Y = q11EdgeS000G026082P01AtanArgument := by
  have hBridge1 : q11EdgeS000G026082P01U = N3.frac (203118297191201823247) (100041322941352202500) := rfl
  have hBridge2 : q11EdgeS000G026082Y = N3.frac (1862048922000000) (40016529176540881) := rfl
  have hInt3 : (100041322941352202500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (40016529176540881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4655122305000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1862048922000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (203118297191201823247 : Int) * 40016529176540881 * (4655122305000000000 : Int) = (203118297191201823247 : Int) * 100041322941352202500 * (1862048922000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G026082P01U / q11EdgeS000G026082Y) = N3.frac (203118297191201823247) (4655122305000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G026082P01AtanArgument = N3.frac (203118297191201823247) (4655122305000000000) := rfl
  have hInt10 : (4655122305000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (4655122305000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (203118297191201823247 : Int) * 4655122305000000000 = (203118297191201823247 : Int) * 4655122305000000000 := rfl
  have hBridge13 : (q11EdgeS000G026082P01U / q11EdgeS000G026082Y) = q11EdgeS000G026082P01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G026082P01LogK : Int := 2
def q11EdgeS000G026082P01LogDown : Rat := ((1133723448717 : Rat) / 1099511627776)
def q11EdgeS000G026082P01LogUp : Rat := ((566861724359 : Rat) / 549755813888)
def q11EdgeS000G026082P01LogY : Rat := ((34211820941 : Rat) / 2233235076493)
theorem q11EdgeS000G026082P01LogK_exact : logRed q11EdgeS000G026082P01LogArgument = q11EdgeS000G026082P01LogK := by
  have hBridge1 : q11EdgeS000G026082P01LogArgument = N3.frac (41278712817527894992034437930977029623009) (10008266295855922497567379151601006250000) := rfl
  have hInt2 : (10008266295855922497567379151601006250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-4458206009908390694518294082999292344111 : Int) * 41278712817527894992034437930977029623009 + (18387700738996666938976641242125642885317 : Int) * 10008266295855922497567379151601006250000 = 1 := rfl
  have hBridge4 : q11EdgeS000G026082P01LogArgument.num = (41278712817527894992034437930977029623009 : Int) ∧ q11EdgeS000G026082P01LogArgument.den = (10008266295855922497567379151601006250000 : Nat) := N3.canonical hInt2 (-4458206009908390694518294082999292344111) (18387700738996666938976641242125642885317) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 134 ≤ 41278712817527894992034437930977029623009 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (41278712817527894992034437930977029623009 : Nat) < 2 ^ (134 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 41278712817527894992034437930977029623009 = 134 := N3.log2 hInt5 hInt6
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
  have hInt21 : (41278712817527894992034437930977029623009 : Int) * 1 * (40033065183423689990269516606404025000000 : Int) = (41278712817527894992034437930977029623009 : Int) * 10008266295855922497567379151601006250000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS000G026082P01LogArgument / pow2z (2 : Int)) = N3.frac (41278712817527894992034437930977029623009) (40033065183423689990269516606404025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt41 : (41278712817527894992034437930977029623009 : Int) * 3 ≤ (4 : Int) * 40033065183423689990269516606404025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 36296122281111074984974752632685011130973 rfl
  have hBridge42 : (q11EdgeS000G026082P01LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (40033065183423689990269516606404025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40033065183423689990269516606404024999999 rfl
  have hInt45 : (2 : Int) * 40033065183423689990269516606404025000000 ≤ (41278712817527894992034437930977029623009 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 43770008085736304995564280580123038869027 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G026082P01LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (134 : Int) - 132 = 2 := rfl
  have he : (Nat.log2 q11EdgeS000G026082P01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G026082P01LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 41278712817527894992034437930977029623009 : Int) - (Nat.log2 10008266295855922497567379151601006250000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS000G026082P01LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS000G026082P01LogDown_exact : rdn (q11EdgeS000G026082P01LogArgument / pow2z q11EdgeS000G026082P01LogK) = q11EdgeS000G026082P01LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G026082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G026082P01LogK]
  have hBridge8 : pow2z q11EdgeS000G026082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G026082P01LogArgument = N3.frac (41278712817527894992034437930977029623009) (10008266295855922497567379151601006250000) := rfl
  have hInt10 : (10008266295855922497567379151601006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (40033065183423689990269516606404025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (41278712817527894992034437930977029623009 : Int) * 1 * (40033065183423689990269516606404025000000 : Int) = (41278712817527894992034437930977029623009 : Int) * 10008266295855922497567379151601006250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G026082P01LogArgument / pow2z q11EdgeS000G026082P01LogK) = N3.frac (41278712817527894992034437930977029623009) (40033065183423689990269516606404025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (40033065183423689990269516606404025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1133723448717 : Int) * 40033065183423689990269516606404025000000 ≤ (41278712817527894992034437930977029623009 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34565089812354864008917863990111288097984 rfl
  have hInt18 : (41278712817527894992034437930977029623009 : Int) * 1099511627776 < ((1133723448717 : Int)+1) * 40033065183423689990269516606404025000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5467975371068825981351652616292736902015 rfl
  have hBridge19 : (rdn (q11EdgeS000G026082P01LogArgument / pow2z q11EdgeS000G026082P01LogK)) = N3.frac (1133723448717) 1099511627776 := root129_rdn_cert (1133723448717 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G026082P01LogDown = N3.frac (1133723448717) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1133723448717 : Int) * 1099511627776 = (1133723448717 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G026082P01LogArgument / pow2z q11EdgeS000G026082P01LogK)) = q11EdgeS000G026082P01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G026082P01LogUp_exact : rup (q11EdgeS000G026082P01LogArgument / pow2z q11EdgeS000G026082P01LogK) = q11EdgeS000G026082P01LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G026082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G026082P01LogK]
  have hBridge8 : pow2z q11EdgeS000G026082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G026082P01LogArgument = N3.frac (41278712817527894992034437930977029623009) (10008266295855922497567379151601006250000) := rfl
  have hInt10 : (10008266295855922497567379151601006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (40033065183423689990269516606404025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (41278712817527894992034437930977029623009 : Int) * 1 * (40033065183423689990269516606404025000000 : Int) = (41278712817527894992034437930977029623009 : Int) * 10008266295855922497567379151601006250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G026082P01LogArgument / pow2z q11EdgeS000G026082P01LogK) = N3.frac (41278712817527894992034437930977029623009) (40033065183423689990269516606404025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (40033065183423689990269516606404025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1133723448718 : Int)-1) * 40033065183423689990269516606404025000000 < (41278712817527894992034437930977029623009 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34565089812354864008917863990111288097983 rfl
  have hInt18 : (41278712817527894992034437930977029623009 : Int) * 1099511627776 ≤ (1133723448718 : Int) * 40033065183423689990269516606404025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5467975371068825981351652616292736902016 rfl
  have hBridge19 : (rup (q11EdgeS000G026082P01LogArgument / pow2z q11EdgeS000G026082P01LogK)) = N3.frac (1133723448718) 1099511627776 := root129_rup_cert (1133723448718 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G026082P01LogUp = N3.frac (566861724359) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1133723448718 : Int) * 549755813888 = (566861724359 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G026082P01LogArgument / pow2z q11EdgeS000G026082P01LogK)) = q11EdgeS000G026082P01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G026082P01LogY_exact : logCoordinate q11EdgeS000G026082P01LogDown = q11EdgeS000G026082P01LogY := by
  have hBridge1 : q11EdgeS000G026082P01LogDown = N3.frac (1133723448717) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1133723448717 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (34211820941 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS000G026082P01LogDown - (1 : Rat)) = N3.frac (34211820941) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1133723448717 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2233235076493 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS000G026082P01LogDown + (1 : Rat)) = N3.frac (2233235076493) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2233235076493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2233235076493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (34211820941 : Int) * 1099511627776 * (2233235076493 : Int) = (34211820941 : Int) * 1099511627776 * (2233235076493 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G026082P01LogDown - (1 : Rat)) / (q11EdgeS000G026082P01LogDown + (1 : Rat))) = N3.frac (34211820941) (2233235076493) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G026082P01LogDown = ((q11EdgeS000G026082P01LogDown - (1 : Rat)) / (q11EdgeS000G026082P01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G026082P01LogDown = N3.frac (34211820941) (2233235076493) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G026082P01LogY = N3.frac (34211820941) (2233235076493) := rfl
  have hInt23 : (2233235076493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2233235076493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (34211820941 : Int) * 2233235076493 = (34211820941 : Int) * 2233235076493 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G026082P01LogDown = q11EdgeS000G026082P01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G026082P01LogH0 : Rat := ((10692558168522994105883608238969309603608272574709347605896094359518649078470954909319727513011228550492980754176509562424210892 : Rat) / 10691721658694274257815237453481618827722669110672628629694912509412324966393947320449676820969799468044014227043472891692912785)
def q11EdgeS000G026082P01LogH1 : Rat := ((714691583122432705618014801578466506511511336071005960693924453046697652080242883171237910308627860547 : Rat) / 2143772833233352877959975680155635860543241856306422124026125410878297458324187224161798866642015095465)
def q11EdgeS000G026082P01LogH2 : Rat := ((85983018302662468639164321508475344369568167311996178480883732146334775080032 : Rat) / 429843023155413317225555078758127246073610150048187296909556655910021110358785)
def q11EdgeS000G026082P01LogH3 : Rat := ((2462930955812538122056104149867994370724308752284255 : Rat) / 17237369714841725494376784574596010427916280325269893)
def q11EdgeS000G026082P01LogH4 : Rat := ((54871262013894542588098868 : Rat) / 493746551780990860556725851)
def q11EdgeS000G026082P01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G026082P01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G026082P01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G026082P01LogP1 : Rat := ((1170448692099046125481 : Rat) / 4987338906878695561179049)
def q11EdgeS000G026082P01LogP2 : Rat := ((1369950140836367680043618776676797997481361 : Rat) / 24873549372065981954367654508796551844035036544401)
def q11EdgeS000G026082P01LogP3 : Rat := ((1603456350582830590690120595633851447808336127469640403564659641 : Rat) / 124052820535472818824114019843615366832210721514628368516466567362199454649)
def q11EdgeS000G026082P01LogP4 : Rat := ((1876763388377583641433972394651561372911746198324123862581791628663052330499542412321 : Rat) / 618693458364604005183254164547081056433836033566066991060930854510331156803517236410331563244448801)
def q11EdgeS000G026082P01LogP5 : Rat := ((2196655253305916917300382880041069945259226170278432815302881638787881843239097160494766295315827206451401 : Rat) / 3085633956333123883929361458436253629934392239732360354890306640523037508338801535483312213844097970575473081397827674370249)
def q11EdgeS000G026082P01LogP6 : Rat := ((2571072268224409323572341000113957646215064856166204080815492127282610080686025776549674472041611099218677186032991156174248881 : Rat) / 15389102282806226703691996025715328298841610950546719783628189538577037630774574617821277253969386135135343309581439533903072618870884914033007713201)
theorem q11EdgeS000G026082P01LogH6_exact : hsum (q11EdgeS000G026082P01LogY ^ 2) 6 0 = q11EdgeS000G026082P01LogH6 := by
  have hBridge1 : q11EdgeS000G026082P01LogY = N3.frac (34211820941) (2233235076493) := rfl
  have hInt2 : (2233235076493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2233235076493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4987338906878695561179049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34211820941 : Int) * (34211820941 : Int) * (4987338906878695561179049 : Int) = (1170448692099046125481 : Int) * 2233235076493 * 2233235076493 := rfl
  have hBridge6 : (q11EdgeS000G026082P01LogY * q11EdgeS000G026082P01LogY) = N3.frac (1170448692099046125481) (4987338906878695561179049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G026082P01LogY ^ 2) = (q11EdgeS000G026082P01LogY * q11EdgeS000G026082P01LogY) := pow_two q11EdgeS000G026082P01LogY
  have hBridge8 : (q11EdgeS000G026082P01LogY ^ 2) = N3.frac (1170448692099046125481) (4987338906878695561179049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G026082P01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G026082P01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G026082P01LogH5_exact : hsum (q11EdgeS000G026082P01LogY ^ 2) 5 1 = q11EdgeS000G026082P01LogH5 := by
  have hBridge1 : q11EdgeS000G026082P01LogY = N3.frac (34211820941) (2233235076493) := rfl
  have hInt2 : (2233235076493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2233235076493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4987338906878695561179049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34211820941 : Int) * (34211820941 : Int) * (4987338906878695561179049 : Int) = (1170448692099046125481 : Int) * 2233235076493 * 2233235076493 := rfl
  have hBridge6 : (q11EdgeS000G026082P01LogY * q11EdgeS000G026082P01LogY) = N3.frac (1170448692099046125481) (4987338906878695561179049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G026082P01LogY ^ 2) = (q11EdgeS000G026082P01LogY * q11EdgeS000G026082P01LogY) := pow_two q11EdgeS000G026082P01LogY
  have hBridge8 : (q11EdgeS000G026082P01LogY ^ 2) = N3.frac (1170448692099046125481) (4987338906878695561179049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G026082P01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G026082P01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4987338906878695561179049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1170448692099046125481 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4987338906878695561179049 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G026082P01LogY ^ 2) * q11EdgeS000G026082P01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G026082P01LogY ^ 2) * q11EdgeS000G026082P01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G026082P01LogY ^ 2) * q11EdgeS000G026082P01LogH6)) = q11EdgeS000G026082P01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G026082P01LogY ^ 2) 5 0 q11EdgeS000G026082P01LogH6 q11EdgeS000G026082P01LogH5 q11EdgeS000G026082P01LogH6_exact hBridge32
theorem q11EdgeS000G026082P01LogH4_exact : hsum (q11EdgeS000G026082P01LogY ^ 2) 4 2 = q11EdgeS000G026082P01LogH4 := by
  have hBridge1 : q11EdgeS000G026082P01LogY = N3.frac (34211820941) (2233235076493) := rfl
  have hInt2 : (2233235076493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2233235076493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4987338906878695561179049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34211820941 : Int) * (34211820941 : Int) * (4987338906878695561179049 : Int) = (1170448692099046125481 : Int) * 2233235076493 * 2233235076493 := rfl
  have hBridge6 : (q11EdgeS000G026082P01LogY * q11EdgeS000G026082P01LogY) = N3.frac (1170448692099046125481) (4987338906878695561179049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G026082P01LogY ^ 2) = (q11EdgeS000G026082P01LogY * q11EdgeS000G026082P01LogY) := pow_two q11EdgeS000G026082P01LogY
  have hBridge8 : (q11EdgeS000G026082P01LogY ^ 2) = N3.frac (1170448692099046125481) (4987338906878695561179049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G026082P01LogH4 = N3.frac (54871262013894542588098868) (493746551780990860556725851) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G026082P01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4987338906878695561179049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (54860727975665651172969539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1170448692099046125481 : Int) * (1 : Int) * (54860727975665651172969539 : Int) = (1170448692099046125481 : Int) * 4987338906878695561179049 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G026082P01LogY ^ 2) * q11EdgeS000G026082P01LogH5) = N3.frac (1170448692099046125481) (54860727975665651172969539) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (54860727975665651172969539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (493746551780990860556725851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 54860727975665651172969539 + (1170448692099046125481 : Int) * 9) * (493746551780990860556725851 : Int) = (54871262013894542588098868 : Int) * 9 * 54860727975665651172969539 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G026082P01LogY ^ 2) * q11EdgeS000G026082P01LogH5)) = N3.frac (54871262013894542588098868) (493746551780990860556725851) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (493746551780990860556725851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (493746551780990860556725851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (54871262013894542588098868 : Int) * 493746551780990860556725851 = (54871262013894542588098868 : Int) * 493746551780990860556725851 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G026082P01LogY ^ 2) * q11EdgeS000G026082P01LogH5)) = q11EdgeS000G026082P01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G026082P01LogY ^ 2) 4 1 q11EdgeS000G026082P01LogH5 q11EdgeS000G026082P01LogH4 q11EdgeS000G026082P01LogH5_exact hBridge32
theorem q11EdgeS000G026082P01LogH3_exact : hsum (q11EdgeS000G026082P01LogY ^ 2) 3 3 = q11EdgeS000G026082P01LogH3 := by
  have hBridge1 : q11EdgeS000G026082P01LogY = N3.frac (34211820941) (2233235076493) := rfl
  have hInt2 : (2233235076493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2233235076493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4987338906878695561179049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34211820941 : Int) * (34211820941 : Int) * (4987338906878695561179049 : Int) = (1170448692099046125481 : Int) * 2233235076493 * 2233235076493 := rfl
  have hBridge6 : (q11EdgeS000G026082P01LogY * q11EdgeS000G026082P01LogY) = N3.frac (1170448692099046125481) (4987338906878695561179049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G026082P01LogY ^ 2) = (q11EdgeS000G026082P01LogY * q11EdgeS000G026082P01LogY) := pow_two q11EdgeS000G026082P01LogY
  have hBridge8 : (q11EdgeS000G026082P01LogY ^ 2) = N3.frac (1170448692099046125481) (4987338906878695561179049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G026082P01LogH3 = N3.frac (2462930955812538122056104149867994370724308752284255) (17237369714841725494376784574596010427916280325269893) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G026082P01LogH4 = N3.frac (54871262013894542588098868) (493746551780990860556725851) := rfl
  have hInt19 : (4987338906878695561179049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (493746551780990860556725851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2462481387834532213482397796370858632559468617895699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1170448692099046125481 : Int) * (54871262013894542588098868 : Int) * (2462481387834532213482397796370858632559468617895699 : Int) = (64223996857986939100907642447962594977162055508 : Int) * 4987338906878695561179049 * 493746551780990860556725851 := rfl
  have hBridge23 : ((q11EdgeS000G026082P01LogY ^ 2) * q11EdgeS000G026082P01LogH4) = N3.frac (64223996857986939100907642447962594977162055508) (2462481387834532213482397796370858632559468617895699) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2462481387834532213482397796370858632559468617895699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (17237369714841725494376784574596010427916280325269893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2462481387834532213482397796370858632559468617895699 + (64223996857986939100907642447962594977162055508 : Int) * 7) * (17237369714841725494376784574596010427916280325269893 : Int) = (2462930955812538122056104149867994370724308752284255 : Int) * 7 * 2462481387834532213482397796370858632559468617895699 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G026082P01LogY ^ 2) * q11EdgeS000G026082P01LogH4)) = N3.frac (2462930955812538122056104149867994370724308752284255) (17237369714841725494376784574596010427916280325269893) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (17237369714841725494376784574596010427916280325269893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (17237369714841725494376784574596010427916280325269893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2462930955812538122056104149867994370724308752284255 : Int) * 17237369714841725494376784574596010427916280325269893 = (2462930955812538122056104149867994370724308752284255 : Int) * 17237369714841725494376784574596010427916280325269893 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G026082P01LogY ^ 2) * q11EdgeS000G026082P01LogH4)) = q11EdgeS000G026082P01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G026082P01LogY ^ 2) 3 2 q11EdgeS000G026082P01LogH4 q11EdgeS000G026082P01LogH3 q11EdgeS000G026082P01LogH4_exact hBridge32
theorem q11EdgeS000G026082P01LogH2_exact : hsum (q11EdgeS000G026082P01LogY ^ 2) 2 4 = q11EdgeS000G026082P01LogH2 := by
  have hBridge1 : q11EdgeS000G026082P01LogY = N3.frac (34211820941) (2233235076493) := rfl
  have hInt2 : (2233235076493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2233235076493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4987338906878695561179049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34211820941 : Int) * (34211820941 : Int) * (4987338906878695561179049 : Int) = (1170448692099046125481 : Int) * 2233235076493 * 2233235076493 := rfl
  have hBridge6 : (q11EdgeS000G026082P01LogY * q11EdgeS000G026082P01LogY) = N3.frac (1170448692099046125481) (4987338906878695561179049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G026082P01LogY ^ 2) = (q11EdgeS000G026082P01LogY * q11EdgeS000G026082P01LogY) := pow_two q11EdgeS000G026082P01LogY
  have hBridge8 : (q11EdgeS000G026082P01LogY ^ 2) = N3.frac (1170448692099046125481) (4987338906878695561179049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G026082P01LogH2 = N3.frac (85983018302662468639164321508475344369568167311996178480883732146334775080032) (429843023155413317225555078758127246073610150048187296909556655910021110358785) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G026082P01LogH3 = N3.frac (2462930955812538122056104149867994370724308752284255) (17237369714841725494376784574596010427916280325269893) := rfl
  have hInt19 : (4987338906878695561179049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (17237369714841725494376784574596010427916280325269893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (85968604631082663445111015751625449214722030009637459381911331182004222071757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1170448692099046125481 : Int) * (2462930955812538122056104149867994370724308752284255 : Int) * (85968604631082663445111015751625449214722030009637459381911331182004222071757 : Int) = (2882734315961038810661151369979030969227460471743819794480192866110601655 : Int) * 4987338906878695561179049 * 17237369714841725494376784574596010427916280325269893 := rfl
  have hBridge23 : ((q11EdgeS000G026082P01LogY ^ 2) * q11EdgeS000G026082P01LogH3) = N3.frac (2882734315961038810661151369979030969227460471743819794480192866110601655) (85968604631082663445111015751625449214722030009637459381911331182004222071757) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (85968604631082663445111015751625449214722030009637459381911331182004222071757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (429843023155413317225555078758127246073610150048187296909556655910021110358785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 85968604631082663445111015751625449214722030009637459381911331182004222071757 + (2882734315961038810661151369979030969227460471743819794480192866110601655 : Int) * 5) * (429843023155413317225555078758127246073610150048187296909556655910021110358785 : Int) = (85983018302662468639164321508475344369568167311996178480883732146334775080032 : Int) * 5 * 85968604631082663445111015751625449214722030009637459381911331182004222071757 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G026082P01LogY ^ 2) * q11EdgeS000G026082P01LogH3)) = N3.frac (85983018302662468639164321508475344369568167311996178480883732146334775080032) (429843023155413317225555078758127246073610150048187296909556655910021110358785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (429843023155413317225555078758127246073610150048187296909556655910021110358785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (429843023155413317225555078758127246073610150048187296909556655910021110358785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (85983018302662468639164321508475344369568167311996178480883732146334775080032 : Int) * 429843023155413317225555078758127246073610150048187296909556655910021110358785 = (85983018302662468639164321508475344369568167311996178480883732146334775080032 : Int) * 429843023155413317225555078758127246073610150048187296909556655910021110358785 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G026082P01LogY ^ 2) * q11EdgeS000G026082P01LogH3)) = q11EdgeS000G026082P01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G026082P01LogY ^ 2) 2 3 q11EdgeS000G026082P01LogH3 q11EdgeS000G026082P01LogH2 q11EdgeS000G026082P01LogH3_exact hBridge32
theorem q11EdgeS000G026082P01LogH1_exact : hsum (q11EdgeS000G026082P01LogY ^ 2) 1 5 = q11EdgeS000G026082P01LogH1 := by
  have hBridge1 : q11EdgeS000G026082P01LogY = N3.frac (34211820941) (2233235076493) := rfl
  have hInt2 : (2233235076493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2233235076493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4987338906878695561179049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34211820941 : Int) * (34211820941 : Int) * (4987338906878695561179049 : Int) = (1170448692099046125481 : Int) * 2233235076493 * 2233235076493 := rfl
  have hBridge6 : (q11EdgeS000G026082P01LogY * q11EdgeS000G026082P01LogY) = N3.frac (1170448692099046125481) (4987338906878695561179049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G026082P01LogY ^ 2) = (q11EdgeS000G026082P01LogY * q11EdgeS000G026082P01LogY) := pow_two q11EdgeS000G026082P01LogY
  have hBridge8 : (q11EdgeS000G026082P01LogY ^ 2) = N3.frac (1170448692099046125481) (4987338906878695561179049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G026082P01LogH1 = N3.frac (714691583122432705618014801578466506511511336071005960693924453046697652080242883171237910308627860547) (2143772833233352877959975680155635860543241856306422124026125410878297458324187224161798866642015095465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G026082P01LogH2 = N3.frac (85983018302662468639164321508475344369568167311996178480883732146334775080032) (429843023155413317225555078758127246073610150048187296909556655910021110358785) := rfl
  have hInt19 : (4987338906878695561179049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (429843023155413317225555078758127246073610150048187296909556655910021110358785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2143772833233352877959975680155635860543241856306422124026125410878297458324187224161798866642015095465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1170448692099046125481 : Int) * (85983018302662468639164321508475344369568167311996178480883732146334775080032 : Int) * (2143772833233352877959975680155635860543241856306422124026125410878297458324187224161798866642015095465 : Int) = (100638711315079631356241526587886330430717302198586018549316087265165972180475117304954761289495392 : Int) * 4987338906878695561179049 * 429843023155413317225555078758127246073610150048187296909556655910021110358785 := rfl
  have hBridge23 : ((q11EdgeS000G026082P01LogY ^ 2) * q11EdgeS000G026082P01LogH2) = N3.frac (100638711315079631356241526587886330430717302198586018549316087265165972180475117304954761289495392) (2143772833233352877959975680155635860543241856306422124026125410878297458324187224161798866642015095465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2143772833233352877959975680155635860543241856306422124026125410878297458324187224161798866642015095465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2143772833233352877959975680155635860543241856306422124026125410878297458324187224161798866642015095465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2143772833233352877959975680155635860543241856306422124026125410878297458324187224161798866642015095465 + (100638711315079631356241526587886330430717302198586018549316087265165972180475117304954761289495392 : Int) * 3) * (2143772833233352877959975680155635860543241856306422124026125410878297458324187224161798866642015095465 : Int) = (714691583122432705618014801578466506511511336071005960693924453046697652080242883171237910308627860547 : Int) * 3 * 2143772833233352877959975680155635860543241856306422124026125410878297458324187224161798866642015095465 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G026082P01LogY ^ 2) * q11EdgeS000G026082P01LogH2)) = N3.frac (714691583122432705618014801578466506511511336071005960693924453046697652080242883171237910308627860547) (2143772833233352877959975680155635860543241856306422124026125410878297458324187224161798866642015095465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2143772833233352877959975680155635860543241856306422124026125410878297458324187224161798866642015095465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2143772833233352877959975680155635860543241856306422124026125410878297458324187224161798866642015095465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (714691583122432705618014801578466506511511336071005960693924453046697652080242883171237910308627860547 : Int) * 2143772833233352877959975680155635860543241856306422124026125410878297458324187224161798866642015095465 = (714691583122432705618014801578466506511511336071005960693924453046697652080242883171237910308627860547 : Int) * 2143772833233352877959975680155635860543241856306422124026125410878297458324187224161798866642015095465 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G026082P01LogY ^ 2) * q11EdgeS000G026082P01LogH2)) = q11EdgeS000G026082P01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G026082P01LogY ^ 2) 1 4 q11EdgeS000G026082P01LogH2 q11EdgeS000G026082P01LogH1 q11EdgeS000G026082P01LogH2_exact hBridge32
theorem q11EdgeS000G026082P01LogH0_exact : hsum (q11EdgeS000G026082P01LogY ^ 2) 0 6 = q11EdgeS000G026082P01LogH0 := by
  have hBridge1 : q11EdgeS000G026082P01LogY = N3.frac (34211820941) (2233235076493) := rfl
  have hInt2 : (2233235076493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2233235076493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4987338906878695561179049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34211820941 : Int) * (34211820941 : Int) * (4987338906878695561179049 : Int) = (1170448692099046125481 : Int) * 2233235076493 * 2233235076493 := rfl
  have hBridge6 : (q11EdgeS000G026082P01LogY * q11EdgeS000G026082P01LogY) = N3.frac (1170448692099046125481) (4987338906878695561179049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G026082P01LogY ^ 2) = (q11EdgeS000G026082P01LogY * q11EdgeS000G026082P01LogY) := pow_two q11EdgeS000G026082P01LogY
  have hBridge8 : (q11EdgeS000G026082P01LogY ^ 2) = N3.frac (1170448692099046125481) (4987338906878695561179049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G026082P01LogH0 = N3.frac (10692558168522994105883608238969309603608272574709347605896094359518649078470954909319727513011228550492980754176509562424210892) (10691721658694274257815237453481618827722669110672628629694912509412324966393947320449676820969799468044014227043472891692912785) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G026082P01LogH1 = N3.frac (714691583122432705618014801578466506511511336071005960693924453046697652080242883171237910308627860547) (2143772833233352877959975680155635860543241856306422124026125410878297458324187224161798866642015095465) := rfl
  have hInt19 : (4987338906878695561179049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2143772833233352877959975680155635860543241856306422124026125410878297458324187224161798866642015095465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10691721658694274257815237453481618827722669110672628629694912509412324966393947320449676820969799468044014227043472891692912785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1170448692099046125481 : Int) * (714691583122432705618014801578466506511511336071005960693924453046697652080242883171237910308627860547 : Int) * (10691721658694274257815237453481618827722669110672628629694912509412324966393947320449676820969799468044014227043472891692912785 : Int) = (836509828719848068370785487690775885603464036718976201181850106324112077007588870050692041429082448966527133036670731298107 : Int) * 4987338906878695561179049 * 2143772833233352877959975680155635860543241856306422124026125410878297458324187224161798866642015095465 := rfl
  have hBridge23 : ((q11EdgeS000G026082P01LogY ^ 2) * q11EdgeS000G026082P01LogH1) = N3.frac (836509828719848068370785487690775885603464036718976201181850106324112077007588870050692041429082448966527133036670731298107) (10691721658694274257815237453481618827722669110672628629694912509412324966393947320449676820969799468044014227043472891692912785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10691721658694274257815237453481618827722669110672628629694912509412324966393947320449676820969799468044014227043472891692912785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (10691721658694274257815237453481618827722669110672628629694912509412324966393947320449676820969799468044014227043472891692912785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10691721658694274257815237453481618827722669110672628629694912509412324966393947320449676820969799468044014227043472891692912785 + (836509828719848068370785487690775885603464036718976201181850106324112077007588870050692041429082448966527133036670731298107 : Int) * 1) * (10691721658694274257815237453481618827722669110672628629694912509412324966393947320449676820969799468044014227043472891692912785 : Int) = (10692558168522994105883608238969309603608272574709347605896094359518649078470954909319727513011228550492980754176509562424210892 : Int) * 1 * 10691721658694274257815237453481618827722669110672628629694912509412324966393947320449676820969799468044014227043472891692912785 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G026082P01LogY ^ 2) * q11EdgeS000G026082P01LogH1)) = N3.frac (10692558168522994105883608238969309603608272574709347605896094359518649078470954909319727513011228550492980754176509562424210892) (10691721658694274257815237453481618827722669110672628629694912509412324966393947320449676820969799468044014227043472891692912785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (10691721658694274257815237453481618827722669110672628629694912509412324966393947320449676820969799468044014227043472891692912785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (10691721658694274257815237453481618827722669110672628629694912509412324966393947320449676820969799468044014227043472891692912785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (10692558168522994105883608238969309603608272574709347605896094359518649078470954909319727513011228550492980754176509562424210892 : Int) * 10691721658694274257815237453481618827722669110672628629694912509412324966393947320449676820969799468044014227043472891692912785 = (10692558168522994105883608238969309603608272574709347605896094359518649078470954909319727513011228550492980754176509562424210892 : Int) * 10691721658694274257815237453481618827722669110672628629694912509412324966393947320449676820969799468044014227043472891692912785 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G026082P01LogY ^ 2) * q11EdgeS000G026082P01LogH1)) = q11EdgeS000G026082P01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G026082P01LogY ^ 2) 0 5 q11EdgeS000G026082P01LogH1 q11EdgeS000G026082P01LogH0 q11EdgeS000G026082P01LogH1_exact hBridge32
theorem q11EdgeS000G026082P01LogP0_exact : (q11EdgeS000G026082P01LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G026082P01LogP0 := by
  have hBridge1 : q11EdgeS000G026082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G026082P01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G026082P01LogP1_exact : (q11EdgeS000G026082P01LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G026082P01LogP1 := by
  have hBridge1 : q11EdgeS000G026082P01LogP1 = N3.frac (1170448692099046125481) (4987338906878695561179049) := rfl
  have hBridge2 : q11EdgeS000G026082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G026082P01LogY = N3.frac (34211820941) (2233235076493) := rfl
  have hInt4 : (2233235076493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2233235076493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4987338906878695561179049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (34211820941 : Int) * (34211820941 : Int) * (4987338906878695561179049 : Int) = (1170448692099046125481 : Int) * 2233235076493 * 2233235076493 := rfl
  have hBridge8 : (q11EdgeS000G026082P01LogY * q11EdgeS000G026082P01LogY) = N3.frac (1170448692099046125481) (4987338906878695561179049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G026082P01LogY ^ 2) = (q11EdgeS000G026082P01LogY * q11EdgeS000G026082P01LogY) := pow_two q11EdgeS000G026082P01LogY
  have hBridge10 : (q11EdgeS000G026082P01LogY ^ 2) = N3.frac (1170448692099046125481) (4987338906878695561179049) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4987338906878695561179049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4987338906878695561179049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (1170448692099046125481 : Int) * (4987338906878695561179049 : Int) = (1170448692099046125481 : Int) * 1 * 4987338906878695561179049 := rfl
  have hBridge15 : (q11EdgeS000G026082P01LogP0 * (q11EdgeS000G026082P01LogY ^ 2)) = N3.frac (1170448692099046125481) (4987338906878695561179049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4987338906878695561179049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4987338906878695561179049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1170448692099046125481 : Int) * 4987338906878695561179049 = (1170448692099046125481 : Int) * 4987338906878695561179049 := rfl
  have hBridge19 : (q11EdgeS000G026082P01LogP0 * (q11EdgeS000G026082P01LogY ^ 2)) = q11EdgeS000G026082P01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G026082P01LogY ^ 2) 0 q11EdgeS000G026082P01LogP0 q11EdgeS000G026082P01LogP1 q11EdgeS000G026082P01LogP0_exact hBridge19
theorem q11EdgeS000G026082P01LogP2_exact : (q11EdgeS000G026082P01LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G026082P01LogP2 := by
  have hBridge1 : q11EdgeS000G026082P01LogP2 = N3.frac (1369950140836367680043618776676797997481361) (24873549372065981954367654508796551844035036544401) := rfl
  have hBridge2 : q11EdgeS000G026082P01LogP1 = N3.frac (1170448692099046125481) (4987338906878695561179049) := rfl
  have hBridge3 : q11EdgeS000G026082P01LogY = N3.frac (34211820941) (2233235076493) := rfl
  have hInt4 : (2233235076493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2233235076493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4987338906878695561179049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (34211820941 : Int) * (34211820941 : Int) * (4987338906878695561179049 : Int) = (1170448692099046125481 : Int) * 2233235076493 * 2233235076493 := rfl
  have hBridge8 : (q11EdgeS000G026082P01LogY * q11EdgeS000G026082P01LogY) = N3.frac (1170448692099046125481) (4987338906878695561179049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G026082P01LogY ^ 2) = (q11EdgeS000G026082P01LogY * q11EdgeS000G026082P01LogY) := pow_two q11EdgeS000G026082P01LogY
  have hBridge10 : (q11EdgeS000G026082P01LogY ^ 2) = N3.frac (1170448692099046125481) (4987338906878695561179049) := hBridge9.trans hBridge8
  have hInt11 : (4987338906878695561179049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4987338906878695561179049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (24873549372065981954367654508796551844035036544401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1170448692099046125481 : Int) * (1170448692099046125481 : Int) * (24873549372065981954367654508796551844035036544401 : Int) = (1369950140836367680043618776676797997481361 : Int) * 4987338906878695561179049 * 4987338906878695561179049 := rfl
  have hBridge15 : (q11EdgeS000G026082P01LogP1 * (q11EdgeS000G026082P01LogY ^ 2)) = N3.frac (1369950140836367680043618776676797997481361) (24873549372065981954367654508796551844035036544401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (24873549372065981954367654508796551844035036544401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (24873549372065981954367654508796551844035036544401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1369950140836367680043618776676797997481361 : Int) * 24873549372065981954367654508796551844035036544401 = (1369950140836367680043618776676797997481361 : Int) * 24873549372065981954367654508796551844035036544401 := rfl
  have hBridge19 : (q11EdgeS000G026082P01LogP1 * (q11EdgeS000G026082P01LogY ^ 2)) = q11EdgeS000G026082P01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G026082P01LogY ^ 2) 1 q11EdgeS000G026082P01LogP1 q11EdgeS000G026082P01LogP2 q11EdgeS000G026082P01LogP1_exact hBridge19
theorem q11EdgeS000G026082P01LogP3_exact : (q11EdgeS000G026082P01LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G026082P01LogP3 := by
  have hBridge1 : q11EdgeS000G026082P01LogP3 = N3.frac (1603456350582830590690120595633851447808336127469640403564659641) (124052820535472818824114019843615366832210721514628368516466567362199454649) := rfl
  have hBridge2 : q11EdgeS000G026082P01LogP2 = N3.frac (1369950140836367680043618776676797997481361) (24873549372065981954367654508796551844035036544401) := rfl
  have hBridge3 : q11EdgeS000G026082P01LogY = N3.frac (34211820941) (2233235076493) := rfl
  have hInt4 : (2233235076493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2233235076493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4987338906878695561179049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (34211820941 : Int) * (34211820941 : Int) * (4987338906878695561179049 : Int) = (1170448692099046125481 : Int) * 2233235076493 * 2233235076493 := rfl
  have hBridge8 : (q11EdgeS000G026082P01LogY * q11EdgeS000G026082P01LogY) = N3.frac (1170448692099046125481) (4987338906878695561179049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G026082P01LogY ^ 2) = (q11EdgeS000G026082P01LogY * q11EdgeS000G026082P01LogY) := pow_two q11EdgeS000G026082P01LogY
  have hBridge10 : (q11EdgeS000G026082P01LogY ^ 2) = N3.frac (1170448692099046125481) (4987338906878695561179049) := hBridge9.trans hBridge8
  have hInt11 : (24873549372065981954367654508796551844035036544401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4987338906878695561179049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (124052820535472818824114019843615366832210721514628368516466567362199454649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1369950140836367680043618776676797997481361 : Int) * (1170448692099046125481 : Int) * (124052820535472818824114019843615366832210721514628368516466567362199454649 : Int) = (1603456350582830590690120595633851447808336127469640403564659641 : Int) * 24873549372065981954367654508796551844035036544401 * 4987338906878695561179049 := rfl
  have hBridge15 : (q11EdgeS000G026082P01LogP2 * (q11EdgeS000G026082P01LogY ^ 2)) = N3.frac (1603456350582830590690120595633851447808336127469640403564659641) (124052820535472818824114019843615366832210721514628368516466567362199454649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (124052820535472818824114019843615366832210721514628368516466567362199454649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (124052820535472818824114019843615366832210721514628368516466567362199454649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1603456350582830590690120595633851447808336127469640403564659641 : Int) * 124052820535472818824114019843615366832210721514628368516466567362199454649 = (1603456350582830590690120595633851447808336127469640403564659641 : Int) * 124052820535472818824114019843615366832210721514628368516466567362199454649 := rfl
  have hBridge19 : (q11EdgeS000G026082P01LogP2 * (q11EdgeS000G026082P01LogY ^ 2)) = q11EdgeS000G026082P01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G026082P01LogY ^ 2) 2 q11EdgeS000G026082P01LogP2 q11EdgeS000G026082P01LogP3 q11EdgeS000G026082P01LogP2_exact hBridge19
theorem q11EdgeS000G026082P01LogP4_exact : (q11EdgeS000G026082P01LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G026082P01LogP4 := by
  have hBridge1 : q11EdgeS000G026082P01LogP4 = N3.frac (1876763388377583641433972394651561372911746198324123862581791628663052330499542412321) (618693458364604005183254164547081056433836033566066991060930854510331156803517236410331563244448801) := rfl
  have hBridge2 : q11EdgeS000G026082P01LogP3 = N3.frac (1603456350582830590690120595633851447808336127469640403564659641) (124052820535472818824114019843615366832210721514628368516466567362199454649) := rfl
  have hBridge3 : q11EdgeS000G026082P01LogY = N3.frac (34211820941) (2233235076493) := rfl
  have hInt4 : (2233235076493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2233235076493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4987338906878695561179049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (34211820941 : Int) * (34211820941 : Int) * (4987338906878695561179049 : Int) = (1170448692099046125481 : Int) * 2233235076493 * 2233235076493 := rfl
  have hBridge8 : (q11EdgeS000G026082P01LogY * q11EdgeS000G026082P01LogY) = N3.frac (1170448692099046125481) (4987338906878695561179049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G026082P01LogY ^ 2) = (q11EdgeS000G026082P01LogY * q11EdgeS000G026082P01LogY) := pow_two q11EdgeS000G026082P01LogY
  have hBridge10 : (q11EdgeS000G026082P01LogY ^ 2) = N3.frac (1170448692099046125481) (4987338906878695561179049) := hBridge9.trans hBridge8
  have hInt11 : (124052820535472818824114019843615366832210721514628368516466567362199454649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4987338906878695561179049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (618693458364604005183254164547081056433836033566066991060930854510331156803517236410331563244448801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1603456350582830590690120595633851447808336127469640403564659641 : Int) * (1170448692099046125481 : Int) * (618693458364604005183254164547081056433836033566066991060930854510331156803517236410331563244448801 : Int) = (1876763388377583641433972394651561372911746198324123862581791628663052330499542412321 : Int) * 124052820535472818824114019843615366832210721514628368516466567362199454649 * 4987338906878695561179049 := rfl
  have hBridge15 : (q11EdgeS000G026082P01LogP3 * (q11EdgeS000G026082P01LogY ^ 2)) = N3.frac (1876763388377583641433972394651561372911746198324123862581791628663052330499542412321) (618693458364604005183254164547081056433836033566066991060930854510331156803517236410331563244448801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (618693458364604005183254164547081056433836033566066991060930854510331156803517236410331563244448801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (618693458364604005183254164547081056433836033566066991060930854510331156803517236410331563244448801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1876763388377583641433972394651561372911746198324123862581791628663052330499542412321 : Int) * 618693458364604005183254164547081056433836033566066991060930854510331156803517236410331563244448801 = (1876763388377583641433972394651561372911746198324123862581791628663052330499542412321 : Int) * 618693458364604005183254164547081056433836033566066991060930854510331156803517236410331563244448801 := rfl
  have hBridge19 : (q11EdgeS000G026082P01LogP3 * (q11EdgeS000G026082P01LogY ^ 2)) = q11EdgeS000G026082P01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G026082P01LogY ^ 2) 3 q11EdgeS000G026082P01LogP3 q11EdgeS000G026082P01LogP4 q11EdgeS000G026082P01LogP3_exact hBridge19
theorem q11EdgeS000G026082P01LogP5_exact : (q11EdgeS000G026082P01LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G026082P01LogP5 := by
  have hBridge1 : q11EdgeS000G026082P01LogP5 = N3.frac (2196655253305916917300382880041069945259226170278432815302881638787881843239097160494766295315827206451401) (3085633956333123883929361458436253629934392239732360354890306640523037508338801535483312213844097970575473081397827674370249) := rfl
  have hBridge2 : q11EdgeS000G026082P01LogP4 = N3.frac (1876763388377583641433972394651561372911746198324123862581791628663052330499542412321) (618693458364604005183254164547081056433836033566066991060930854510331156803517236410331563244448801) := rfl
  have hBridge3 : q11EdgeS000G026082P01LogY = N3.frac (34211820941) (2233235076493) := rfl
  have hInt4 : (2233235076493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2233235076493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4987338906878695561179049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (34211820941 : Int) * (34211820941 : Int) * (4987338906878695561179049 : Int) = (1170448692099046125481 : Int) * 2233235076493 * 2233235076493 := rfl
  have hBridge8 : (q11EdgeS000G026082P01LogY * q11EdgeS000G026082P01LogY) = N3.frac (1170448692099046125481) (4987338906878695561179049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G026082P01LogY ^ 2) = (q11EdgeS000G026082P01LogY * q11EdgeS000G026082P01LogY) := pow_two q11EdgeS000G026082P01LogY
  have hBridge10 : (q11EdgeS000G026082P01LogY ^ 2) = N3.frac (1170448692099046125481) (4987338906878695561179049) := hBridge9.trans hBridge8
  have hInt11 : (618693458364604005183254164547081056433836033566066991060930854510331156803517236410331563244448801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4987338906878695561179049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3085633956333123883929361458436253629934392239732360354890306640523037508338801535483312213844097970575473081397827674370249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1876763388377583641433972394651561372911746198324123862581791628663052330499542412321 : Int) * (1170448692099046125481 : Int) * (3085633956333123883929361458436253629934392239732360354890306640523037508338801535483312213844097970575473081397827674370249 : Int) = (2196655253305916917300382880041069945259226170278432815302881638787881843239097160494766295315827206451401 : Int) * 618693458364604005183254164547081056433836033566066991060930854510331156803517236410331563244448801 * 4987338906878695561179049 := rfl
  have hBridge15 : (q11EdgeS000G026082P01LogP4 * (q11EdgeS000G026082P01LogY ^ 2)) = N3.frac (2196655253305916917300382880041069945259226170278432815302881638787881843239097160494766295315827206451401) (3085633956333123883929361458436253629934392239732360354890306640523037508338801535483312213844097970575473081397827674370249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3085633956333123883929361458436253629934392239732360354890306640523037508338801535483312213844097970575473081397827674370249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3085633956333123883929361458436253629934392239732360354890306640523037508338801535483312213844097970575473081397827674370249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2196655253305916917300382880041069945259226170278432815302881638787881843239097160494766295315827206451401 : Int) * 3085633956333123883929361458436253629934392239732360354890306640523037508338801535483312213844097970575473081397827674370249 = (2196655253305916917300382880041069945259226170278432815302881638787881843239097160494766295315827206451401 : Int) * 3085633956333123883929361458436253629934392239732360354890306640523037508338801535483312213844097970575473081397827674370249 := rfl
  have hBridge19 : (q11EdgeS000G026082P01LogP4 * (q11EdgeS000G026082P01LogY ^ 2)) = q11EdgeS000G026082P01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G026082P01LogY ^ 2) 4 q11EdgeS000G026082P01LogP4 q11EdgeS000G026082P01LogP5 q11EdgeS000G026082P01LogP4_exact hBridge19
theorem q11EdgeS000G026082P01LogP6_exact : (q11EdgeS000G026082P01LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G026082P01LogP6 := by
  have hBridge1 : q11EdgeS000G026082P01LogP6 = N3.frac (2571072268224409323572341000113957646215064856166204080815492127282610080686025776549674472041611099218677186032991156174248881) (15389102282806226703691996025715328298841610950546719783628189538577037630774574617821277253969386135135343309581439533903072618870884914033007713201) := rfl
  have hBridge2 : q11EdgeS000G026082P01LogP5 = N3.frac (2196655253305916917300382880041069945259226170278432815302881638787881843239097160494766295315827206451401) (3085633956333123883929361458436253629934392239732360354890306640523037508338801535483312213844097970575473081397827674370249) := rfl
  have hBridge3 : q11EdgeS000G026082P01LogY = N3.frac (34211820941) (2233235076493) := rfl
  have hInt4 : (2233235076493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2233235076493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4987338906878695561179049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (34211820941 : Int) * (34211820941 : Int) * (4987338906878695561179049 : Int) = (1170448692099046125481 : Int) * 2233235076493 * 2233235076493 := rfl
  have hBridge8 : (q11EdgeS000G026082P01LogY * q11EdgeS000G026082P01LogY) = N3.frac (1170448692099046125481) (4987338906878695561179049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G026082P01LogY ^ 2) = (q11EdgeS000G026082P01LogY * q11EdgeS000G026082P01LogY) := pow_two q11EdgeS000G026082P01LogY
  have hBridge10 : (q11EdgeS000G026082P01LogY ^ 2) = N3.frac (1170448692099046125481) (4987338906878695561179049) := hBridge9.trans hBridge8
  have hInt11 : (3085633956333123883929361458436253629934392239732360354890306640523037508338801535483312213844097970575473081397827674370249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4987338906878695561179049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (15389102282806226703691996025715328298841610950546719783628189538577037630774574617821277253969386135135343309581439533903072618870884914033007713201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2196655253305916917300382880041069945259226170278432815302881638787881843239097160494766295315827206451401 : Int) * (1170448692099046125481 : Int) * (15389102282806226703691996025715328298841610950546719783628189538577037630774574617821277253969386135135343309581439533903072618870884914033007713201 : Int) = (2571072268224409323572341000113957646215064856166204080815492127282610080686025776549674472041611099218677186032991156174248881 : Int) * 3085633956333123883929361458436253629934392239732360354890306640523037508338801535483312213844097970575473081397827674370249 * 4987338906878695561179049 := rfl
  have hBridge15 : (q11EdgeS000G026082P01LogP5 * (q11EdgeS000G026082P01LogY ^ 2)) = N3.frac (2571072268224409323572341000113957646215064856166204080815492127282610080686025776549674472041611099218677186032991156174248881) (15389102282806226703691996025715328298841610950546719783628189538577037630774574617821277253969386135135343309581439533903072618870884914033007713201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (15389102282806226703691996025715328298841610950546719783628189538577037630774574617821277253969386135135343309581439533903072618870884914033007713201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (15389102282806226703691996025715328298841610950546719783628189538577037630774574617821277253969386135135343309581439533903072618870884914033007713201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2571072268224409323572341000113957646215064856166204080815492127282610080686025776549674472041611099218677186032991156174248881 : Int) * 15389102282806226703691996025715328298841610950546719783628189538577037630774574617821277253969386135135343309581439533903072618870884914033007713201 = (2571072268224409323572341000113957646215064856166204080815492127282610080686025776549674472041611099218677186032991156174248881 : Int) * 15389102282806226703691996025715328298841610950546719783628189538577037630774574617821277253969386135135343309581439533903072618870884914033007713201 := rfl
  have hBridge19 : (q11EdgeS000G026082P01LogP5 * (q11EdgeS000G026082P01LogY ^ 2)) = q11EdgeS000G026082P01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G026082P01LogY ^ 2) 5 q11EdgeS000G026082P01LogP5 q11EdgeS000G026082P01LogP6 q11EdgeS000G026082P01LogP5_exact hBridge19
def q11EdgeS000G026082P01LogPositive : QI := ⟨((389484280411 : Rat) / 274877906944), ((778968560823 : Rat) / 549755813888)⟩
theorem q11EdgeS000G026082P01LogPositive_exact : logPos q11EdgeS000G026082P01LogArgument q11EdgeS000G026082P01LogK = q11EdgeS000G026082P01LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G026082P01LogArgument q11EdgeS000G026082P01LogK q11EdgeS000G026082P01LogDown q11EdgeS000G026082P01LogUp q11EdgeS000G026082P01LogY q11EdgeS000G026082P01LogH0 q11EdgeS000G026082P01LogP6 q11EdgeS000G026082P01LogPositive
    q11EdgeS000G026082P01LogDown_exact q11EdgeS000G026082P01LogUp_exact q11EdgeS000G026082P01LogY_exact q11EdgeS000G026082P01LogH0_exact q11EdgeS000G026082P01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G026082P01LogDown = N3.frac (1133723448717) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G026082P01LogUp = N3.frac (566861724359) (549755813888) := rfl
  have hBridge6 : q11EdgeS000G026082P01LogY = N3.frac (34211820941) (2233235076493) := rfl
  have hBridge7 : q11EdgeS000G026082P01LogH0 = N3.frac (10692558168522994105883608238969309603608272574709347605896094359518649078470954909319727513011228550492980754176509562424210892) (10691721658694274257815237453481618827722669110672628629694912509412324966393947320449676820969799468044014227043472891692912785) := rfl
  have hBridge8 : q11EdgeS000G026082P01LogP6 = N3.frac (2571072268224409323572341000113957646215064856166204080815492127282610080686025776549674472041611099218677186032991156174248881) (15389102282806226703691996025715328298841610950546719783628189538577037630774574617821277253969386135135343309581439533903072618870884914033007713201) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1133723448717 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1133723448716 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G026082P01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2233235076493 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2233235076492 rfl
  have hInt15 : (0 : Int) * 2233235076493 ≤ (34211820941 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34211820941 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS000G026082P01LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2233235076493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (10691721658694274257815237453481618827722669110672628629694912509412324966393947320449676820969799468044014227043472891692912785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (23877127836295972410653132617486981551898703940363116080518099709210376128801760598556646398435619181460144821422210452516193987675452663005 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (34211820941 : Int) * (10692558168522994105883608238969309603608272574709347605896094359518649078470954909319727513011228550492980754176509562424210892 : Int) * (23877127836295972410653132617486981551898703940363116080518099709210376128801760598556646398435619181460144821422210452516193987675452663005 : Int) = (365811885462735576791688399658610358553037908832277245411844216079092101222862967426931409794051398891892834839245883058031364920325889372 : Int) * 2233235076493 * 10691721658694274257815237453481618827722669110672628629694912509412324966393947320449676820969799468044014227043472891692912785 := rfl
  have hBridge21 : (q11EdgeS000G026082P01LogY * q11EdgeS000G026082P01LogH0) = N3.frac (365811885462735576791688399658610358553037908832277245411844216079092101222862967426931409794051398891892834839245883058031364920325889372) (23877127836295972410653132617486981551898703940363116080518099709210376128801760598556646398435619181460144821422210452516193987675452663005) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (23877127836295972410653132617486981551898703940363116080518099709210376128801760598556646398435619181460144821422210452516193987675452663005 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (23877127836295972410653132617486981551898703940363116080518099709210376128801760598556646398435619181460144821422210452516193987675452663005 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (365811885462735576791688399658610358553037908832277245411844216079092101222862967426931409794051398891892834839245883058031364920325889372 : Int) * (23877127836295972410653132617486981551898703940363116080518099709210376128801760598556646398435619181460144821422210452516193987675452663005 : Int) = (731623770925471153583376799317220717106075817664554490823688432158184202445725934853862819588102797783785669678491766116062729840651778744 : Int) * 1 * 23877127836295972410653132617486981551898703940363116080518099709210376128801760598556646398435619181460144821422210452516193987675452663005 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS000G026082P01LogY * q11EdgeS000G026082P01LogH0)) = N3.frac (731623770925471153583376799317220717106075817664554490823688432158184202445725934853862819588102797783785669678491766116062729840651778744) (23877127836295972410653132617486981551898703940363116080518099709210376128801760598556646398435619181460144821422210452516193987675452663005) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2233235076493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (15389102282806226703691996025715328298841610950546719783628189538577037630774574617821277253969386135135343309581439533903072618870884914033007713201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (34367483013701364611316293990000223188506152594435550196161136273255193007736196637469636349271283033379232050880921897309082646851854506281103709517294240884093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (34211820941 : Int) * (2571072268224409323572341000113957646215064856166204080815492127282610080686025776549674472041611099218677186032991156174248881 : Int) * (34367483013701364611316293990000223188506152594435550196161136273255193007736196637469636349271283033379232050880921897309082646851854506281103709517294240884093 : Int) = (87961064066864215783547860756091579587167625235860093748523109917387836983551876308227939829326309627627568891442439553669969311941617021 : Int) * 2233235076493 * 15389102282806226703691996025715328298841610950546719783628189538577037630774574617821277253969386135135343309581439533903072618870884914033007713201 := rfl
  have hBridge31 : (q11EdgeS000G026082P01LogY * q11EdgeS000G026082P01LogP6) = N3.frac (87961064066864215783547860756091579587167625235860093748523109917387836983551876308227939829326309627627568891442439553669969311941617021) (34367483013701364611316293990000223188506152594435550196161136273255193007736196637469636349271283033379232050880921897309082646851854506281103709517294240884093) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2233235076493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2233235076493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (4987338906878695561179049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (34211820941 : Int) * (34211820941 : Int) * (4987338906878695561179049 : Int) = (1170448692099046125481 : Int) * 2233235076493 * 2233235076493 := rfl
  have hBridge36 : (q11EdgeS000G026082P01LogY * q11EdgeS000G026082P01LogY) = N3.frac (1170448692099046125481) (4987338906878695561179049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS000G026082P01LogY ^ 2) = (q11EdgeS000G026082P01LogY * q11EdgeS000G026082P01LogY) := pow_two q11EdgeS000G026082P01LogY
  have hBridge38 : (q11EdgeS000G026082P01LogY ^ 2) = N3.frac (1170448692099046125481) (4987338906878695561179049) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (4987338906878695561179049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4987338906878695561179049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 4987338906878695561179049 - (1170448692099046125481 : Int) * 1) * (4987338906878695561179049 : Int) = (4986168458186596515053568 : Int) * 1 * 4987338906878695561179049 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS000G026082P01LogY ^ 2)) = N3.frac (4986168458186596515053568) (4987338906878695561179049) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (34367483013701364611316293990000223188506152594435550196161136273255193007736196637469636349271283033379232050880921897309082646851854506281103709517294240884093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (4987338906878695561179049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (34359417514986480239589680225253475529597394926991634886964667283118689103062004959332447815342459413008722342882101974706866391742171012361389435436075346558976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (4986168458186596515053568 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (87961064066864215783547860756091579587167625235860093748523109917387836983551876308227939829326309627627568891442439553669969311941617021 : Int) * 4987338906878695561179049 * (34359417514986480239589680225253475529597394926991634886964667283118689103062004959332447815342459413008722342882101974706866391742171012361389435436075346558976 : Int) = (87961064066864215783547860756091579587167625235860093748523109917387836983551876308227939829326309627627568891442439553669969311941617021 : Int) * 34367483013701364611316293990000223188506152594435550196161136273255193007736196637469636349271283033379232050880921897309082646851854506281103709517294240884093 * (4986168458186596515053568 : Int) := rfl
  have hBridge49 : ((q11EdgeS000G026082P01LogY * q11EdgeS000G026082P01LogP6) / ((1 : Rat) - (q11EdgeS000G026082P01LogY ^ 2))) = N3.frac (87961064066864215783547860756091579587167625235860093748523109917387836983551876308227939829326309627627568891442439553669969311941617021) (34359417514986480239589680225253475529597394926991634886964667283118689103062004959332447815342459413008722342882101974706866391742171012361389435436075346558976) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (34359417514986480239589680225253475529597394926991634886964667283118689103062004959332447815342459413008722342882101974706866391742171012361389435436075346558976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (17179708757493240119794840112626737764798697463495817443482333641559344551531002479666223907671229706504361171441050987353433195871085506180694717718037673279488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (87961064066864215783547860756091579587167625235860093748523109917387836983551876308227939829326309627627568891442439553669969311941617021 : Int) * (17179708757493240119794840112626737764798697463495817443482333641559344551531002479666223907671229706504361171441050987353433195871085506180694717718037673279488 : Int) = (87961064066864215783547860756091579587167625235860093748523109917387836983551876308227939829326309627627568891442439553669969311941617021 : Int) * 1 * 34359417514986480239589680225253475529597394926991634886964667283118689103062004959332447815342459413008722342882101974706866391742171012361389435436075346558976 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS000G026082P01LogY * q11EdgeS000G026082P01LogP6) / ((1 : Rat) - (q11EdgeS000G026082P01LogY ^ 2)))) = N3.frac (87961064066864215783547860756091579587167625235860093748523109917387836983551876308227939829326309627627568891442439553669969311941617021) (17179708757493240119794840112626737764798697463495817443482333641559344551531002479666223907671229706504361171441050987353433195871085506180694717718037673279488) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS000G026082P01LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS000G026082P01LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS000G026082P01LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS000G026082P01LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((566861724359 : Int) * 1099511627776 - (1133723448717 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS000G026082P01LogUp - q11EdgeS000G026082P01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1133723448717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1133723448717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1133723448717 : Int) = (1 : Int) * 1099511627776 * (1133723448717 : Int) := rfl
  have hBridge76 : ((q11EdgeS000G026082P01LogUp - q11EdgeS000G026082P01LogDown) / q11EdgeS000G026082P01LogDown) = N3.frac (1) (1133723448717) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (23877127836295972410653132617486981551898703940363116080518099709210376128801760598556646398435619181460144821422210452516193987675452663005 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (17179708757493240119794840112626737764798697463495817443482333641559344551531002479666223907671229706504361171441050987353433195871085506180694717718037673279488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (19842563614904692338363040330083882118342495570337669147222095356001042957018307864014488613360270311012537153014413890393215341231103759638702398964333512637808640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((731623770925471153583376799317220717106075817664554490823688432158184202445725934853862819588102797783785669678491766116062729840651778744 : Int) * 17179708757493240119794840112626737764798697463495817443482333641559344551531002479666223907671229706504361171441050987353433195871085506180694717718037673279488 - (87961064066864215783547860756091579587167625235860093748523109917387836983551876308227939829326309627627568891442439553669969311941617021 : Int) * 23877127836295972410653132617486981551898703940363116080518099709210376128801760598556646398435619181460144821422210452516193987675452663005) * (19842563614904692338363040330083882118342495570337669147222095356001042957018307864014488613360270311012537153014413890393215341231103759638702398964333512637808640 : Int) = (607999894974686696795123393977193669713779731534023437399451034069946837031677048494573780037384531861618971901364172339255876065867567844296349903158959372967177 : Int) * 23877127836295972410653132617486981551898703940363116080518099709210376128801760598556646398435619181460144821422210452516193987675452663005 * 17179708757493240119794840112626737764798697463495817443482333641559344551531002479666223907671229706504361171441050987353433195871085506180694717718037673279488 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS000G026082P01LogY * q11EdgeS000G026082P01LogH0)) - ((2 : Rat) * ((q11EdgeS000G026082P01LogY * q11EdgeS000G026082P01LogP6) / ((1 : Rat) - (q11EdgeS000G026082P01LogY ^ 2))))) = N3.frac (607999894974686696795123393977193669713779731534023437399451034069946837031677048494573780037384531861618971901364172339255876065867567844296349903158959372967177) (19842563614904692338363040330083882118342495570337669147222095356001042957018307864014488613360270311012537153014413890393215341231103759638702398964333512637808640) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS000G026082P01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (19842563614904692338363040330083882118342495570337669147222095356001042957018307864014488613360270311012537153014413890393215341231103759638702398964333512637808640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1892334329119176133953384430893314563593148762735144533846101317978004737569647585298012601219203024960759845067445172347375425456152320827360381981309272064000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((607999894974686696795123393977193669713779731534023437399451034069946837031677048494573780037384531861618971901364172339255876065867567844296349903158959372967177 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 19842563614904692338363040330083882118342495570337669147222095356001042957018307864014488613360270311012537153014413890393215341231103759638702398964333512637808640) * (1892334329119176133953384430893314563593148762735144533846101317978004737569647585298012601219203024960759845067445172347375425456152320827360381981309272064000000000000000000000 : Int) = (2681315798233010718245663242794492867573563791433124700390320546064385057710079688053718219787756184086973647614007093879581165896824411629919852075246312230556281619414413219001 : Int) * 19842563614904692338363040330083882118342495570337669147222095356001042957018307864014488613360270311012537153014413890393215341231103759638702398964333512637808640 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS000G026082P01LogY * q11EdgeS000G026082P01LogH0)) - ((2 : Rat) * ((q11EdgeS000G026082P01LogY * q11EdgeS000G026082P01LogP6) / ((1 : Rat) - (q11EdgeS000G026082P01LogY ^ 2))))) + ((q11EdgeS000G026082P01LogK : Rat) * L2.lo)) = N3.frac (2681315798233010718245663242794492867573563791433124700390320546064385057710079688053718219787756184086973647614007093879581165896824411629919852075246312230556281619414413219001) (1892334329119176133953384430893314563593148762735144533846101317978004737569647585298012601219203024960759845067445172347375425456152320827360381981309272064000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (23877127836295972410653132617486981551898703940363116080518099709210376128801760598556646398435619181460144821422210452516193987675452663005 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (17179708757493240119794840112626737764798697463495817443482333641559344551531002479666223907671229706504361171441050987353433195871085506180694717718037673279488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (19842563614904692338363040330083882118342495570337669147222095356001042957018307864014488613360270311012537153014413890393215341231103759638702398964333512637808640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((731623770925471153583376799317220717106075817664554490823688432158184202445725934853862819588102797783785669678491766116062729840651778744 : Int) * 17179708757493240119794840112626737764798697463495817443482333641559344551531002479666223907671229706504361171441050987353433195871085506180694717718037673279488 + (87961064066864215783547860756091579587167625235860093748523109917387836983551876308227939829326309627627568891442439553669969311941617021 : Int) * 23877127836295972410653132617486981551898703940363116080518099709210376128801760598556646398435619181460144821422210452516193987675452663005) * (19842563614904692338363040330083882118342495570337669147222095356001042957018307864014488613360270311012537153014413890393215341231103759638702398964333512637808640 : Int) = (607999894974686696795326584035188126052239727092370008948297391284241673848236136878482945940816536695890978442369916114495695750006799879665327532269544508285687 : Int) * 23877127836295972410653132617486981551898703940363116080518099709210376128801760598556646398435619181460144821422210452516193987675452663005 * 17179708757493240119794840112626737764798697463495817443482333641559344551531002479666223907671229706504361171441050987353433195871085506180694717718037673279488 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS000G026082P01LogY * q11EdgeS000G026082P01LogH0)) + ((2 : Rat) * ((q11EdgeS000G026082P01LogY * q11EdgeS000G026082P01LogP6) / ((1 : Rat) - (q11EdgeS000G026082P01LogY ^ 2))))) = N3.frac (607999894974686696795326584035188126052239727092370008948297391284241673848236136878482945940816536695890978442369916114495695750006799879665327532269544508285687) (19842563614904692338363040330083882118342495570337669147222095356001042957018307864014488613360270311012537153014413890393215341231103759638702398964333512637808640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (19842563614904692338363040330083882118342495570337669147222095356001042957018307864014488613360270311012537153014413890393215341231103759638702398964333512637808640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1133723448717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (19842563614904692338363040330083882118342495570337669147222095356001042957018307864014488613360270311012537153014413890393215341231103759638702398964333512637808640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((607999894974686696795326584035188126052239727092370008948297391284241673848236136878482945940816536695890978442369916114495695750006799879665327532269544508285687 : Int) * 1133723448717 + (1 : Int) * 19842563614904692338363040330083882118342495570337669147222095356001042957018307864014488613360270311012537153014413890393215341231103759638702398964333512637808640) * (19842563614904692338363040330083882118342495570337669147222095356001042957018307864014488613360270311012537153014413890393215341231103759638702398964333512637808640 : Int) = (607999894992188816591260867688354801097284200858114693343586294611043071776705585489821637428905655601016042113133711149876116716677547883924808492201718858703607 : Int) * 19842563614904692338363040330083882118342495570337669147222095356001042957018307864014488613360270311012537153014413890393215341231103759638702398964333512637808640 * 1133723448717 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS000G026082P01LogY * q11EdgeS000G026082P01LogH0)) + ((2 : Rat) * ((q11EdgeS000G026082P01LogY * q11EdgeS000G026082P01LogP6) / ((1 : Rat) - (q11EdgeS000G026082P01LogY ^ 2))))) + ((q11EdgeS000G026082P01LogUp - q11EdgeS000G026082P01LogDown) / q11EdgeS000G026082P01LogDown)) = N3.frac (607999894992188816591260867688354801097284200858114693343586294611043071776705585489821637428905655601016042113133711149876116716677547883924808492201718858703607) (19842563614904692338363040330083882118342495570337669147222095356001042957018307864014488613360270311012537153014413890393215341231103759638702398964333512637808640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS000G026082P01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (19842563614904692338363040330083882118342495570337669147222095356001042957018307864014488613360270311012537153014413890393215341231103759638702398964333512637808640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1892334329119176133953384430893314563593148762735144533846101317978004737569647585298012601219203024960759845067445172347375425456152320827360381981309272064000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((607999894992188816591260867688354801097284200858114693343586294611043071776705585489821637428905655601016042113133711149876116716677547883924808492201718858703607 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 19842563614904692338363040330083882118342495570337669147222095356001042957018307864014488613360270311012537153014413890393215341231103759638702398964333512637808640) * (1892334329119176133953384430893314563593148762735144533846101317978004737569647585298012601219203024960759845067445172347375425456152320827360381981309272064000000000000000000000 : Int) = (2681315798234679850462672081537795262064781457103925769667208463743387015893317977668133383143159868652272304787019834914341194254982409507080390679172490877122084651138262231879 : Int) * 19842563614904692338363040330083882118342495570337669147222095356001042957018307864014488613360270311012537153014413890393215341231103759638702398964333512637808640 * 250000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS000G026082P01LogY * q11EdgeS000G026082P01LogH0)) + ((2 : Rat) * ((q11EdgeS000G026082P01LogY * q11EdgeS000G026082P01LogP6) / ((1 : Rat) - (q11EdgeS000G026082P01LogY ^ 2))))) + ((q11EdgeS000G026082P01LogUp - q11EdgeS000G026082P01LogDown) / q11EdgeS000G026082P01LogDown)) + ((q11EdgeS000G026082P01LogK : Rat) * L2.hi)) = N3.frac (2681315798234679850462672081537795262064781457103925769667208463743387015893317977668133383143159868652272304787019834914341194254982409507080390679172490877122084651138262231879) (1892334329119176133953384430893314563593148762735144533846101317978004737569647585298012601219203024960759845067445172347375425456152320827360381981309272064000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (1892334329119176133953384430893314563593148762735144533846101317978004737569647585298012601219203024960759845067445172347375425456152320827360381981309272064000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1557937121644 : Int) * 1892334329119176133953384430893314563593148762735144533846101317978004737569647585298012601219203024960759845067445172347375425456152320827360381981309272064000000000000000000000 ≤ (2681315798233010718245663242794492867573563791433124700390320546064385057710079688053718219787756184086973647614007093879581165896824411629919852075246312230556281619414413219001 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 623359379548576399570033027254954049718139391638421955821714351809069875977297270978369393054624574182235473895961411311475259458375713429875270803015656128210802339681482571776 rfl
  have hInt114 : (2681315798233010718245663242794492867573563791433124700390320546064385057710079688053718219787756184086973647614007093879581165896824411629919852075246312230556281619414413219001 : Int) * 1099511627776 < ((1557937121644 : Int)+1) * 1892334329119176133953384430893314563593148762735144533846101317978004737569647585298012601219203024960759845067445172347375425456152320827360381981309272064000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1268974949570599734383351403638360513875009371096722578024386966168934861592350314319643208164578450778524371171483761035900165997776607397485111178293615935789197660318517428223 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS000G026082P01LogY * q11EdgeS000G026082P01LogH0)) - ((2 : Rat) * ((q11EdgeS000G026082P01LogY * q11EdgeS000G026082P01LogP6) / ((1 : Rat) - (q11EdgeS000G026082P01LogY ^ 2))))) + ((q11EdgeS000G026082P01LogK : Rat) * L2.lo))) = N3.frac (1557937121644) 1099511627776 := root129_rdn_cert (1557937121644 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (1892334329119176133953384430893314563593148762735144533846101317978004737569647585298012601219203024960759845067445172347375425456152320827360381981309272064000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1557937121646 : Int)-1) * 1892334329119176133953384430893314563593148762735144533846101317978004737569647585298012601219203024960759845067445172347375425456152320827360381981309272064000000000000000000000 < (2681315798234679850462672081537795262064781457103925769667208463743387015893317977668133383143159868652272304787019834914341194254982409507080390679172490877122084651138262231879 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 566255331326152226044558581198870404154429263415655044722143930974880631243381340837208013814995061107692981945065616582320808912159685878274117046645067771495797809222049071103 rfl
  have hInt118 : (2681315798234679850462672081537795262064781457103925769667208463743387015893317977668133383143159868652272304787019834914341194254982409507080390679172490877122084651138262231879 : Int) * 1099511627776 ≤ (1557937121646 : Int) * 1892334329119176133953384430893314563593148762735144533846101317978004737569647585298012601219203024960759845067445172347375425456152320827360381981309272064000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1326078997793023907908825849694444159438719499319489489123957387003124106326266244460804587404207963853066863122379555765054616543992634949086264934664204292504202190777950928896 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS000G026082P01LogY * q11EdgeS000G026082P01LogH0)) + ((2 : Rat) * ((q11EdgeS000G026082P01LogY * q11EdgeS000G026082P01LogP6) / ((1 : Rat) - (q11EdgeS000G026082P01LogY ^ 2))))) + ((q11EdgeS000G026082P01LogUp - q11EdgeS000G026082P01LogDown) / q11EdgeS000G026082P01LogDown)) + ((q11EdgeS000G026082P01LogK : Rat) * L2.hi))) = N3.frac (1557937121646) 1099511627776 := root129_rup_cert (1557937121646 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS000G026082P01LogPositive.lo = N3.frac (389484280411) (274877906944) := rfl
  have hBridge121 : q11EdgeS000G026082P01LogPositive.hi = N3.frac (778968560823) (549755813888) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1557937121644 : Int) * 274877906944 = (389484280411 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS000G026082P01LogY * q11EdgeS000G026082P01LogH0)) - ((2 : Rat) * ((q11EdgeS000G026082P01LogY * q11EdgeS000G026082P01LogP6) / ((1 : Rat) - (q11EdgeS000G026082P01LogY ^ 2))))) + ((q11EdgeS000G026082P01LogK : Rat) * L2.lo))) = q11EdgeS000G026082P01LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1557937121646 : Int) * 549755813888 = (778968560823 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS000G026082P01LogY * q11EdgeS000G026082P01LogH0)) + ((2 : Rat) * ((q11EdgeS000G026082P01LogY * q11EdgeS000G026082P01LogP6) / ((1 : Rat) - (q11EdgeS000G026082P01LogY ^ 2))))) + ((q11EdgeS000G026082P01LogUp - q11EdgeS000G026082P01LogDown) / q11EdgeS000G026082P01LogDown)) + ((q11EdgeS000G026082P01LogK : Rat) * L2.hi))) = q11EdgeS000G026082P01LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS000G026082P01LogValue : QI := ⟨((389484280411 : Rat) / 274877906944), ((778968560823 : Rat) / 549755813888)⟩
theorem q11EdgeS000G026082P01LogValue_exact : logI q11EdgeS000G026082P01LogArgument = q11EdgeS000G026082P01LogValue := by
  refine q11LogI082_exact q11EdgeS000G026082P01LogArgument q11EdgeS000G026082P01LogK q11EdgeS000G026082P01LogPositive q11EdgeS000G026082P01LogValue q11EdgeS000G026082P01LogK_exact q11EdgeS000G026082P01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G026082P01LogArgument = N3.frac (41278712817527894992034437930977029623009) (10008266295855922497567379151601006250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (10008266295855922497567379151601006250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10008266295855922497567379151601006249999 rfl
  have hInt7 : (0 : Int) * 10008266295855922497567379151601006250000 < (41278712817527894992034437930977029623009 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 41278712817527894992034437930977029623008 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G026082P01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G026082P01LogPositive.lo = N3.frac (389484280411) (274877906944) := rfl
  have hBridge10 : q11EdgeS000G026082P01LogPositive.hi = N3.frac (778968560823) (549755813888) := rfl
  have hBridge11 : q11EdgeS000G026082P01LogValue.lo = N3.frac (389484280411) (274877906944) := rfl
  have hBridge12 : q11EdgeS000G026082P01LogValue.hi = N3.frac (778968560823) (549755813888) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (389484280411 : Int) * 274877906944 = (389484280411 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS000G026082P01LogPositive.lo = q11EdgeS000G026082P01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (778968560823 : Int) * 549755813888 = (778968560823 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS000G026082P01LogPositive.hi = q11EdgeS000G026082P01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G026082P01AtanMagnitude : Rat := ((203118297191201823247 : Rat) / 4655122305000000000)
def q11EdgeS000G026082P01AtanReduced : Rat := ((4655122305000000000 : Rat) / 203118297191201823247)
def q11EdgeS000G026082P01AtanRatio : Rat := ((4655122305000000000 : Rat) / 203118297191201823247)
def q11EdgeS000G026082P01AtanDown : Rat := ((25198916955 : Rat) / 1099511627776)
def q11EdgeS000G026082P01AtanUp : Rat := ((6299729239 : Rat) / 274877906944)
def q11EdgeS000G026082P01AtanIndex : Nat := 0
theorem q11EdgeS000G026082P01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G026082P01AtanArgument = q11EdgeS000G026082P01AtanMagnitude := by
  have hBridge1 : q11EdgeS000G026082P01AtanArgument = N3.frac (203118297191201823247) (4655122305000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (4655122305000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4655122304999999999 rfl
  have hInt5 : (0 : Int) * 4655122305000000000 ≤ (203118297191201823247 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 203118297191201823247 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G026082P01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G026082P01AtanMagnitude = N3.frac (203118297191201823247) (4655122305000000000) := rfl
  have hInt8 : (4655122305000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4655122305000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (203118297191201823247 : Int) * 4655122305000000000 = (203118297191201823247 : Int) * 4655122305000000000 := rfl
  have hBridge11 : q11EdgeS000G026082P01AtanArgument = q11EdgeS000G026082P01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G026082P01AtanReduced_exact : q11AtanPArg082 q11EdgeS000G026082P01AtanMagnitude = q11EdgeS000G026082P01AtanReduced := by
  have hBridge1 : q11EdgeS000G026082P01AtanMagnitude = N3.frac (203118297191201823247) (4655122305000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (4655122305000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4655122304999999999 rfl
  have hInt5 : (1 : Int) * 4655122305000000000 < (203118297191201823247 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 198463174886201823246 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G026082P01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4655122305000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (203118297191201823247 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (203118297191201823247 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 4655122305000000000 * (203118297191201823247 : Int) = (4655122305000000000 : Int) * 1 * (203118297191201823247 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G026082P01AtanMagnitude) = N3.frac (4655122305000000000) (203118297191201823247) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G026082P01AtanReduced = N3.frac (4655122305000000000) (203118297191201823247) := rfl
  have hInt14 : (203118297191201823247 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (203118297191201823247 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (4655122305000000000 : Int) * 203118297191201823247 = (4655122305000000000 : Int) * 203118297191201823247 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G026082P01AtanMagnitude) = q11EdgeS000G026082P01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G026082P01AtanIndex_exact : atIdx q11EdgeS000G026082P01AtanReduced = q11EdgeS000G026082P01AtanIndex := by
  have hBridge1 : q11EdgeS000G026082P01AtanReduced = N3.frac (4655122305000000000) (203118297191201823247) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (203118297191201823247 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 203118297191201823246 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (4655122305000000000 : Int) * 8 < (1 : Int) * 203118297191201823247 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 165877318751201823246 rfl
  have hBridge13 : q11EdgeS000G026082P01AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G026082P01AtanIndex]
theorem q11EdgeS000G026082P01AtanRatio_exact : (q11EdgeS000G026082P01AtanReduced - (q11EdgeS000G026082P01AtanIndex : Rat) / 4) / (1 + q11EdgeS000G026082P01AtanReduced * ((q11EdgeS000G026082P01AtanIndex : Rat) / 4)) = q11EdgeS000G026082P01AtanRatio := by
  have hBridge1 : q11EdgeS000G026082P01AtanReduced = N3.frac (4655122305000000000) (203118297191201823247) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G026082P01AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G026082P01AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G026082P01AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G026082P01AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (203118297191201823247 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (203118297191201823247 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((4655122305000000000 : Int) * 1 - (0 : Int) * 203118297191201823247) * (203118297191201823247 : Int) = (4655122305000000000 : Int) * 203118297191201823247 * 1 := rfl
  have hBridge16 : (q11EdgeS000G026082P01AtanReduced - ((q11EdgeS000G026082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (4655122305000000000) (203118297191201823247) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (203118297191201823247 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4655122305000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 203118297191201823247 * 1 := rfl
  have hBridge22 : (q11EdgeS000G026082P01AtanReduced * ((q11EdgeS000G026082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G026082P01AtanReduced * ((q11EdgeS000G026082P01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (203118297191201823247 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (203118297191201823247 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (4655122305000000000 : Int) * 1 * (203118297191201823247 : Int) = (4655122305000000000 : Int) * 203118297191201823247 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G026082P01AtanReduced - ((q11EdgeS000G026082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G026082P01AtanReduced * ((q11EdgeS000G026082P01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (4655122305000000000) (203118297191201823247) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G026082P01AtanRatio = N3.frac (4655122305000000000) (203118297191201823247) := rfl
  have hInt35 : (203118297191201823247 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (203118297191201823247 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (4655122305000000000 : Int) * 203118297191201823247 = (4655122305000000000 : Int) * 203118297191201823247 := rfl
  have hBridge38 : ((q11EdgeS000G026082P01AtanReduced - ((q11EdgeS000G026082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G026082P01AtanReduced * ((q11EdgeS000G026082P01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G026082P01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G026082P01AtanDown_exact : rdn q11EdgeS000G026082P01AtanRatio = q11EdgeS000G026082P01AtanDown := by
  have hBridge1 : q11EdgeS000G026082P01AtanRatio = N3.frac (4655122305000000000) (203118297191201823247) := rfl
  have hInt2 : 0 < (203118297191201823247 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (25198916955 : Int) * 203118297191201823247 ≤ (4655122305000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 104810643034258547115 rfl
  have hInt4 : (4655122305000000000 : Int) * 1099511627776 < ((25198916955 : Int)+1) * 203118297191201823247 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 98307654156943276131 rfl
  have hBridge5 : (rdn q11EdgeS000G026082P01AtanRatio) = N3.frac (25198916955) 1099511627776 := root129_rdn_cert (25198916955 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G026082P01AtanDown = N3.frac (25198916955) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (25198916955 : Int) * 1099511627776 = (25198916955 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G026082P01AtanRatio) = q11EdgeS000G026082P01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G026082P01AtanUp_exact : rup q11EdgeS000G026082P01AtanRatio = q11EdgeS000G026082P01AtanUp := by
  have hBridge1 : q11EdgeS000G026082P01AtanRatio = N3.frac (4655122305000000000) (203118297191201823247) := rfl
  have hInt2 : 0 < (203118297191201823247 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((25198916956 : Int)-1) * 203118297191201823247 < (4655122305000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 104810643034258547114 rfl
  have hInt4 : (4655122305000000000 : Int) * 1099511627776 ≤ (25198916956 : Int) * 203118297191201823247 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 98307654156943276132 rfl
  have hBridge5 : (rup q11EdgeS000G026082P01AtanRatio) = N3.frac (25198916956) 1099511627776 := root129_rup_cert (25198916956 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G026082P01AtanUp = N3.frac (6299729239) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (25198916956 : Int) * 274877906944 = (6299729239 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G026082P01AtanRatio) = q11EdgeS000G026082P01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G026082P01AtanH0 : Rat := ((198798439350459396362196107211263021351570896303544245662929869573902370304450847766243412701470947198887897127636136996977 : Rat) / (77 * 2 ^ 400))
def q11EdgeS000G026082P01AtanH1 : Rat := ((164419188402590034865369868148105521851831669047312089753857883834682017664811886658237720843591797 : Rat) / (231 * 2 ^ 320))
def q11EdgeS000G026082P01AtanH2 : Rat := ((135996203058501716413434060549675837251179104361831244399663228995217023877 : Rat) / (385 * 2 ^ 240))
def q11EdgeS000G026082P01AtanH3 : Rat := ((16069953158603325263901751115883576478720806517911 : Rat) / (77 * 2 ^ 160))
def q11EdgeS000G026082P01AtanH4 : Rat := ((13292469147019576043519711 : Rat) / (99 * 2 ^ 80))
def q11EdgeS000G026082P01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G026082P01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G026082P01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G026082P01AtanP1 : Rat := ((634985415704986472025 : Rat) / (1 * 2 ^ 80))
def q11EdgeS000G026082P01AtanP2 : Rat := ((403206478158034480513366956488256107600625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS000G026082P01AtanP3 : Rat := ((256030233148123072727347678738404428619934876526398406435015625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS000G026082P01AtanP4 : Rat := ((162575464028605536605683541925547747314428065854492678753076666504313097894500390625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS000G026082P01AtanP5 : Rat := ((103233048609635161356211566160286669216465322479147173759887230197381046989698137089320020411703134765625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS000G026082P01AtanP6 : Rat := ((65551480285882258668057987992996793518225332221084155711326995879817088914588681016256801415248309382198899359426093994140625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS000G026082P01AtanH6_exact : hsum (-q11EdgeS000G026082P01AtanDown ^ 2) 6 0 = q11EdgeS000G026082P01AtanH6 := by
  have hBridge1 : q11EdgeS000G026082P01AtanDown = N3.frac (25198916955) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (25198916955 : Int) * (25198916955 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (634985415704986472025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G026082P01AtanDown * q11EdgeS000G026082P01AtanDown) = N3.frac (634985415704986472025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G026082P01AtanDown ^ 2) = (q11EdgeS000G026082P01AtanDown * q11EdgeS000G026082P01AtanDown) := pow_two q11EdgeS000G026082P01AtanDown
  have hBridge8 : (q11EdgeS000G026082P01AtanDown ^ 2) = N3.frac (634985415704986472025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G026082P01AtanDown ^ 2)) = N3.frac (-634985415704986472025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (634985415704986472025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G026082P01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G026082P01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G026082P01AtanH5_exact : hsum (-q11EdgeS000G026082P01AtanDown ^ 2) 5 1 = q11EdgeS000G026082P01AtanH5 := by
  have hBridge1 : q11EdgeS000G026082P01AtanDown = N3.frac (25198916955) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (25198916955 : Int) * (25198916955 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (634985415704986472025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G026082P01AtanDown * q11EdgeS000G026082P01AtanDown) = N3.frac (634985415704986472025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G026082P01AtanDown ^ 2) = (q11EdgeS000G026082P01AtanDown * q11EdgeS000G026082P01AtanDown) := pow_two q11EdgeS000G026082P01AtanDown
  have hBridge8 : (q11EdgeS000G026082P01AtanDown ^ 2) = N3.frac (634985415704986472025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G026082P01AtanDown ^ 2)) = N3.frac (-634985415704986472025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (634985415704986472025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G026082P01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G026082P01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-634985415704986472025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G026082P01AtanDown ^ 2)) * q11EdgeS000G026082P01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G026082P01AtanDown ^ 2)) * q11EdgeS000G026082P01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G026082P01AtanDown ^ 2)) * q11EdgeS000G026082P01AtanH6)) = q11EdgeS000G026082P01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G026082P01AtanDown ^ 2) 5 0 q11EdgeS000G026082P01AtanH6 q11EdgeS000G026082P01AtanH5 q11EdgeS000G026082P01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_4bc4223f4b7230e1 : q11EdgeS000G026082P01AtanH4 = N3.frac (13292469147019576043519711) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G026082P01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G026082P01AtanH4_exact : hsum (-q11EdgeS000G026082P01AtanDown ^ 2) 4 2 = q11EdgeS000G026082P01AtanH4 := by
  have hBridge1 : q11EdgeS000G026082P01AtanDown = N3.frac (25198916955) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (25198916955 : Int) * (25198916955 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (634985415704986472025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G026082P01AtanDown * q11EdgeS000G026082P01AtanDown) = N3.frac (634985415704986472025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G026082P01AtanDown ^ 2) = (q11EdgeS000G026082P01AtanDown * q11EdgeS000G026082P01AtanDown) := pow_two q11EdgeS000G026082P01AtanDown
  have hBridge8 : (q11EdgeS000G026082P01AtanDown ^ 2) = N3.frac (634985415704986472025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G026082P01AtanDown ^ 2)) = N3.frac (-634985415704986472025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (634985415704986472025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G026082P01AtanH4 = N3.frac (13292469147019576043519711) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_4bc4223f4b7230e1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G026082P01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-634985415704986472025 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-634985415704986472025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G026082P01AtanDown ^ 2)) * q11EdgeS000G026082P01AtanH5) = N3.frac (-634985415704986472025) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-634985415704986472025 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13292469147019576043519711 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G026082P01AtanDown ^ 2)) * q11EdgeS000G026082P01AtanH5)) = N3.frac (13292469147019576043519711) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13292469147019576043519711 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13292469147019576043519711 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G026082P01AtanDown ^ 2)) * q11EdgeS000G026082P01AtanH5)) = q11EdgeS000G026082P01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G026082P01AtanDown ^ 2) 4 1 q11EdgeS000G026082P01AtanH5 q11EdgeS000G026082P01AtanH4 q11EdgeS000G026082P01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_6b05b09df610ef99 : q11EdgeS000G026082P01AtanH3 = N3.frac (16069953158603325263901751115883576478720806517911) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G026082P01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G026082P01AtanH3_exact : hsum (-q11EdgeS000G026082P01AtanDown ^ 2) 3 3 = q11EdgeS000G026082P01AtanH3 := by
  have hBridge1 : q11EdgeS000G026082P01AtanDown = N3.frac (25198916955) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (25198916955 : Int) * (25198916955 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (634985415704986472025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G026082P01AtanDown * q11EdgeS000G026082P01AtanDown) = N3.frac (634985415704986472025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G026082P01AtanDown ^ 2) = (q11EdgeS000G026082P01AtanDown * q11EdgeS000G026082P01AtanDown) := pow_two q11EdgeS000G026082P01AtanDown
  have hBridge8 : (q11EdgeS000G026082P01AtanDown ^ 2) = N3.frac (634985415704986472025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G026082P01AtanDown ^ 2)) = N3.frac (-634985415704986472025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (634985415704986472025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G026082P01AtanH3 = N3.frac (16069953158603325263901751115883576478720806517911) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_6b05b09df610ef99
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G026082P01AtanH4 = N3.frac (13292469147019576043519711) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_4bc4223f4b7230e1
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-634985415704986472025 : Int) * (13292469147019576043519711 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-937836005229548048397434856505248213493064975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G026082P01AtanDown ^ 2)) * q11EdgeS000G026082P01AtanH4) = N3.frac (-937836005229548048397434856505248213493064975) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-937836005229548048397434856505248213493064975 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16069953158603325263901751115883576478720806517911 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G026082P01AtanDown ^ 2)) * q11EdgeS000G026082P01AtanH4)) = N3.frac (16069953158603325263901751115883576478720806517911) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16069953158603325263901751115883576478720806517911 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16069953158603325263901751115883576478720806517911 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G026082P01AtanDown ^ 2)) * q11EdgeS000G026082P01AtanH4)) = q11EdgeS000G026082P01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G026082P01AtanDown ^ 2) 3 2 q11EdgeS000G026082P01AtanH4 q11EdgeS000G026082P01AtanH3 q11EdgeS000G026082P01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_88e4ecd31b5a6aee : q11EdgeS000G026082P01AtanH2 = N3.frac (135996203058501716413434060549675837251179104361831244399663228995217023877) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G026082P01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G026082P01AtanH2_exact : hsum (-q11EdgeS000G026082P01AtanDown ^ 2) 2 4 = q11EdgeS000G026082P01AtanH2 := by
  have hBridge1 : q11EdgeS000G026082P01AtanDown = N3.frac (25198916955) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (25198916955 : Int) * (25198916955 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (634985415704986472025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G026082P01AtanDown * q11EdgeS000G026082P01AtanDown) = N3.frac (634985415704986472025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G026082P01AtanDown ^ 2) = (q11EdgeS000G026082P01AtanDown * q11EdgeS000G026082P01AtanDown) := pow_two q11EdgeS000G026082P01AtanDown
  have hBridge8 : (q11EdgeS000G026082P01AtanDown ^ 2) = N3.frac (634985415704986472025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G026082P01AtanDown ^ 2)) = N3.frac (-634985415704986472025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (634985415704986472025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G026082P01AtanH2 = N3.frac (135996203058501716413434060549675837251179104361831244399663228995217023877) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_88e4ecd31b5a6aee
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G026082P01AtanH3 = N3.frac (16069953158603325263901751115883576478720806517911) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_6b05b09df610ef99
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-634985415704986472025 : Int) * (16069953158603325263901751115883576478720806517911 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-10204185886775392895969401505777693507431139518283075140089700862939775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G026082P01AtanDown ^ 2)) * q11EdgeS000G026082P01AtanH3) = N3.frac (-10204185886775392895969401505777693507431139518283075140089700862939775) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-10204185886775392895969401505777693507431139518283075140089700862939775 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (135996203058501716413434060549675837251179104361831244399663228995217023877 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G026082P01AtanDown ^ 2)) * q11EdgeS000G026082P01AtanH3)) = N3.frac (135996203058501716413434060549675837251179104361831244399663228995217023877) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (135996203058501716413434060549675837251179104361831244399663228995217023877 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (135996203058501716413434060549675837251179104361831244399663228995217023877 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G026082P01AtanDown ^ 2)) * q11EdgeS000G026082P01AtanH3)) = q11EdgeS000G026082P01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G026082P01AtanDown ^ 2) 2 3 q11EdgeS000G026082P01AtanH3 q11EdgeS000G026082P01AtanH2 q11EdgeS000G026082P01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_e3b053e14e06f4c0 : q11EdgeS000G026082P01AtanH1 = N3.frac (164419188402590034865369868148105521851831669047312089753857883834682017664811886658237720843591797) (((231 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G026082P01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G026082P01AtanH1_exact : hsum (-q11EdgeS000G026082P01AtanDown ^ 2) 1 5 = q11EdgeS000G026082P01AtanH1 := by
  have hBridge1 : q11EdgeS000G026082P01AtanDown = N3.frac (25198916955) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (25198916955 : Int) * (25198916955 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (634985415704986472025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G026082P01AtanDown * q11EdgeS000G026082P01AtanDown) = N3.frac (634985415704986472025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G026082P01AtanDown ^ 2) = (q11EdgeS000G026082P01AtanDown * q11EdgeS000G026082P01AtanDown) := pow_two q11EdgeS000G026082P01AtanDown
  have hBridge8 : (q11EdgeS000G026082P01AtanDown ^ 2) = N3.frac (634985415704986472025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G026082P01AtanDown ^ 2)) = N3.frac (-634985415704986472025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (634985415704986472025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G026082P01AtanH1 = N3.frac (164419188402590034865369868148105521851831669047312089753857883834682017664811886658237720843591797) (((231 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_e3b053e14e06f4c0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G026082P01AtanH2 = N3.frac (135996203058501716413434060549675837251179104361831244399663228995217023877) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_88e4ecd31b5a6aee
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((77 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-634985415704986472025 : Int) * (135996203058501716413434060549675837251179104361831244399663228995217023877 : Int) * (((77 * 2 ^ 320 : Nat) : Int) : Int) = (-17271121106680493015601075649996990858859724716724510688106655876300406765811897843453283508185 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G026082P01AtanDown ^ 2)) * q11EdgeS000G026082P01AtanH2) = N3.frac (-17271121106680493015601075649996990858859724716724510688106655876300406765811897843453283508185) (((77 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 320 : Nat) : Int) + (-17271121106680493015601075649996990858859724716724510688106655876300406765811897843453283508185 : Int) * 3) * (((231 * 2 ^ 320 : Nat) : Int) : Int) = (164419188402590034865369868148105521851831669047312089753857883834682017664811886658237720843591797 : Int) * 3 * ((77 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G026082P01AtanDown ^ 2)) * q11EdgeS000G026082P01AtanH2)) = N3.frac (164419188402590034865369868148105521851831669047312089753857883834682017664811886658237720843591797) (((231 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt31 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt32 : (164419188402590034865369868148105521851831669047312089753857883834682017664811886658237720843591797 : Int) * ((231 * 2 ^ 320 : Nat) : Int) = (164419188402590034865369868148105521851831669047312089753857883834682017664811886658237720843591797 : Int) * ((231 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G026082P01AtanDown ^ 2)) * q11EdgeS000G026082P01AtanH2)) = q11EdgeS000G026082P01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G026082P01AtanDown ^ 2) 1 4 q11EdgeS000G026082P01AtanH2 q11EdgeS000G026082P01AtanH1 q11EdgeS000G026082P01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_de31983690d9b19a : q11EdgeS000G026082P01AtanH0 = N3.frac (198798439350459396362196107211263021351570896303544245662929869573902370304450847766243412701470947198887897127636136996977) (((77 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G026082P01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G026082P01AtanH0_exact : hsum (-q11EdgeS000G026082P01AtanDown ^ 2) 0 6 = q11EdgeS000G026082P01AtanH0 := by
  have hBridge1 : q11EdgeS000G026082P01AtanDown = N3.frac (25198916955) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (25198916955 : Int) * (25198916955 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (634985415704986472025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G026082P01AtanDown * q11EdgeS000G026082P01AtanDown) = N3.frac (634985415704986472025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G026082P01AtanDown ^ 2) = (q11EdgeS000G026082P01AtanDown * q11EdgeS000G026082P01AtanDown) := pow_two q11EdgeS000G026082P01AtanDown
  have hBridge8 : (q11EdgeS000G026082P01AtanDown ^ 2) = N3.frac (634985415704986472025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G026082P01AtanDown ^ 2)) = N3.frac (-634985415704986472025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (634985415704986472025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G026082P01AtanH0 = N3.frac (198798439350459396362196107211263021351570896303544245662929869573902370304450847766243412701470947198887897127636136996977) (((77 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_de31983690d9b19a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G026082P01AtanH1 = N3.frac (164419188402590034865369868148105521851831669047312089753857883834682017664811886658237720843591797) (((231 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_e3b053e14e06f4c0
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt22 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-634985415704986472025 : Int) * (164419188402590034865369868148105521851831669047312089753857883834682017664811886658237720843591797 : Int) * (((77 * 2 ^ 400 : Nat) : Int) : Int) = (-34801262232565041309669032968892971816449744305964825030900879727496590845924220239279501099665821676647114265419992975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((231 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G026082P01AtanDown ^ 2)) * q11EdgeS000G026082P01AtanH1) = N3.frac (-34801262232565041309669032968892971816449744305964825030900879727496590845924220239279501099665821676647114265419992975) (((77 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 400 : Nat) : Int) + (-34801262232565041309669032968892971816449744305964825030900879727496590845924220239279501099665821676647114265419992975 : Int) * 1) * (((77 * 2 ^ 400 : Nat) : Int) : Int) = (198798439350459396362196107211263021351570896303544245662929869573902370304450847766243412701470947198887897127636136996977 : Int) * 1 * ((77 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G026082P01AtanDown ^ 2)) * q11EdgeS000G026082P01AtanH1)) = N3.frac (198798439350459396362196107211263021351570896303544245662929869573902370304450847766243412701470947198887897127636136996977) (((77 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (198798439350459396362196107211263021351570896303544245662929869573902370304450847766243412701470947198887897127636136996977 : Int) * ((77 * 2 ^ 400 : Nat) : Int) = (198798439350459396362196107211263021351570896303544245662929869573902370304450847766243412701470947198887897127636136996977 : Int) * ((77 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G026082P01AtanDown ^ 2)) * q11EdgeS000G026082P01AtanH1)) = q11EdgeS000G026082P01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G026082P01AtanDown ^ 2) 0 5 q11EdgeS000G026082P01AtanH1 q11EdgeS000G026082P01AtanH0 q11EdgeS000G026082P01AtanH1_exact hBridge33
theorem q11EdgeS000G026082P01AtanP0_exact : (q11EdgeS000G026082P01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G026082P01AtanP0 := by
  have hBridge1 : q11EdgeS000G026082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G026082P01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_4a7b75dc79cf6d87 : q11EdgeS000G026082P01AtanP1 = N3.frac (634985415704986472025) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G026082P01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G026082P01AtanP1_exact : (q11EdgeS000G026082P01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G026082P01AtanP1 := by
  have hBridge1 : q11EdgeS000G026082P01AtanP1 = N3.frac (634985415704986472025) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_4a7b75dc79cf6d87
  have hBridge2 : q11EdgeS000G026082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G026082P01AtanDown = N3.frac (25198916955) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (25198916955 : Int) * (25198916955 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (634985415704986472025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G026082P01AtanDown * q11EdgeS000G026082P01AtanDown) = N3.frac (634985415704986472025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G026082P01AtanDown ^ 2) = (q11EdgeS000G026082P01AtanDown * q11EdgeS000G026082P01AtanDown) := pow_two q11EdgeS000G026082P01AtanDown
  have hBridge10 : (q11EdgeS000G026082P01AtanDown ^ 2) = N3.frac (634985415704986472025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (634985415704986472025 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (634985415704986472025 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G026082P01AtanP0 * (q11EdgeS000G026082P01AtanDown ^ 2)) = N3.frac (634985415704986472025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (634985415704986472025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (634985415704986472025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G026082P01AtanP0 * (q11EdgeS000G026082P01AtanDown ^ 2)) = q11EdgeS000G026082P01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G026082P01AtanDown ^ 2) 0 q11EdgeS000G026082P01AtanP0 q11EdgeS000G026082P01AtanP1 q11EdgeS000G026082P01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_209f88f92dd768e4 : q11EdgeS000G026082P01AtanP2 = N3.frac (403206478158034480513366956488256107600625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G026082P01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G026082P01AtanP2_exact : (q11EdgeS000G026082P01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G026082P01AtanP2 := by
  have hBridge1 : q11EdgeS000G026082P01AtanP2 = N3.frac (403206478158034480513366956488256107600625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_209f88f92dd768e4
  have hBridge2 : q11EdgeS000G026082P01AtanP1 = N3.frac (634985415704986472025) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_4a7b75dc79cf6d87
  have hBridge3 : q11EdgeS000G026082P01AtanDown = N3.frac (25198916955) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (25198916955 : Int) * (25198916955 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (634985415704986472025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G026082P01AtanDown * q11EdgeS000G026082P01AtanDown) = N3.frac (634985415704986472025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G026082P01AtanDown ^ 2) = (q11EdgeS000G026082P01AtanDown * q11EdgeS000G026082P01AtanDown) := pow_two q11EdgeS000G026082P01AtanDown
  have hBridge10 : (q11EdgeS000G026082P01AtanDown ^ 2) = N3.frac (634985415704986472025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (634985415704986472025 : Int) * (634985415704986472025 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (403206478158034480513366956488256107600625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G026082P01AtanP1 * (q11EdgeS000G026082P01AtanDown ^ 2)) = N3.frac (403206478158034480513366956488256107600625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (403206478158034480513366956488256107600625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (403206478158034480513366956488256107600625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G026082P01AtanP1 * (q11EdgeS000G026082P01AtanDown ^ 2)) = q11EdgeS000G026082P01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G026082P01AtanDown ^ 2) 1 q11EdgeS000G026082P01AtanP1 q11EdgeS000G026082P01AtanP2 q11EdgeS000G026082P01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_d3aa2bc6d3034926 : q11EdgeS000G026082P01AtanP3 = N3.frac (256030233148123072727347678738404428619934876526398406435015625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G026082P01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G026082P01AtanP3_exact : (q11EdgeS000G026082P01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G026082P01AtanP3 := by
  have hBridge1 : q11EdgeS000G026082P01AtanP3 = N3.frac (256030233148123072727347678738404428619934876526398406435015625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_d3aa2bc6d3034926
  have hBridge2 : q11EdgeS000G026082P01AtanP2 = N3.frac (403206478158034480513366956488256107600625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_209f88f92dd768e4
  have hBridge3 : q11EdgeS000G026082P01AtanDown = N3.frac (25198916955) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (25198916955 : Int) * (25198916955 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (634985415704986472025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G026082P01AtanDown * q11EdgeS000G026082P01AtanDown) = N3.frac (634985415704986472025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G026082P01AtanDown ^ 2) = (q11EdgeS000G026082P01AtanDown * q11EdgeS000G026082P01AtanDown) := pow_two q11EdgeS000G026082P01AtanDown
  have hBridge10 : (q11EdgeS000G026082P01AtanDown ^ 2) = N3.frac (634985415704986472025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (403206478158034480513366956488256107600625 : Int) * (634985415704986472025 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (256030233148123072727347678738404428619934876526398406435015625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G026082P01AtanP2 * (q11EdgeS000G026082P01AtanDown ^ 2)) = N3.frac (256030233148123072727347678738404428619934876526398406435015625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (256030233148123072727347678738404428619934876526398406435015625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (256030233148123072727347678738404428619934876526398406435015625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G026082P01AtanP2 * (q11EdgeS000G026082P01AtanDown ^ 2)) = q11EdgeS000G026082P01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G026082P01AtanDown ^ 2) 2 q11EdgeS000G026082P01AtanP2 q11EdgeS000G026082P01AtanP3 q11EdgeS000G026082P01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_be047cb1c7624b2c : q11EdgeS000G026082P01AtanP4 = N3.frac (162575464028605536605683541925547747314428065854492678753076666504313097894500390625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G026082P01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G026082P01AtanP4_exact : (q11EdgeS000G026082P01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G026082P01AtanP4 := by
  have hBridge1 : q11EdgeS000G026082P01AtanP4 = N3.frac (162575464028605536605683541925547747314428065854492678753076666504313097894500390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_be047cb1c7624b2c
  have hBridge2 : q11EdgeS000G026082P01AtanP3 = N3.frac (256030233148123072727347678738404428619934876526398406435015625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_d3aa2bc6d3034926
  have hBridge3 : q11EdgeS000G026082P01AtanDown = N3.frac (25198916955) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (25198916955 : Int) * (25198916955 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (634985415704986472025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G026082P01AtanDown * q11EdgeS000G026082P01AtanDown) = N3.frac (634985415704986472025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G026082P01AtanDown ^ 2) = (q11EdgeS000G026082P01AtanDown * q11EdgeS000G026082P01AtanDown) := pow_two q11EdgeS000G026082P01AtanDown
  have hBridge10 : (q11EdgeS000G026082P01AtanDown ^ 2) = N3.frac (634985415704986472025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (256030233148123072727347678738404428619934876526398406435015625 : Int) * (634985415704986472025 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (162575464028605536605683541925547747314428065854492678753076666504313097894500390625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G026082P01AtanP3 * (q11EdgeS000G026082P01AtanDown ^ 2)) = N3.frac (162575464028605536605683541925547747314428065854492678753076666504313097894500390625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (162575464028605536605683541925547747314428065854492678753076666504313097894500390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (162575464028605536605683541925547747314428065854492678753076666504313097894500390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G026082P01AtanP3 * (q11EdgeS000G026082P01AtanDown ^ 2)) = q11EdgeS000G026082P01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G026082P01AtanDown ^ 2) 3 q11EdgeS000G026082P01AtanP3 q11EdgeS000G026082P01AtanP4 q11EdgeS000G026082P01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_f829231d6d10c8bb : q11EdgeS000G026082P01AtanP5 = N3.frac (103233048609635161356211566160286669216465322479147173759887230197381046989698137089320020411703134765625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G026082P01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G026082P01AtanP5_exact : (q11EdgeS000G026082P01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G026082P01AtanP5 := by
  have hBridge1 : q11EdgeS000G026082P01AtanP5 = N3.frac (103233048609635161356211566160286669216465322479147173759887230197381046989698137089320020411703134765625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_f829231d6d10c8bb
  have hBridge2 : q11EdgeS000G026082P01AtanP4 = N3.frac (162575464028605536605683541925547747314428065854492678753076666504313097894500390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_be047cb1c7624b2c
  have hBridge3 : q11EdgeS000G026082P01AtanDown = N3.frac (25198916955) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (25198916955 : Int) * (25198916955 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (634985415704986472025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G026082P01AtanDown * q11EdgeS000G026082P01AtanDown) = N3.frac (634985415704986472025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G026082P01AtanDown ^ 2) = (q11EdgeS000G026082P01AtanDown * q11EdgeS000G026082P01AtanDown) := pow_two q11EdgeS000G026082P01AtanDown
  have hBridge10 : (q11EdgeS000G026082P01AtanDown ^ 2) = N3.frac (634985415704986472025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (162575464028605536605683541925547747314428065854492678753076666504313097894500390625 : Int) * (634985415704986472025 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (103233048609635161356211566160286669216465322479147173759887230197381046989698137089320020411703134765625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G026082P01AtanP4 * (q11EdgeS000G026082P01AtanDown ^ 2)) = N3.frac (103233048609635161356211566160286669216465322479147173759887230197381046989698137089320020411703134765625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (103233048609635161356211566160286669216465322479147173759887230197381046989698137089320020411703134765625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (103233048609635161356211566160286669216465322479147173759887230197381046989698137089320020411703134765625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G026082P01AtanP4 * (q11EdgeS000G026082P01AtanDown ^ 2)) = q11EdgeS000G026082P01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G026082P01AtanDown ^ 2) 4 q11EdgeS000G026082P01AtanP4 q11EdgeS000G026082P01AtanP5 q11EdgeS000G026082P01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_ca1b4aa196fca5b6 : q11EdgeS000G026082P01AtanP6 = N3.frac (65551480285882258668057987992996793518225332221084155711326995879817088914588681016256801415248309382198899359426093994140625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS000G026082P01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G026082P01AtanP6_exact : (q11EdgeS000G026082P01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G026082P01AtanP6 := by
  have hBridge1 : q11EdgeS000G026082P01AtanP6 = N3.frac (65551480285882258668057987992996793518225332221084155711326995879817088914588681016256801415248309382198899359426093994140625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_ca1b4aa196fca5b6
  have hBridge2 : q11EdgeS000G026082P01AtanP5 = N3.frac (103233048609635161356211566160286669216465322479147173759887230197381046989698137089320020411703134765625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_f829231d6d10c8bb
  have hBridge3 : q11EdgeS000G026082P01AtanDown = N3.frac (25198916955) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (25198916955 : Int) * (25198916955 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (634985415704986472025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G026082P01AtanDown * q11EdgeS000G026082P01AtanDown) = N3.frac (634985415704986472025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G026082P01AtanDown ^ 2) = (q11EdgeS000G026082P01AtanDown * q11EdgeS000G026082P01AtanDown) := pow_two q11EdgeS000G026082P01AtanDown
  have hBridge10 : (q11EdgeS000G026082P01AtanDown ^ 2) = N3.frac (634985415704986472025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (103233048609635161356211566160286669216465322479147173759887230197381046989698137089320020411703134765625 : Int) * (634985415704986472025 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (65551480285882258668057987992996793518225332221084155711326995879817088914588681016256801415248309382198899359426093994140625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G026082P01AtanP5 * (q11EdgeS000G026082P01AtanDown ^ 2)) = N3.frac (65551480285882258668057987992996793518225332221084155711326995879817088914588681016256801415248309382198899359426093994140625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (65551480285882258668057987992996793518225332221084155711326995879817088914588681016256801415248309382198899359426093994140625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (65551480285882258668057987992996793518225332221084155711326995879817088914588681016256801415248309382198899359426093994140625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G026082P01AtanP5 * (q11EdgeS000G026082P01AtanDown ^ 2)) = q11EdgeS000G026082P01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G026082P01AtanDown ^ 2) 5 q11EdgeS000G026082P01AtanP5 q11EdgeS000G026082P01AtanP6 q11EdgeS000G026082P01AtanP5_exact hBridge19
def q11EdgeS000G026082P01AtanSeries : QI := ⟨((78729564914108707231405623829428963257415549599664776489272319993235037535440213558866970817888813413810587057936764840467821396594446079928925068452752910705 : Rat) / (1001 * 2 ^ 520)), ((78729564917233577530526313304474137155481479282905349881582800648789976994359957429417427453188119797157535103215533965819580748831378952792722217403236095631 : Rat) / (1001 * 2 ^ 520))⟩
def q11EdgeS000G026082P01AtanShifted : QI := ⟨((78729564914108707231405623829428963257415549599664776489272319993235037535440213558866970817888813413810587057936764840467821396594446079928925068452752910705 : Rat) / (1001 * 2 ^ 520)), ((78729564917233577530526313304474137155481479282905349881582800648789976994359957429417427453188119797157535103215533965819580748831378952792722217403236095631 : Rat) / (1001 * 2 ^ 520))⟩
def q11EdgeS000G026082P01AtanPositive : QI := ⟨((507188940898781732558270923658211060315737624391522084297532328246508943951749969305533158337826422381619023885367815303338631448961106117800225042299346526248917965211968673 : Rat) / (95462799072265625 * 2 ^ 520)), ((507188940899079743414546467407021067860236843945750081115934355614497870004408945734248127825183747044188418335177276815826275966048481159771593347879464141573602728719670111 : Rat) / (95462799072265625 * 2 ^ 520))⟩
def q11EdgeS000G026082P01AtanValue : QI := ⟨((1701914319723 : Rat) / 1099511627776), ((1701914319725 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_d667ebf752b91ffe : q11EdgeS000G026082P01AtanSeries.lo = N3.frac (78729564914108707231405623829428963257415549599664776489272319993235037535440213558866970817888813413810587057936764840467821396594446079928925068452752910705) (((1001 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G026082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_bb184c8d9120e037 : q11EdgeS000G026082P01AtanSeries.hi = N3.frac (78729564917233577530526313304474137155481479282905349881582800648789976994359957429417427453188119797157535103215533965819580748831378952792722217403236095631) (((1001 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G026082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G026082P01AtanSeries_exact : atser q11EdgeS000G026082P01AtanRatio = q11EdgeS000G026082P01AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G026082P01AtanRatio q11EdgeS000G026082P01AtanDown q11EdgeS000G026082P01AtanUp q11EdgeS000G026082P01AtanH0 q11EdgeS000G026082P01AtanP6 q11EdgeS000G026082P01AtanSeries
    q11EdgeS000G026082P01AtanDown_exact q11EdgeS000G026082P01AtanUp_exact q11EdgeS000G026082P01AtanH0_exact q11EdgeS000G026082P01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G026082P01AtanDown = N3.frac (25198916955) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G026082P01AtanUp = N3.frac (6299729239) (274877906944) := rfl
  have hBridge6 : q11EdgeS000G026082P01AtanH0 = N3.frac (198798439350459396362196107211263021351570896303544245662929869573902370304450847766243412701470947198887897127636136996977) (((77 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_de31983690d9b19a
  have hBridge7 : q11EdgeS000G026082P01AtanP6 = N3.frac (65551480285882258668057987992996793518225332221084155711326995879817088914588681016256801415248309382198899359426093994140625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_ca1b4aa196fca5b6
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (25198916955 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 25198916955 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G026082P01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt14 : (((77 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt15 : (25198916955 : Int) * (198798439350459396362196107211263021351570896303544245662929869573902370304450847766243412701470947198887897127636136996977 : Int) * (((77 * 2 ^ 440 : Nat) : Int) : Int) = (5009505363975830470030408807040893515700626874747927918628288705381747064579514979740915008980158604809965988073886051643826509045035 : Int) * 1099511627776 * ((77 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G026082P01AtanDown * q11EdgeS000G026082P01AtanH0) = N3.frac (5009505363975830470030408807040893515700626874747927918628288705381747064579514979740915008980158604809965988073886051643826509045035) (((77 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (25198916955 : Int) * (65551480285882258668057987992996793518225332221084155711326995879817088914588681016256801415248309382198899359426093994140625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (1651826308001266695084222150559913321447042425616385339836017922025137984148571260911640143816768618826177420250580839018373865966796875 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G026082P01AtanDown * q11EdgeS000G026082P01AtanP6) = N3.frac (1651826308001266695084222150559913321447042425616385339836017922025137984148571260911640143816768618826177420250580839018373865966796875) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1651826308001266695084222150559913321447042425616385339836017922025137984148571260911640143816768618826177420250580839018373865966796875 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (1651826308001266695084222150559913321447042425616385339836017922025137984148571260911640143816768618826177420250580839018373865966796875 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G026082P01AtanDown * q11EdgeS000G026082P01AtanP6) / (13 : Rat)) = N3.frac (1651826308001266695084222150559913321447042425616385339836017922025137984148571260911640143816768618826177420250580839018373865966796875) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((77 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt32 : ((5009505363975830470030408807040893515700626874747927918628288705381747064579514979740915008980158604809965988073886051643826509045035 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (1651826308001266695084222150559913321447042425616385339836017922025137984148571260911640143816768618826177420250580839018373865966796875 : Int) * ((77 * 2 ^ 440 : Nat) : Int)) * (((1001 * 2 ^ 520 : Nat) : Int) : Int) = (78729564914108707231405623829428963257415549599664776489272319993235037535440213558866970817888813413810587057936764840467821396594446079928925068452752910705 : Int) * ((77 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G026082P01AtanDown * q11EdgeS000G026082P01AtanH0) - ((q11EdgeS000G026082P01AtanDown * q11EdgeS000G026082P01AtanP6) / (13 : Rat))) = N3.frac (78729564914108707231405623829428963257415549599664776489272319993235037535440213558866970817888813413810587057936764840467821396594446079928925068452752910705) (((1001 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((77 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt37 : ((5009505363975830470030408807040893515700626874747927918628288705381747064579514979740915008980158604809965988073886051643826509045035 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (1651826308001266695084222150559913321447042425616385339836017922025137984148571260911640143816768618826177420250580839018373865966796875 : Int) * ((77 * 2 ^ 440 : Nat) : Int)) * (((1001 * 2 ^ 520 : Nat) : Int) : Int) = (78729564914108707231660005080861158328458519810851003140775164526779960877774960318858842067447693387990979640084547207767052719313035529137754643811639629455 : Int) * ((77 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G026082P01AtanDown * q11EdgeS000G026082P01AtanH0) + ((q11EdgeS000G026082P01AtanDown * q11EdgeS000G026082P01AtanP6) / (13 : Rat))) = N3.frac (78729564914108707231660005080861158328458519810851003140775164526779960877774960318858842067447693387990979640084547207767052719313035529137754643811639629455) (((1001 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((6299729239 : Int) * 1099511627776 - (25198916955 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS000G026082P01AtanUp - q11EdgeS000G026082P01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt47 : ((78729564914108707231660005080861158328458519810851003140775164526779960877774960318858842067447693387990979640084547207767052719313035529137754643811639629455 : Int) * 1099511627776 + (1 : Int) * ((1001 * 2 ^ 520 : Nat) : Int)) * (((1001 * 2 ^ 520 : Nat) : Int) : Int) = (78729564917233577530526313304474137155481479282905349881582800648789976994359957429417427453188119797157535103215533965819580748831378952792722217403236095631 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G026082P01AtanDown * q11EdgeS000G026082P01AtanH0) + ((q11EdgeS000G026082P01AtanDown * q11EdgeS000G026082P01AtanP6) / (13 : Rat))) + (q11EdgeS000G026082P01AtanUp - q11EdgeS000G026082P01AtanDown)) = N3.frac (78729564917233577530526313304474137155481479282905349881582800648789976994359957429417427453188119797157535103215533965819580748831378952792722217403236095631) (((1001 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G026082P01AtanSeries.lo = N3.frac (78729564914108707231405623829428963257415549599664776489272319993235037535440213558866970817888813413810587057936764840467821396594446079928925068452752910705) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d667ebf752b91ffe
  have hBridge52 : q11EdgeS000G026082P01AtanSeries.hi = N3.frac (78729564917233577530526313304474137155481479282905349881582800648789976994359957429417427453188119797157535103215533965819580748831378952792722217403236095631) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bb184c8d9120e037
  have hInt53 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt54 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt55 : (78729564914108707231405623829428963257415549599664776489272319993235037535440213558866970817888813413810587057936764840467821396594446079928925068452752910705 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) = (78729564914108707231405623829428963257415549599664776489272319993235037535440213558866970817888813413810587057936764840467821396594446079928925068452752910705 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G026082P01AtanDown * q11EdgeS000G026082P01AtanH0) - ((q11EdgeS000G026082P01AtanDown * q11EdgeS000G026082P01AtanP6) / (13 : Rat))) = q11EdgeS000G026082P01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt58 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt59 : (78729564917233577530526313304474137155481479282905349881582800648789976994359957429417427453188119797157535103215533965819580748831378952792722217403236095631 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) = (78729564917233577530526313304474137155481479282905349881582800648789976994359957429417427453188119797157535103215533965819580748831378952792722217403236095631 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G026082P01AtanDown * q11EdgeS000G026082P01AtanH0) + ((q11EdgeS000G026082P01AtanDown * q11EdgeS000G026082P01AtanP6) / (13 : Rat))) + (q11EdgeS000G026082P01AtanUp - q11EdgeS000G026082P01AtanDown)) = q11EdgeS000G026082P01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_3acf9bbf309c8f9a : q11EdgeS000G026082P01AtanShifted.lo = N3.frac (78729564914108707231405623829428963257415549599664776489272319993235037535440213558866970817888813413810587057936764840467821396594446079928925068452752910705) (((1001 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G026082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_57a9d88903cac0cb : q11EdgeS000G026082P01AtanShifted.hi = N3.frac (78729564917233577530526313304474137155481479282905349881582800648789976994359957429417427453188119797157535103215533965819580748831378952792722217403236095631) (((1001 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G026082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G026082P01AtanShifted_exact : atanS q11EdgeS000G026082P01AtanReduced = q11EdgeS000G026082P01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G026082P01AtanReduced q11EdgeS000G026082P01AtanRatio q11EdgeS000G026082P01AtanIndex q11EdgeS000G026082P01AtanSeries q11EdgeS000G026082P01AtanShifted
    q11EdgeS000G026082P01AtanIndex_exact q11EdgeS000G026082P01AtanRatio_exact q11EdgeS000G026082P01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G026082P01AtanSeries.lo = N3.frac (78729564914108707231405623829428963257415549599664776489272319993235037535440213558866970817888813413810587057936764840467821396594446079928925068452752910705) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d667ebf752b91ffe
  have hBridge5 : q11EdgeS000G026082P01AtanSeries.hi = N3.frac (78729564917233577530526313304474137155481479282905349881582800648789976994359957429417427453188119797157535103215533965819580748831378952792722217403236095631) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bb184c8d9120e037
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt8 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt9 : ((0 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) + (78729564914108707231405623829428963257415549599664776489272319993235037535440213558866970817888813413810587057936764840467821396594446079928925068452752910705 : Int) * 1) * (((1001 * 2 ^ 520 : Nat) : Int) : Int) = (78729564914108707231405623829428963257415549599664776489272319993235037535440213558866970817888813413810587057936764840467821396594446079928925068452752910705 : Int) * 1 * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G026082P01AtanSeries.lo) = N3.frac (78729564914108707231405623829428963257415549599664776489272319993235037535440213558866970817888813413810587057936764840467821396594446079928925068452752910705) (((1001 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt13 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt14 : ((0 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) + (78729564917233577530526313304474137155481479282905349881582800648789976994359957429417427453188119797157535103215533965819580748831378952792722217403236095631 : Int) * 1) * (((1001 * 2 ^ 520 : Nat) : Int) : Int) = (78729564917233577530526313304474137155481479282905349881582800648789976994359957429417427453188119797157535103215533965819580748831378952792722217403236095631 : Int) * 1 * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G026082P01AtanSeries.hi) = N3.frac (78729564917233577530526313304474137155481479282905349881582800648789976994359957429417427453188119797157535103215533965819580748831378952792722217403236095631) (((1001 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G026082P01AtanShifted.lo = N3.frac (78729564914108707231405623829428963257415549599664776489272319993235037535440213558866970817888813413810587057936764840467821396594446079928925068452752910705) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3acf9bbf309c8f9a
  have hBridge17 : q11EdgeS000G026082P01AtanShifted.hi = N3.frac (78729564917233577530526313304474137155481479282905349881582800648789976994359957429417427453188119797157535103215533965819580748831378952792722217403236095631) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_57a9d88903cac0cb
  have hInt18 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt19 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt20 : (78729564914108707231405623829428963257415549599664776489272319993235037535440213558866970817888813413810587057936764840467821396594446079928925068452752910705 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) = (78729564914108707231405623829428963257415549599664776489272319993235037535440213558866970817888813413810587057936764840467821396594446079928925068452752910705 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G026082P01AtanSeries.lo) = q11EdgeS000G026082P01AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt23 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt24 : (78729564917233577530526313304474137155481479282905349881582800648789976994359957429417427453188119797157535103215533965819580748831378952792722217403236095631 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) = (78729564917233577530526313304474137155481479282905349881582800648789976994359957429417427453188119797157535103215533965819580748831378952792722217403236095631 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G026082P01AtanSeries.hi) = q11EdgeS000G026082P01AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G026082P01AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_4db64db4343a625a : q11EdgeS000G026082P01AtanPositive.lo = N3.frac (507188940898781732558270923658211060315737624391522084297532328246508943951749969305533158337826422381619023885367815303338631448961106117800225042299346526248917965211968673) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G026082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d714c3fea3557995 : q11EdgeS000G026082P01AtanPositive.hi = N3.frac (507188940899079743414546467407021067860236843945750081115934355614497870004408945734248127825183747044188418335177276815826275966048481159771593347879464141573602728719670111) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G026082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G026082P01AtanPositive_exact : atanP q11EdgeS000G026082P01AtanMagnitude = q11EdgeS000G026082P01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G026082P01AtanMagnitude q11EdgeS000G026082P01AtanReduced q11EdgeS000G026082P01AtanShifted q11EdgeS000G026082P01AtanPositive
    q11EdgeS000G026082P01AtanReduced_exact q11EdgeS000G026082P01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G026082P01AtanMagnitude = N3.frac (203118297191201823247) (4655122305000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (4655122305000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4655122304999999999 rfl
  have hInt7 : (1 : Int) * 4655122305000000000 < (203118297191201823247 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 198463174886201823246 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G026082P01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G026082P01AtanShifted.lo = N3.frac (78729564914108707231405623829428963257415549599664776489272319993235037535440213558866970817888813413810587057936764840467821396594446079928925068452752910705) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3acf9bbf309c8f9a
  have hBridge24 : q11EdgeS000G026082P01AtanShifted.hi = N3.frac (78729564917233577530526313304474137155481479282905349881582800648789976994359957429417427453188119797157535103215533965819580748831378952792722217403236095631) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_57a9d88903cac0cb
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt32 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) - (78729564917233577530526313304474137155481479282905349881582800648789976994359957429417427453188119797157535103215533965819580748831378952792722217403236095631 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (507188940898781732558270923658211060315737624391522084297532328246508943951749969305533158337826422381619023885367815303338631448961106117800225042299346526248917965211968673 : Int) * 100000000000000000000 * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G026082P01AtanShifted.hi) = N3.frac (507188940898781732558270923658211060315737624391522084297532328246508943951749969305533158337826422381619023885367815303338631448961106117800225042299346526248917965211968673) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt42 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) - (78729564914108707231405623829428963257415549599664776489272319993235037535440213558866970817888813413810587057936764840467821396594446079928925068452752910705 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (507188940899079743414546467407021067860236843945750081115934355614497870004408945734248127825183747044188418335177276815826275966048481159771593347879464141573602728719670111 : Int) * 200000000000000000000 * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G026082P01AtanShifted.lo) = N3.frac (507188940899079743414546467407021067860236843945750081115934355614497870004408945734248127825183747044188418335177276815826275966048481159771593347879464141573602728719670111) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G026082P01AtanPositive.lo = N3.frac (507188940898781732558270923658211060315737624391522084297532328246508943951749969305533158337826422381619023885367815303338631448961106117800225042299346526248917965211968673) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4db64db4343a625a
  have hBridge46 : q11EdgeS000G026082P01AtanPositive.hi = N3.frac (507188940899079743414546467407021067860236843945750081115934355614497870004408945734248127825183747044188418335177276815826275966048481159771593347879464141573602728719670111) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d714c3fea3557995
  have hInt47 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (507188940898781732558270923658211060315737624391522084297532328246508943951749969305533158337826422381619023885367815303338631448961106117800225042299346526248917965211968673 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (507188940898781732558270923658211060315737624391522084297532328246508943951749969305533158337826422381619023885367815303338631448961106117800225042299346526248917965211968673 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G026082P01AtanShifted.hi) = q11EdgeS000G026082P01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (507188940899079743414546467407021067860236843945750081115934355614497870004408945734248127825183747044188418335177276815826275966048481159771593347879464141573602728719670111 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (507188940899079743414546467407021067860236843945750081115934355614497870004408945734248127825183747044188418335177276815826275966048481159771593347879464141573602728719670111 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G026082P01AtanShifted.lo) = q11EdgeS000G026082P01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G026082P01AtanValue_exact : atanI q11EdgeS000G026082P01AtanArgument = q11EdgeS000G026082P01AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G026082P01AtanArgument q11EdgeS000G026082P01AtanMagnitude q11EdgeS000G026082P01AtanPositive q11EdgeS000G026082P01AtanValue
    q11EdgeS000G026082P01AtanMagnitude_exact q11EdgeS000G026082P01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G026082P01AtanArgument = N3.frac (203118297191201823247) (4655122305000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (4655122305000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4655122304999999999 rfl
  have hInt7 : (0 : Int) * 4655122305000000000 ≤ (203118297191201823247 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 203118297191201823247 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G026082P01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G026082P01AtanPositive.lo = N3.frac (507188940898781732558270923658211060315737624391522084297532328246508943951749969305533158337826422381619023885367815303338631448961106117800225042299346526248917965211968673) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4db64db4343a625a
  have hBridge10 : q11EdgeS000G026082P01AtanPositive.hi = N3.frac (507188940899079743414546467407021067860236843945750081115934355614497870004408945734248127825183747044188418335177276815826275966048481159771593347879464141573602728719670111) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d714c3fea3557995
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1701914319723 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) ≤ (507188940898781732558270923658211060315737624391522084297532328246508943951749969305533158337826422381619023885367815303338631448961106117800225042299346526248917965211968673 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 120468954204496968489699758076192586240504779169509386128406222708805817918817677429167286078717026479111073907078791967380215642880546238153531518547818488901416527748661248 rfl
  have hInt13 : (507188940898781732558270923658211060315737624391522084297532328246508943951749969305533158337826422381619023885367815303338631448961106117800225042299346526248917965211968673 : Int) * 1099511627776 < ((1701914319723 : Int)+1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 207197445645906832698620530576250088896381089639401399298871243237617175101290245514648050163105979651692683174089971140642431737362581606484654093148719111098583472251338751 rfl
  have hBridge14 : (rdn q11EdgeS000G026082P01AtanPositive.lo) = N3.frac (1701914319723) 1099511627776 := root129_rdn_cert (1701914319723 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1701914319725 : Int)-1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) < (507188940899079743414546467407021067860236843945750081115934355614497870004408945734248127825183747044188418335177276815826275966048481159771593347879464141573602728719670111 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 120468956032535859334972127634927557934452795193560783257133796463548291053121083467776242135078850416928277467223002930138747079572904047925449114026827967319828135344603135 rfl
  have hInt17 : (507188940899079743414546467407021067860236843945750081115934355614497870004408945734248127825183747044188418335177276815826275966048481159771593347879464141573602728719670111 : Int) * 1099511627776 ≤ (1701914319725 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 207197443817867941853348161017515117202433073615350002170143669482874701966986839476039094106744155713875479613945760177883900300670223796712736497669709632680171864655396864 rfl
  have hBridge18 : (rup q11EdgeS000G026082P01AtanPositive.hi) = N3.frac (1701914319725) 1099511627776 := root129_rup_cert (1701914319725 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G026082P01AtanValue.lo = N3.frac (1701914319723) (1099511627776) := rfl
  have hBridge20 : q11EdgeS000G026082P01AtanValue.hi = N3.frac (1701914319725) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1701914319723 : Int) * 1099511627776 = (1701914319723 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G026082P01AtanPositive.lo) = q11EdgeS000G026082P01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1701914319725 : Int) * 1099511627776 = (1701914319725 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G026082P01AtanPositive.hi) = q11EdgeS000G026082P01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G026082P01 : EV := ⟨⟨((-571619216379 : Rat) / 1099511627776), ((-71452402047 : Rat) / 137438953472)⟩, ⟨((389484280411 : Rat) / 549755813888), ((778968560823 : Rat) / 1099511627776)⟩, ⟨((1701914319723 : Rat) / 1099511627776), ((1701914319725 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS000G026082P01AtU_exact : edge q11EdgeS000G026082P01U q11EdgeS000G026082Y = q11EdgeS000G026082P01 := by
  refine q11Edge082_exact q11EdgeS000G026082P01U q11EdgeS000G026082Y q11EdgeS000G026082P01LogArgument q11EdgeS000G026082P01AtanArgument q11EdgeS000G026082P01LogValue q11EdgeS000G026082P01AtanValue q11EdgeS000G026082P01
    q11EdgeS000G026082P01LogArgument_exact q11EdgeS000G026082P01AtanArgument_exact q11EdgeS000G026082P01LogValue_exact q11EdgeS000G026082P01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G026082P01U = N3.frac (203118297191201823247) (100041322941352202500) := rfl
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
  have hInt18 : (0 : Int) * 100041322941352202500 ≤ (203118297191201823247 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 203118297191201823247 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G026082P01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (40016529176540881 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40016529176540880 rfl
  have hInt22 : (0 : Int) * 40016529176540881 ≤ (1862048922000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1862048922000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G026082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G026082P01LogValue.lo = N3.frac (389484280411) (274877906944) := rfl
  have hBridge25 : q11EdgeS000G026082P01LogValue.hi = N3.frac (778968560823) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (389484280411 : Int) * (549755813888 : Int) = (389484280411 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G026082P01LogValue.lo) = N3.frac (389484280411) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (778968560823 : Int) * (1099511627776 : Int) = (778968560823 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G026082P01LogValue.hi) = N3.frac (778968560823) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G026082P01AtanValue.lo = N3.frac (1701914319723) (1099511627776) := rfl
  have hBridge37 : q11EdgeS000G026082P01AtanValue.hi = N3.frac (1701914319725) (1099511627776) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((389484280411 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-160271533477 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G026082P01LogValue.lo) - (1 : Rat)) = N3.frac (-160271533477) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (100041322941352202500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (54998298916055326176648888320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (203118297191201823247 : Int) * (-160271533477 : Int) * (54998298916055326176648888320000 : Int) = (-32554080968070938084394997339819 : Int) * 100041322941352202500 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS000G026082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G026082P01LogValue.lo) - (1 : Rat))) = N3.frac (-32554080968070938084394997339819) (54998298916055326176648888320000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (40016529176540881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (343739368225345788604055552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (1862048922000000 : Int) * (1701914319723 : Int) * (343739368225345788604055552 : Int) = (24758185346691996004734375 : Int) * 40016529176540881 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS000G026082Y * q11EdgeS000G026082P01AtanValue.lo) = N3.frac (24758185346691996004734375) (343739368225345788604055552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (54998298916055326176648888320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (343739368225345788604055552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (54998298916055326176648888320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-32554080968070938084394997339819 : Int) * 343739368225345788604055552 + (24758185346691996004734375 : Int) * 54998298916055326176648888320000) * (54998298916055326176648888320000 : Int) = (-28592771312600218723637497339819 : Int) * 54998298916055326176648888320000 * 343739368225345788604055552 := rfl
  have hBridge57 : ((q11EdgeS000G026082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G026082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS000G026082Y * q11EdgeS000G026082P01AtanValue.lo)) = N3.frac (-28592771312600218723637497339819) (54998298916055326176648888320000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((778968560823 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-320543066953 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G026082P01LogValue.hi) - (1 : Rat)) = N3.frac (-320543066953) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (100041322941352202500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (109996597832110652353297776640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (203118297191201823247 : Int) * (-320543066953 : Int) * (109996597832110652353297776640000 : Int) = (-65108161935938757871598792856391 : Int) * 100041322941352202500 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS000G026082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G026082P01LogValue.hi) - (1 : Rat))) = N3.frac (-65108161935938757871598792856391) (109996597832110652353297776640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (40016529176540881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (343739368225345788604055552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (1862048922000000 : Int) * (1701914319725 : Int) * (343739368225345788604055552 : Int) = (24758185346721090519140625 : Int) * 40016529176540881 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS000G026082Y * q11EdgeS000G026082P01AtanValue.hi) = N3.frac (24758185346721090519140625) (343739368225345788604055552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (109996597832110652353297776640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (343739368225345788604055552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (109996597832110652353297776640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-65108161935938757871598792856391 : Int) * 343739368225345788604055552 + (24758185346721090519140625 : Int) * 109996597832110652353297776640000) * (109996597832110652353297776640000 : Int) = (-57185542624988008905473792856391 : Int) * 109996597832110652353297776640000 * 343739368225345788604055552 := rfl
  have hBridge77 : ((q11EdgeS000G026082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G026082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS000G026082Y * q11EdgeS000G026082P01AtanValue.hi)) = N3.frac (-57185542624988008905473792856391) (109996597832110652353297776640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (54998298916055326176648888320000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-571619216379 : Int) * 54998298916055326176648888320000 ≤ (-28592771312600218723637497339819 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29568022944985881844627282067456 rfl
  have hInt80 : (-28592771312600218723637497339819 : Int) * 1099511627776 < ((-571619216379 : Int)+1) * 54998298916055326176648888320000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25430275971069444332021606252543 rfl
  have hBridge81 : (rdn ((q11EdgeS000G026082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G026082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS000G026082Y * q11EdgeS000G026082P01AtanValue.lo))) = N3.frac (-571619216379) 1099511627776 := root129_rdn_cert (-571619216379 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (109996597832110652353297776640000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-571619216376 : Int)-1) * 109996597832110652353297776640000 < (-57185542624988008905473792856391 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 72710502007671934654067018563583 rfl
  have hInt84 : (-57185542624988008905473792856391 : Int) * 1099511627776 ≤ (-571619216376 : Int) * 109996597832110652353297776640000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 37286095824438717699230758076416 rfl
  have hBridge85 : (rup ((q11EdgeS000G026082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G026082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS000G026082Y * q11EdgeS000G026082P01AtanValue.hi))) = N3.frac (-571619216376) 1099511627776 := root129_rup_cert (-571619216376 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G026082P01.g.lo = N3.frac (-571619216379) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-571619216379 : Int) * 1099511627776 = (-571619216379 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G026082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G026082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS000G026082Y * q11EdgeS000G026082P01AtanValue.lo))) = q11EdgeS000G026082P01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G026082P01.g.hi = N3.frac (-71452402047) (137438953472) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-571619216376 : Int) * 137438953472 = (-71452402047 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G026082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G026082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS000G026082Y * q11EdgeS000G026082P01AtanValue.hi))) = q11EdgeS000G026082P01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G026082P01.l.lo = N3.frac (389484280411) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (389484280411 : Int) * 549755813888 = (389484280411 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G026082P01LogValue.lo) = q11EdgeS000G026082P01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G026082P01.l.hi = N3.frac (778968560823) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (778968560823 : Int) * 1099511627776 = (778968560823 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G026082P01LogValue.hi) = q11EdgeS000G026082P01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G026082P01.a.lo = N3.frac (1701914319723) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1701914319723 : Int) * 1099511627776 = (1701914319723 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS000G026082P01AtanValue.lo = q11EdgeS000G026082P01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G026082P01.a.hi = N3.frac (1701914319725) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1701914319725 : Int) * 1099511627776 = (1701914319725 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS000G026082P01AtanValue.hi = q11EdgeS000G026082P01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G026082P01_exact : edge (q11EdgeS000G026082X - pinnedEdge 1) q11EdgeS000G026082Y = q11EdgeS000G026082P01 := by
  rw [q11EdgeS000G026082P01U_exact]
  exact q11EdgeS000G026082P01AtU_exact

end Li2Lean.P0.Q11Data
end
