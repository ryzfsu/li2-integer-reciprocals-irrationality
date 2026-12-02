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
def q11EdgeS000G026082F04U : Rat := ((1381639493060587620869 : Rat) / 200082645882704405000)
def q11EdgeS000G026082F04LogArgument : Rat := ((1909014369439415582614813618636565684315161 : Rat) / 40033065183423689990269516606404025000000)
def q11EdgeS000G026082F04AtanArgument : Rat := ((15524039247871771021 : Rat) / 104609490000000000)
theorem q11EdgeS000G026082F04U_exact : q11EdgeS000G026082X + frequencyEdge 4 = q11EdgeS000G026082F04U := by
  have hBridge1 : q11EdgeS000G026082X = N3.frac (481267586588417798369) (200082645882704405000) := rfl
  have hBridge2 : frequencyEdge 4 = N3.frac (9) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200082645882704405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (200082645882704405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((481267586588417798369 : Int) * 2 + (9 : Int) * 200082645882704405000) * (200082645882704405000 : Int) = (1381639493060587620869 : Int) * 200082645882704405000 * 2 := rfl
  have hBridge7 : (q11EdgeS000G026082X + frequencyEdge 4) = N3.frac (1381639493060587620869) (200082645882704405000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G026082F04U = N3.frac (1381639493060587620869) (200082645882704405000) := rfl
  have hInt9 : (200082645882704405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (200082645882704405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1381639493060587620869 : Int) * 200082645882704405000 = (1381639493060587620869 : Int) * 200082645882704405000 := rfl
  have hBridge12 : (q11EdgeS000G026082X + frequencyEdge 4) = q11EdgeS000G026082F04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G026082F04LogArgument_exact : q11EdgeS000G026082F04U ^ 2 + q11EdgeS000G026082Y ^ 2 = q11EdgeS000G026082F04LogArgument := by
  have hBridge1 : q11EdgeS000G026082F04U = N3.frac (1381639493060587620869) (200082645882704405000) := rfl
  have hInt2 : (200082645882704405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (200082645882704405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (40033065183423689990269516606404025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1381639493060587620869 : Int) * (1381639493060587620869 : Int) * (40033065183423689990269516606404025000000 : Int) = (1908927688784717548562713618636565684315161 : Int) * 200082645882704405000 * 200082645882704405000 := rfl
  have hBridge6 : (q11EdgeS000G026082F04U * q11EdgeS000G026082F04U) = N3.frac (1908927688784717548562713618636565684315161) (40033065183423689990269516606404025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G026082F04U ^ 2) = (q11EdgeS000G026082F04U * q11EdgeS000G026082F04U) := pow_two q11EdgeS000G026082F04U
  have hBridge8 : (q11EdgeS000G026082F04U ^ 2) = N3.frac (1908927688784717548562713618636565684315161) (40033065183423689990269516606404025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G026082Y = N3.frac (1862048922000000) (40016529176540881) := rfl
  have hInt10 : (40016529176540881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (40016529176540881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1601322607336947599610780664256161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1862048922000000 : Int) * (1862048922000000 : Int) * (1601322607336947599610780664256161 : Int) = (3467226187921362084000000000000 : Int) * 40016529176540881 * 40016529176540881 := rfl
  have hBridge14 : (q11EdgeS000G026082Y * q11EdgeS000G026082Y) = N3.frac (3467226187921362084000000000000) (1601322607336947599610780664256161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS000G026082Y ^ 2) = (q11EdgeS000G026082Y * q11EdgeS000G026082Y) := pow_two q11EdgeS000G026082Y
  have hBridge16 : (q11EdgeS000G026082Y ^ 2) = N3.frac (3467226187921362084000000000000) (1601322607336947599610780664256161) := hBridge15.trans hBridge14
  have hInt17 : (40033065183423689990269516606404025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1601322607336947599610780664256161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (40033065183423689990269516606404025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((1908927688784717548562713618636565684315161 : Int) * 1601322607336947599610780664256161 + (3467226187921362084000000000000 : Int) * 40033065183423689990269516606404025000000) * (40033065183423689990269516606404025000000 : Int) = (1909014369439415582614813618636565684315161 : Int) * 40033065183423689990269516606404025000000 * 1601322607336947599610780664256161 := rfl
  have hBridge21 : ((q11EdgeS000G026082F04U ^ 2) + (q11EdgeS000G026082Y ^ 2)) = N3.frac (1909014369439415582614813618636565684315161) (40033065183423689990269516606404025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G026082F04LogArgument = N3.frac (1909014369439415582614813618636565684315161) (40033065183423689990269516606404025000000) := rfl
  have hInt23 : (40033065183423689990269516606404025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (40033065183423689990269516606404025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1909014369439415582614813618636565684315161 : Int) * 40033065183423689990269516606404025000000 = (1909014369439415582614813618636565684315161 : Int) * 40033065183423689990269516606404025000000 := rfl
  have hBridge26 : ((q11EdgeS000G026082F04U ^ 2) + (q11EdgeS000G026082Y ^ 2)) = q11EdgeS000G026082F04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G026082F04AtanArgument_exact : q11EdgeS000G026082F04U / q11EdgeS000G026082Y = q11EdgeS000G026082F04AtanArgument := by
  have hBridge1 : q11EdgeS000G026082F04U = N3.frac (1381639493060587620869) (200082645882704405000) := rfl
  have hBridge2 : q11EdgeS000G026082Y = N3.frac (1862048922000000) (40016529176540881) := rfl
  have hInt3 : (200082645882704405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (40016529176540881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (104609490000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1862048922000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1381639493060587620869 : Int) * 40016529176540881 * (104609490000000000 : Int) = (15524039247871771021 : Int) * 200082645882704405000 * (1862048922000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G026082F04U / q11EdgeS000G026082Y) = N3.frac (15524039247871771021) (104609490000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G026082F04AtanArgument = N3.frac (15524039247871771021) (104609490000000000) := rfl
  have hInt10 : (104609490000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (104609490000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (15524039247871771021 : Int) * 104609490000000000 = (15524039247871771021 : Int) * 104609490000000000 := rfl
  have hBridge13 : (q11EdgeS000G026082F04U / q11EdgeS000G026082Y) = q11EdgeS000G026082F04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G026082F04LogK : Int := 6
def q11EdgeS000G026082F04LogDown : Rat := ((819238221881 : Rat) / 1099511627776)
def q11EdgeS000G026082F04LogUp : Rat := ((409619110941 : Rat) / 549755813888)
def q11EdgeS000G026082F04LogY : Rat := ((-280273405895 : Rat) / 1918749849657)
theorem q11EdgeS000G026082F04LogK_exact : logRed q11EdgeS000G026082F04LogArgument = q11EdgeS000G026082F04LogK := by
  have hBridge1 : q11EdgeS000G026082F04LogArgument = N3.frac (1909014369439415582614813618636565684315161) (40033065183423689990269516606404025000000) := rfl
  have hInt2 : (40033065183423689990269516606404025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (19054455054252308671578238194409189174441 : Int) * 1909014369439415582614813618636565684315161 + (-908629612390181964221393654945126695500162 : Int) * 40033065183423689990269516606404025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G026082F04LogArgument.num = (1909014369439415582614813618636565684315161 : Int) ∧ q11EdgeS000G026082F04LogArgument.den = (40033065183423689990269516606404025000000 : Nat) := N3.canonical hInt2 (19054455054252308671578238194409189174441) (-908629612390181964221393654945126695500162) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 140 ≤ 1909014369439415582614813618636565684315161 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (1909014369439415582614813618636565684315161 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 1909014369439415582614813618636565684315161 = 140 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 134 ≤ 40033065183423689990269516606404025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (40033065183423689990269516606404025000000 : Nat) < 2 ^ (134 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 40033065183423689990269516606404025000000 = 134 := N3.log2 hInt8 hInt9
  have hBridge11 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt12 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt13 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge14 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (6 : Int) = (64 : Rat) := hBridge14
  have hBridge16 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge15.trans hBridge11
  have hInt17 : (40033065183423689990269516606404025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2562116171739116159377249062809857600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1909014369439415582614813618636565684315161 : Int) * 1 * (2562116171739116159377249062809857600000000 : Int) = (1909014369439415582614813618636565684315161 : Int) * 40033065183423689990269516606404025000000 * (64 : Int) := rfl
  have hBridge22 : (q11EdgeS000G026082F04LogArgument / pow2z (6 : Int)) = N3.frac (1909014369439415582614813618636565684315161) (2562116171739116159377249062809857600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (2562116171739116159377249062809857600000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2562116171739116159377249062809857599999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (1909014369439415582614813618636565684315161 : Int) * 3 ≤ (4 : Int) * 2562116171739116159377249062809857600000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4521421578638217889664555395329733347054517 rfl
  have hBridge42 : (q11EdgeS000G026082F04LogArgument / pow2z (6 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (2562116171739116159377249062809857600000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2562116171739116159377249062809857599999999 rfl
  have hInt45 : (2 : Int) * 2562116171739116159377249062809857600000000 ≤ (1909014369439415582614813618636565684315161 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 602810764840014429089942730289981852945483 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G026082F04LogArgument / pow2z (6 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (140 : Int) - 134 = 6 := rfl
  have he : (Nat.log2 q11EdgeS000G026082F04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G026082F04LogArgument.den : Int) = 6 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1909014369439415582614813618636565684315161 : Int) - (Nat.log2 40033065183423689990269516606404025000000 : Int)) = 6
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS000G026082F04LogArgument (6) he hBridge42 hBridge46
theorem q11EdgeS000G026082F04LogDown_exact : rdn (q11EdgeS000G026082F04LogArgument / pow2z q11EdgeS000G026082F04LogK) = q11EdgeS000G026082F04LogDown := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G026082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS000G026082F04LogK]
  have hBridge8 : pow2z q11EdgeS000G026082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G026082F04LogArgument = N3.frac (1909014369439415582614813618636565684315161) (40033065183423689990269516606404025000000) := rfl
  have hInt10 : (40033065183423689990269516606404025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2562116171739116159377249062809857600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1909014369439415582614813618636565684315161 : Int) * 1 * (2562116171739116159377249062809857600000000 : Int) = (1909014369439415582614813618636565684315161 : Int) * 40033065183423689990269516606404025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS000G026082F04LogArgument / pow2z q11EdgeS000G026082F04LogK) = N3.frac (1909014369439415582614813618636565684315161) (2562116171739116159377249062809857600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (2562116171739116159377249062809857600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (819238221881 : Int) * 2562116171739116159377249062809857600000000 ≤ (1909014369439415582614813618636565684315161 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1997710032221801736321799492891877305511936 rfl
  have hInt18 : (1909014369439415582614813618636565684315161 : Int) * 1099511627776 < ((819238221881 : Int)+1) * 2562116171739116159377249062809857600000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 564406139517314423055449569917980294488063 rfl
  have hBridge19 : (rdn (q11EdgeS000G026082F04LogArgument / pow2z q11EdgeS000G026082F04LogK)) = N3.frac (819238221881) 1099511627776 := root129_rdn_cert (819238221881 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G026082F04LogDown = N3.frac (819238221881) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (819238221881 : Int) * 1099511627776 = (819238221881 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G026082F04LogArgument / pow2z q11EdgeS000G026082F04LogK)) = q11EdgeS000G026082F04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G026082F04LogUp_exact : rup (q11EdgeS000G026082F04LogArgument / pow2z q11EdgeS000G026082F04LogK) = q11EdgeS000G026082F04LogUp := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G026082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS000G026082F04LogK]
  have hBridge8 : pow2z q11EdgeS000G026082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G026082F04LogArgument = N3.frac (1909014369439415582614813618636565684315161) (40033065183423689990269516606404025000000) := rfl
  have hInt10 : (40033065183423689990269516606404025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2562116171739116159377249062809857600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1909014369439415582614813618636565684315161 : Int) * 1 * (2562116171739116159377249062809857600000000 : Int) = (1909014369439415582614813618636565684315161 : Int) * 40033065183423689990269516606404025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS000G026082F04LogArgument / pow2z q11EdgeS000G026082F04LogK) = N3.frac (1909014369439415582614813618636565684315161) (2562116171739116159377249062809857600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (2562116171739116159377249062809857600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((819238221882 : Int)-1) * 2562116171739116159377249062809857600000000 < (1909014369439415582614813618636565684315161 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1997710032221801736321799492891877305511935 rfl
  have hInt18 : (1909014369439415582614813618636565684315161 : Int) * 1099511627776 ≤ (819238221882 : Int) * 2562116171739116159377249062809857600000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 564406139517314423055449569917980294488064 rfl
  have hBridge19 : (rup (q11EdgeS000G026082F04LogArgument / pow2z q11EdgeS000G026082F04LogK)) = N3.frac (819238221882) 1099511627776 := root129_rup_cert (819238221882 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G026082F04LogUp = N3.frac (409619110941) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (819238221882 : Int) * 549755813888 = (409619110941 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G026082F04LogArgument / pow2z q11EdgeS000G026082F04LogK)) = q11EdgeS000G026082F04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G026082F04LogY_exact : logCoordinate q11EdgeS000G026082F04LogDown = q11EdgeS000G026082F04LogY := by
  have hBridge1 : q11EdgeS000G026082F04LogDown = N3.frac (819238221881) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((819238221881 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-280273405895 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS000G026082F04LogDown - (1 : Rat)) = N3.frac (-280273405895) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((819238221881 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1918749849657 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS000G026082F04LogDown + (1 : Rat)) = N3.frac (1918749849657) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1918749849657 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1918749849657 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-280273405895 : Int) * 1099511627776 * (1918749849657 : Int) = (-280273405895 : Int) * 1099511627776 * (1918749849657 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G026082F04LogDown - (1 : Rat)) / (q11EdgeS000G026082F04LogDown + (1 : Rat))) = N3.frac (-280273405895) (1918749849657) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G026082F04LogDown = ((q11EdgeS000G026082F04LogDown - (1 : Rat)) / (q11EdgeS000G026082F04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G026082F04LogDown = N3.frac (-280273405895) (1918749849657) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G026082F04LogY = N3.frac (-280273405895) (1918749849657) := rfl
  have hInt23 : (1918749849657 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1918749849657 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-280273405895 : Int) * 1918749849657 = (-280273405895 : Int) * 1918749849657 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G026082F04LogDown = q11EdgeS000G026082F04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G026082F04LogH0 : Rat := ((2497886832858694921993990227836330269898056702754586374831996460219673627709936044207637831323078747293198072620222336161388 : Rat) / 2480019058769878365483039041218320393320228736878542267026889365182348070661898104579899723110579363246348396486280475331913)
def q11EdgeS000G026082F04LogH1 : Rat := ((227460856735152537689677975841940840493210061724029744420383201463929007001595547423450570306406419 : Rat) / 673625161579937892374111392537297105604208893605193847965500402155868246347723264909591385040986137)
def q11EdgeS000G026082F04LogH2 : Rat := ((185806362788384784843275866816929620939340761603315593163816674391166654688 : Rat) / 914853570800124551358521359501841274374596318561371892840606622580021191565)
def q11EdgeS000G026082F04LogH3 : Rat := ((50537839155601547032518321909723619401753315911837 : Rat) / 347890769299592332059635335466849142226644140838159)
def q11EdgeS000G026082F04LogH4 : Rat := ((1526095906652378219257532 : Rat) / 13499203613715453711064713)
def q11EdgeS000G026082F04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G026082F04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G026082F04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G026082F04LogP1 : Rat := ((78553182051983420751025 : Rat) / 3681600985558760103017649)
def q11EdgeS000G026082F04LogP2 : Rat := ((6170602410492050225177963056078096575038550625 : Rat) / 13554185816867233716609168914292823723116005487201)
def q11EdgeS000G026082F04LogP3 : Rat := ((484720454521789752283442843189691575125450875513681723598964983140625 : Rat) / 49901103861824975528646619609191342238614344648802103245851270322546610449)
def q11EdgeS000G026082F04LogP4 : Rat := ((38076334108370300710890476449550619896892753583031564683730367899104171968554704900687890625 : Rat) / 183715953158164879738394016146535574255693334619598322172409200587964067185742708611706741374814401)
def q11EdgeS000G026082F04LogP5 : Rat := ((2991017205086958051749326659727586965647056467573317624872958988413091405457425357638344567974032905312560556640625 : Rat) / 676368834209966826949919738514087379996426019148693345552788008686094928362335846703609015393794371794458653587167402363249)
def q11EdgeS000G026082F04LogP6 : Rat := ((234953919031810447511020448855932862618155267905231426723114008741773803313199815671205578295202731087056767065193453622399190488525390625 : Rat) / 2490120166628643486397237276392498568033614993440296552711050491163361352588548542529633242544041171357572320845666380875836224200156372138955981601)
theorem q11EdgeS000G026082F04LogH6_exact : hsum (q11EdgeS000G026082F04LogY ^ 2) 6 0 = q11EdgeS000G026082F04LogH6 := by
  have hBridge1 : q11EdgeS000G026082F04LogY = N3.frac (-280273405895) (1918749849657) := rfl
  have hInt2 : (1918749849657 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1918749849657 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3681600985558760103017649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-280273405895 : Int) * (-280273405895 : Int) * (3681600985558760103017649 : Int) = (78553182051983420751025 : Int) * 1918749849657 * 1918749849657 := rfl
  have hBridge6 : (q11EdgeS000G026082F04LogY * q11EdgeS000G026082F04LogY) = N3.frac (78553182051983420751025) (3681600985558760103017649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G026082F04LogY ^ 2) = (q11EdgeS000G026082F04LogY * q11EdgeS000G026082F04LogY) := pow_two q11EdgeS000G026082F04LogY
  have hBridge8 : (q11EdgeS000G026082F04LogY ^ 2) = N3.frac (78553182051983420751025) (3681600985558760103017649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G026082F04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G026082F04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G026082F04LogH5_exact : hsum (q11EdgeS000G026082F04LogY ^ 2) 5 1 = q11EdgeS000G026082F04LogH5 := by
  have hBridge1 : q11EdgeS000G026082F04LogY = N3.frac (-280273405895) (1918749849657) := rfl
  have hInt2 : (1918749849657 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1918749849657 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3681600985558760103017649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-280273405895 : Int) * (-280273405895 : Int) * (3681600985558760103017649 : Int) = (78553182051983420751025 : Int) * 1918749849657 * 1918749849657 := rfl
  have hBridge6 : (q11EdgeS000G026082F04LogY * q11EdgeS000G026082F04LogY) = N3.frac (78553182051983420751025) (3681600985558760103017649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G026082F04LogY ^ 2) = (q11EdgeS000G026082F04LogY * q11EdgeS000G026082F04LogY) := pow_two q11EdgeS000G026082F04LogY
  have hBridge8 : (q11EdgeS000G026082F04LogY ^ 2) = N3.frac (78553182051983420751025) (3681600985558760103017649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G026082F04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G026082F04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3681600985558760103017649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (78553182051983420751025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3681600985558760103017649 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G026082F04LogY ^ 2) * q11EdgeS000G026082F04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G026082F04LogY ^ 2) * q11EdgeS000G026082F04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G026082F04LogY ^ 2) * q11EdgeS000G026082F04LogH6)) = q11EdgeS000G026082F04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G026082F04LogY ^ 2) 5 0 q11EdgeS000G026082F04LogH6 q11EdgeS000G026082F04LogH5 q11EdgeS000G026082F04LogH6_exact hBridge32
theorem q11EdgeS000G026082F04LogH4_exact : hsum (q11EdgeS000G026082F04LogY ^ 2) 4 2 = q11EdgeS000G026082F04LogH4 := by
  have hBridge1 : q11EdgeS000G026082F04LogY = N3.frac (-280273405895) (1918749849657) := rfl
  have hInt2 : (1918749849657 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1918749849657 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3681600985558760103017649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-280273405895 : Int) * (-280273405895 : Int) * (3681600985558760103017649 : Int) = (78553182051983420751025 : Int) * 1918749849657 * 1918749849657 := rfl
  have hBridge6 : (q11EdgeS000G026082F04LogY * q11EdgeS000G026082F04LogY) = N3.frac (78553182051983420751025) (3681600985558760103017649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G026082F04LogY ^ 2) = (q11EdgeS000G026082F04LogY * q11EdgeS000G026082F04LogY) := pow_two q11EdgeS000G026082F04LogY
  have hBridge8 : (q11EdgeS000G026082F04LogY ^ 2) = N3.frac (78553182051983420751025) (3681600985558760103017649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G026082F04LogH4 = N3.frac (1526095906652378219257532) (13499203613715453711064713) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G026082F04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3681600985558760103017649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (40497610841146361133194139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (78553182051983420751025 : Int) * (1 : Int) * (40497610841146361133194139 : Int) = (78553182051983420751025 : Int) * 3681600985558760103017649 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G026082F04LogY ^ 2) * q11EdgeS000G026082F04LogH5) = N3.frac (78553182051983420751025) (40497610841146361133194139) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (40497610841146361133194139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (13499203613715453711064713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 40497610841146361133194139 + (78553182051983420751025 : Int) * 9) * (13499203613715453711064713 : Int) = (1526095906652378219257532 : Int) * 9 * 40497610841146361133194139 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G026082F04LogY ^ 2) * q11EdgeS000G026082F04LogH5)) = N3.frac (1526095906652378219257532) (13499203613715453711064713) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (13499203613715453711064713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (13499203613715453711064713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1526095906652378219257532 : Int) * 13499203613715453711064713 = (1526095906652378219257532 : Int) * 13499203613715453711064713 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G026082F04LogY ^ 2) * q11EdgeS000G026082F04LogH5)) = q11EdgeS000G026082F04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G026082F04LogY ^ 2) 4 1 q11EdgeS000G026082F04LogH5 q11EdgeS000G026082F04LogH4 q11EdgeS000G026082F04LogH5_exact hBridge32
theorem q11EdgeS000G026082F04LogH3_exact : hsum (q11EdgeS000G026082F04LogY ^ 2) 3 3 = q11EdgeS000G026082F04LogH3 := by
  have hBridge1 : q11EdgeS000G026082F04LogY = N3.frac (-280273405895) (1918749849657) := rfl
  have hInt2 : (1918749849657 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1918749849657 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3681600985558760103017649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-280273405895 : Int) * (-280273405895 : Int) * (3681600985558760103017649 : Int) = (78553182051983420751025 : Int) * 1918749849657 * 1918749849657 := rfl
  have hBridge6 : (q11EdgeS000G026082F04LogY * q11EdgeS000G026082F04LogY) = N3.frac (78553182051983420751025) (3681600985558760103017649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G026082F04LogY ^ 2) = (q11EdgeS000G026082F04LogY * q11EdgeS000G026082F04LogY) := pow_two q11EdgeS000G026082F04LogY
  have hBridge8 : (q11EdgeS000G026082F04LogY ^ 2) = N3.frac (78553182051983420751025) (3681600985558760103017649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G026082F04LogH3 = N3.frac (50537839155601547032518321909723619401753315911837) (347890769299592332059635335466849142226644140838159) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G026082F04LogH4 = N3.frac (1526095906652378219257532) (13499203613715453711064713) := rfl
  have hInt19 : (3681600985558760103017649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (13499203613715453711064713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (49698681328513190294233619352407020318092020119737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (78553182051983420751025 : Int) * (1526095906652378219257532 : Int) * (49698681328513190294233619352407020318092020119737 : Int) = (119879689584050962612100365330942726237327970300 : Int) * 3681600985558760103017649 * 13499203613715453711064713 := rfl
  have hBridge23 : ((q11EdgeS000G026082F04LogY ^ 2) * q11EdgeS000G026082F04LogH4) = N3.frac (119879689584050962612100365330942726237327970300) (49698681328513190294233619352407020318092020119737) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (49698681328513190294233619352407020318092020119737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (347890769299592332059635335466849142226644140838159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 49698681328513190294233619352407020318092020119737 + (119879689584050962612100365330942726237327970300 : Int) * 7) * (347890769299592332059635335466849142226644140838159 : Int) = (50537839155601547032518321909723619401753315911837 : Int) * 7 * 49698681328513190294233619352407020318092020119737 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G026082F04LogY ^ 2) * q11EdgeS000G026082F04LogH4)) = N3.frac (50537839155601547032518321909723619401753315911837) (347890769299592332059635335466849142226644140838159) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (347890769299592332059635335466849142226644140838159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (347890769299592332059635335466849142226644140838159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (50537839155601547032518321909723619401753315911837 : Int) * 347890769299592332059635335466849142226644140838159 = (50537839155601547032518321909723619401753315911837 : Int) * 347890769299592332059635335466849142226644140838159 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G026082F04LogY ^ 2) * q11EdgeS000G026082F04LogH4)) = q11EdgeS000G026082F04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G026082F04LogY ^ 2) 3 2 q11EdgeS000G026082F04LogH4 q11EdgeS000G026082F04LogH3 q11EdgeS000G026082F04LogH4_exact hBridge32
theorem q11EdgeS000G026082F04LogH2_exact : hsum (q11EdgeS000G026082F04LogY ^ 2) 2 4 = q11EdgeS000G026082F04LogH2 := by
  have hBridge1 : q11EdgeS000G026082F04LogY = N3.frac (-280273405895) (1918749849657) := rfl
  have hInt2 : (1918749849657 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1918749849657 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3681600985558760103017649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-280273405895 : Int) * (-280273405895 : Int) * (3681600985558760103017649 : Int) = (78553182051983420751025 : Int) * 1918749849657 * 1918749849657 := rfl
  have hBridge6 : (q11EdgeS000G026082F04LogY * q11EdgeS000G026082F04LogY) = N3.frac (78553182051983420751025) (3681600985558760103017649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G026082F04LogY ^ 2) = (q11EdgeS000G026082F04LogY * q11EdgeS000G026082F04LogY) := pow_two q11EdgeS000G026082F04LogY
  have hBridge8 : (q11EdgeS000G026082F04LogY ^ 2) = N3.frac (78553182051983420751025) (3681600985558760103017649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G026082F04LogH2 = N3.frac (185806362788384784843275866816929620939340761603315593163816674391166654688) (914853570800124551358521359501841274374596318561371892840606622580021191565) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G026082F04LogH3 = N3.frac (50537839155601547032518321909723619401753315911837) (347890769299592332059635335466849142226644140838159) := rfl
  have hInt19 : (3681600985558760103017649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (347890769299592332059635335466849142226644140838159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (182970714160024910271704271900368254874919263712274378568121324516004238313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (78553182051983420751025 : Int) * (50537839155601547032518321909723619401753315911837 : Int) * (182970714160024910271704271900368254874919263712274378568121324516004238313 : Int) = (567129725671974914314318983312273212884299578208242919139069975032483275 : Int) * 3681600985558760103017649 * 347890769299592332059635335466849142226644140838159 := rfl
  have hBridge23 : ((q11EdgeS000G026082F04LogY ^ 2) * q11EdgeS000G026082F04LogH3) = N3.frac (567129725671974914314318983312273212884299578208242919139069975032483275) (182970714160024910271704271900368254874919263712274378568121324516004238313) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (182970714160024910271704271900368254874919263712274378568121324516004238313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (914853570800124551358521359501841274374596318561371892840606622580021191565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 182970714160024910271704271900368254874919263712274378568121324516004238313 + (567129725671974914314318983312273212884299578208242919139069975032483275 : Int) * 5) * (914853570800124551358521359501841274374596318561371892840606622580021191565 : Int) = (185806362788384784843275866816929620939340761603315593163816674391166654688 : Int) * 5 * 182970714160024910271704271900368254874919263712274378568121324516004238313 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G026082F04LogY ^ 2) * q11EdgeS000G026082F04LogH3)) = N3.frac (185806362788384784843275866816929620939340761603315593163816674391166654688) (914853570800124551358521359501841274374596318561371892840606622580021191565) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (914853570800124551358521359501841274374596318561371892840606622580021191565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (914853570800124551358521359501841274374596318561371892840606622580021191565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (185806362788384784843275866816929620939340761603315593163816674391166654688 : Int) * 914853570800124551358521359501841274374596318561371892840606622580021191565 = (185806362788384784843275866816929620939340761603315593163816674391166654688 : Int) * 914853570800124551358521359501841274374596318561371892840606622580021191565 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G026082F04LogY ^ 2) * q11EdgeS000G026082F04LogH3)) = q11EdgeS000G026082F04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G026082F04LogY ^ 2) 2 3 q11EdgeS000G026082F04LogH3 q11EdgeS000G026082F04LogH2 q11EdgeS000G026082F04LogH3_exact hBridge32
theorem q11EdgeS000G026082F04LogH1_exact : hsum (q11EdgeS000G026082F04LogY ^ 2) 1 5 = q11EdgeS000G026082F04LogH1 := by
  have hBridge1 : q11EdgeS000G026082F04LogY = N3.frac (-280273405895) (1918749849657) := rfl
  have hInt2 : (1918749849657 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1918749849657 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3681600985558760103017649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-280273405895 : Int) * (-280273405895 : Int) * (3681600985558760103017649 : Int) = (78553182051983420751025 : Int) * 1918749849657 * 1918749849657 := rfl
  have hBridge6 : (q11EdgeS000G026082F04LogY * q11EdgeS000G026082F04LogY) = N3.frac (78553182051983420751025) (3681600985558760103017649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G026082F04LogY ^ 2) = (q11EdgeS000G026082F04LogY * q11EdgeS000G026082F04LogY) := pow_two q11EdgeS000G026082F04LogY
  have hBridge8 : (q11EdgeS000G026082F04LogY ^ 2) = N3.frac (78553182051983420751025) (3681600985558760103017649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G026082F04LogH1 = N3.frac (227460856735152537689677975841940840493210061724029744420383201463929007001595547423450570306406419) (673625161579937892374111392537297105604208893605193847965500402155868246347723264909591385040986137) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G026082F04LogH2 = N3.frac (185806362788384784843275866816929620939340761603315593163816674391166654688) (914853570800124551358521359501841274374596318561371892840606622580021191565) := rfl
  have hInt19 : (3681600985558760103017649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (914853570800124551358521359501841274374596318561371892840606622580021191565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (673625161579937892374111392537297105604208893605193847965500402155868246347723264909591385040986137 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (78553182051983420751025 : Int) * (185806362788384784843275866816929620939340761603315593163816674391166654688 : Int) * (673625161579937892374111392537297105604208893605193847965500402155868246347723264909591385040986137 : Int) = (2919136208506573564974178329508471958473763855631795098549734078639591552354459120253441959411040 : Int) * 3681600985558760103017649 * 914853570800124551358521359501841274374596318561371892840606622580021191565 := rfl
  have hBridge23 : ((q11EdgeS000G026082F04LogY ^ 2) * q11EdgeS000G026082F04LogH2) = N3.frac (2919136208506573564974178329508471958473763855631795098549734078639591552354459120253441959411040) (673625161579937892374111392537297105604208893605193847965500402155868246347723264909591385040986137) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (673625161579937892374111392537297105604208893605193847965500402155868246347723264909591385040986137 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (673625161579937892374111392537297105604208893605193847965500402155868246347723264909591385040986137 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 673625161579937892374111392537297105604208893605193847965500402155868246347723264909591385040986137 + (2919136208506573564974178329508471958473763855631795098549734078639591552354459120253441959411040 : Int) * 3) * (673625161579937892374111392537297105604208893605193847965500402155868246347723264909591385040986137 : Int) = (227460856735152537689677975841940840493210061724029744420383201463929007001595547423450570306406419 : Int) * 3 * 673625161579937892374111392537297105604208893605193847965500402155868246347723264909591385040986137 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G026082F04LogY ^ 2) * q11EdgeS000G026082F04LogH2)) = N3.frac (227460856735152537689677975841940840493210061724029744420383201463929007001595547423450570306406419) (673625161579937892374111392537297105604208893605193847965500402155868246347723264909591385040986137) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (673625161579937892374111392537297105604208893605193847965500402155868246347723264909591385040986137 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (673625161579937892374111392537297105604208893605193847965500402155868246347723264909591385040986137 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (227460856735152537689677975841940840493210061724029744420383201463929007001595547423450570306406419 : Int) * 673625161579937892374111392537297105604208893605193847965500402155868246347723264909591385040986137 = (227460856735152537689677975841940840493210061724029744420383201463929007001595547423450570306406419 : Int) * 673625161579937892374111392537297105604208893605193847965500402155868246347723264909591385040986137 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G026082F04LogY ^ 2) * q11EdgeS000G026082F04LogH2)) = q11EdgeS000G026082F04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G026082F04LogY ^ 2) 1 4 q11EdgeS000G026082F04LogH2 q11EdgeS000G026082F04LogH1 q11EdgeS000G026082F04LogH2_exact hBridge32
theorem q11EdgeS000G026082F04LogH0_exact : hsum (q11EdgeS000G026082F04LogY ^ 2) 0 6 = q11EdgeS000G026082F04LogH0 := by
  have hBridge1 : q11EdgeS000G026082F04LogY = N3.frac (-280273405895) (1918749849657) := rfl
  have hInt2 : (1918749849657 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1918749849657 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3681600985558760103017649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-280273405895 : Int) * (-280273405895 : Int) * (3681600985558760103017649 : Int) = (78553182051983420751025 : Int) * 1918749849657 * 1918749849657 := rfl
  have hBridge6 : (q11EdgeS000G026082F04LogY * q11EdgeS000G026082F04LogY) = N3.frac (78553182051983420751025) (3681600985558760103017649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G026082F04LogY ^ 2) = (q11EdgeS000G026082F04LogY * q11EdgeS000G026082F04LogY) := pow_two q11EdgeS000G026082F04LogY
  have hBridge8 : (q11EdgeS000G026082F04LogY ^ 2) = N3.frac (78553182051983420751025) (3681600985558760103017649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G026082F04LogH0 = N3.frac (2497886832858694921993990227836330269898056702754586374831996460219673627709936044207637831323078747293198072620222336161388) (2480019058769878365483039041218320393320228736878542267026889365182348070661898104579899723110579363246348396486280475331913) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G026082F04LogH1 = N3.frac (227460856735152537689677975841940840493210061724029744420383201463929007001595547423450570306406419) (673625161579937892374111392537297105604208893605193847965500402155868246347723264909591385040986137) := rfl
  have hInt19 : (3681600985558760103017649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (673625161579937892374111392537297105604208893605193847965500402155868246347723264909591385040986137 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2480019058769878365483039041218320393320228736878542267026889365182348070661898104579899723110579363246348396486280475331913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (78553182051983420751025 : Int) * (227460856735152537689677975841940840493210061724029744420383201463929007001595547423450570306406419 : Int) * (2480019058769878365483039041218320393320228736878542267026889365182348070661898104579899723110579363246348396486280475331913 : Int) = (17867774088816556510951186618009876577827965876044107805107095037325557048037939627738108212499384046849676133941860829475 : Int) * 3681600985558760103017649 * 673625161579937892374111392537297105604208893605193847965500402155868246347723264909591385040986137 := rfl
  have hBridge23 : ((q11EdgeS000G026082F04LogY ^ 2) * q11EdgeS000G026082F04LogH1) = N3.frac (17867774088816556510951186618009876577827965876044107805107095037325557048037939627738108212499384046849676133941860829475) (2480019058769878365483039041218320393320228736878542267026889365182348070661898104579899723110579363246348396486280475331913) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2480019058769878365483039041218320393320228736878542267026889365182348070661898104579899723110579363246348396486280475331913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2480019058769878365483039041218320393320228736878542267026889365182348070661898104579899723110579363246348396486280475331913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2480019058769878365483039041218320393320228736878542267026889365182348070661898104579899723110579363246348396486280475331913 + (17867774088816556510951186618009876577827965876044107805107095037325557048037939627738108212499384046849676133941860829475 : Int) * 1) * (2480019058769878365483039041218320393320228736878542267026889365182348070661898104579899723110579363246348396486280475331913 : Int) = (2497886832858694921993990227836330269898056702754586374831996460219673627709936044207637831323078747293198072620222336161388 : Int) * 1 * 2480019058769878365483039041218320393320228736878542267026889365182348070661898104579899723110579363246348396486280475331913 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G026082F04LogY ^ 2) * q11EdgeS000G026082F04LogH1)) = N3.frac (2497886832858694921993990227836330269898056702754586374831996460219673627709936044207637831323078747293198072620222336161388) (2480019058769878365483039041218320393320228736878542267026889365182348070661898104579899723110579363246348396486280475331913) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2480019058769878365483039041218320393320228736878542267026889365182348070661898104579899723110579363246348396486280475331913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2480019058769878365483039041218320393320228736878542267026889365182348070661898104579899723110579363246348396486280475331913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2497886832858694921993990227836330269898056702754586374831996460219673627709936044207637831323078747293198072620222336161388 : Int) * 2480019058769878365483039041218320393320228736878542267026889365182348070661898104579899723110579363246348396486280475331913 = (2497886832858694921993990227836330269898056702754586374831996460219673627709936044207637831323078747293198072620222336161388 : Int) * 2480019058769878365483039041218320393320228736878542267026889365182348070661898104579899723110579363246348396486280475331913 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G026082F04LogY ^ 2) * q11EdgeS000G026082F04LogH1)) = q11EdgeS000G026082F04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G026082F04LogY ^ 2) 0 5 q11EdgeS000G026082F04LogH1 q11EdgeS000G026082F04LogH0 q11EdgeS000G026082F04LogH1_exact hBridge32
theorem q11EdgeS000G026082F04LogP0_exact : (q11EdgeS000G026082F04LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G026082F04LogP0 := by
  have hBridge1 : q11EdgeS000G026082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G026082F04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G026082F04LogP1_exact : (q11EdgeS000G026082F04LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G026082F04LogP1 := by
  have hBridge1 : q11EdgeS000G026082F04LogP1 = N3.frac (78553182051983420751025) (3681600985558760103017649) := rfl
  have hBridge2 : q11EdgeS000G026082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G026082F04LogY = N3.frac (-280273405895) (1918749849657) := rfl
  have hInt4 : (1918749849657 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1918749849657 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3681600985558760103017649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-280273405895 : Int) * (-280273405895 : Int) * (3681600985558760103017649 : Int) = (78553182051983420751025 : Int) * 1918749849657 * 1918749849657 := rfl
  have hBridge8 : (q11EdgeS000G026082F04LogY * q11EdgeS000G026082F04LogY) = N3.frac (78553182051983420751025) (3681600985558760103017649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G026082F04LogY ^ 2) = (q11EdgeS000G026082F04LogY * q11EdgeS000G026082F04LogY) := pow_two q11EdgeS000G026082F04LogY
  have hBridge10 : (q11EdgeS000G026082F04LogY ^ 2) = N3.frac (78553182051983420751025) (3681600985558760103017649) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3681600985558760103017649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3681600985558760103017649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (78553182051983420751025 : Int) * (3681600985558760103017649 : Int) = (78553182051983420751025 : Int) * 1 * 3681600985558760103017649 := rfl
  have hBridge15 : (q11EdgeS000G026082F04LogP0 * (q11EdgeS000G026082F04LogY ^ 2)) = N3.frac (78553182051983420751025) (3681600985558760103017649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3681600985558760103017649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3681600985558760103017649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (78553182051983420751025 : Int) * 3681600985558760103017649 = (78553182051983420751025 : Int) * 3681600985558760103017649 := rfl
  have hBridge19 : (q11EdgeS000G026082F04LogP0 * (q11EdgeS000G026082F04LogY ^ 2)) = q11EdgeS000G026082F04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G026082F04LogY ^ 2) 0 q11EdgeS000G026082F04LogP0 q11EdgeS000G026082F04LogP1 q11EdgeS000G026082F04LogP0_exact hBridge19
theorem q11EdgeS000G026082F04LogP2_exact : (q11EdgeS000G026082F04LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G026082F04LogP2 := by
  have hBridge1 : q11EdgeS000G026082F04LogP2 = N3.frac (6170602410492050225177963056078096575038550625) (13554185816867233716609168914292823723116005487201) := rfl
  have hBridge2 : q11EdgeS000G026082F04LogP1 = N3.frac (78553182051983420751025) (3681600985558760103017649) := rfl
  have hBridge3 : q11EdgeS000G026082F04LogY = N3.frac (-280273405895) (1918749849657) := rfl
  have hInt4 : (1918749849657 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1918749849657 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3681600985558760103017649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-280273405895 : Int) * (-280273405895 : Int) * (3681600985558760103017649 : Int) = (78553182051983420751025 : Int) * 1918749849657 * 1918749849657 := rfl
  have hBridge8 : (q11EdgeS000G026082F04LogY * q11EdgeS000G026082F04LogY) = N3.frac (78553182051983420751025) (3681600985558760103017649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G026082F04LogY ^ 2) = (q11EdgeS000G026082F04LogY * q11EdgeS000G026082F04LogY) := pow_two q11EdgeS000G026082F04LogY
  have hBridge10 : (q11EdgeS000G026082F04LogY ^ 2) = N3.frac (78553182051983420751025) (3681600985558760103017649) := hBridge9.trans hBridge8
  have hInt11 : (3681600985558760103017649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3681600985558760103017649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (13554185816867233716609168914292823723116005487201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (78553182051983420751025 : Int) * (78553182051983420751025 : Int) * (13554185816867233716609168914292823723116005487201 : Int) = (6170602410492050225177963056078096575038550625 : Int) * 3681600985558760103017649 * 3681600985558760103017649 := rfl
  have hBridge15 : (q11EdgeS000G026082F04LogP1 * (q11EdgeS000G026082F04LogY ^ 2)) = N3.frac (6170602410492050225177963056078096575038550625) (13554185816867233716609168914292823723116005487201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (13554185816867233716609168914292823723116005487201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (13554185816867233716609168914292823723116005487201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6170602410492050225177963056078096575038550625 : Int) * 13554185816867233716609168914292823723116005487201 = (6170602410492050225177963056078096575038550625 : Int) * 13554185816867233716609168914292823723116005487201 := rfl
  have hBridge19 : (q11EdgeS000G026082F04LogP1 * (q11EdgeS000G026082F04LogY ^ 2)) = q11EdgeS000G026082F04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G026082F04LogY ^ 2) 1 q11EdgeS000G026082F04LogP1 q11EdgeS000G026082F04LogP2 q11EdgeS000G026082F04LogP1_exact hBridge19
theorem q11EdgeS000G026082F04LogP3_exact : (q11EdgeS000G026082F04LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G026082F04LogP3 := by
  have hBridge1 : q11EdgeS000G026082F04LogP3 = N3.frac (484720454521789752283442843189691575125450875513681723598964983140625) (49901103861824975528646619609191342238614344648802103245851270322546610449) := rfl
  have hBridge2 : q11EdgeS000G026082F04LogP2 = N3.frac (6170602410492050225177963056078096575038550625) (13554185816867233716609168914292823723116005487201) := rfl
  have hBridge3 : q11EdgeS000G026082F04LogY = N3.frac (-280273405895) (1918749849657) := rfl
  have hInt4 : (1918749849657 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1918749849657 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3681600985558760103017649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-280273405895 : Int) * (-280273405895 : Int) * (3681600985558760103017649 : Int) = (78553182051983420751025 : Int) * 1918749849657 * 1918749849657 := rfl
  have hBridge8 : (q11EdgeS000G026082F04LogY * q11EdgeS000G026082F04LogY) = N3.frac (78553182051983420751025) (3681600985558760103017649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G026082F04LogY ^ 2) = (q11EdgeS000G026082F04LogY * q11EdgeS000G026082F04LogY) := pow_two q11EdgeS000G026082F04LogY
  have hBridge10 : (q11EdgeS000G026082F04LogY ^ 2) = N3.frac (78553182051983420751025) (3681600985558760103017649) := hBridge9.trans hBridge8
  have hInt11 : (13554185816867233716609168914292823723116005487201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3681600985558760103017649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (49901103861824975528646619609191342238614344648802103245851270322546610449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6170602410492050225177963056078096575038550625 : Int) * (78553182051983420751025 : Int) * (49901103861824975528646619609191342238614344648802103245851270322546610449 : Int) = (484720454521789752283442843189691575125450875513681723598964983140625 : Int) * 13554185816867233716609168914292823723116005487201 * 3681600985558760103017649 := rfl
  have hBridge15 : (q11EdgeS000G026082F04LogP2 * (q11EdgeS000G026082F04LogY ^ 2)) = N3.frac (484720454521789752283442843189691575125450875513681723598964983140625) (49901103861824975528646619609191342238614344648802103245851270322546610449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (49901103861824975528646619609191342238614344648802103245851270322546610449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (49901103861824975528646619609191342238614344648802103245851270322546610449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (484720454521789752283442843189691575125450875513681723598964983140625 : Int) * 49901103861824975528646619609191342238614344648802103245851270322546610449 = (484720454521789752283442843189691575125450875513681723598964983140625 : Int) * 49901103861824975528646619609191342238614344648802103245851270322546610449 := rfl
  have hBridge19 : (q11EdgeS000G026082F04LogP2 * (q11EdgeS000G026082F04LogY ^ 2)) = q11EdgeS000G026082F04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G026082F04LogY ^ 2) 2 q11EdgeS000G026082F04LogP2 q11EdgeS000G026082F04LogP3 q11EdgeS000G026082F04LogP2_exact hBridge19
theorem q11EdgeS000G026082F04LogP4_exact : (q11EdgeS000G026082F04LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G026082F04LogP4 := by
  have hBridge1 : q11EdgeS000G026082F04LogP4 = N3.frac (38076334108370300710890476449550619896892753583031564683730367899104171968554704900687890625) (183715953158164879738394016146535574255693334619598322172409200587964067185742708611706741374814401) := rfl
  have hBridge2 : q11EdgeS000G026082F04LogP3 = N3.frac (484720454521789752283442843189691575125450875513681723598964983140625) (49901103861824975528646619609191342238614344648802103245851270322546610449) := rfl
  have hBridge3 : q11EdgeS000G026082F04LogY = N3.frac (-280273405895) (1918749849657) := rfl
  have hInt4 : (1918749849657 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1918749849657 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3681600985558760103017649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-280273405895 : Int) * (-280273405895 : Int) * (3681600985558760103017649 : Int) = (78553182051983420751025 : Int) * 1918749849657 * 1918749849657 := rfl
  have hBridge8 : (q11EdgeS000G026082F04LogY * q11EdgeS000G026082F04LogY) = N3.frac (78553182051983420751025) (3681600985558760103017649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G026082F04LogY ^ 2) = (q11EdgeS000G026082F04LogY * q11EdgeS000G026082F04LogY) := pow_two q11EdgeS000G026082F04LogY
  have hBridge10 : (q11EdgeS000G026082F04LogY ^ 2) = N3.frac (78553182051983420751025) (3681600985558760103017649) := hBridge9.trans hBridge8
  have hInt11 : (49901103861824975528646619609191342238614344648802103245851270322546610449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3681600985558760103017649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (183715953158164879738394016146535574255693334619598322172409200587964067185742708611706741374814401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (484720454521789752283442843189691575125450875513681723598964983140625 : Int) * (78553182051983420751025 : Int) * (183715953158164879738394016146535574255693334619598322172409200587964067185742708611706741374814401 : Int) = (38076334108370300710890476449550619896892753583031564683730367899104171968554704900687890625 : Int) * 49901103861824975528646619609191342238614344648802103245851270322546610449 * 3681600985558760103017649 := rfl
  have hBridge15 : (q11EdgeS000G026082F04LogP3 * (q11EdgeS000G026082F04LogY ^ 2)) = N3.frac (38076334108370300710890476449550619896892753583031564683730367899104171968554704900687890625) (183715953158164879738394016146535574255693334619598322172409200587964067185742708611706741374814401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (183715953158164879738394016146535574255693334619598322172409200587964067185742708611706741374814401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (183715953158164879738394016146535574255693334619598322172409200587964067185742708611706741374814401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (38076334108370300710890476449550619896892753583031564683730367899104171968554704900687890625 : Int) * 183715953158164879738394016146535574255693334619598322172409200587964067185742708611706741374814401 = (38076334108370300710890476449550619896892753583031564683730367899104171968554704900687890625 : Int) * 183715953158164879738394016146535574255693334619598322172409200587964067185742708611706741374814401 := rfl
  have hBridge19 : (q11EdgeS000G026082F04LogP3 * (q11EdgeS000G026082F04LogY ^ 2)) = q11EdgeS000G026082F04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G026082F04LogY ^ 2) 3 q11EdgeS000G026082F04LogP3 q11EdgeS000G026082F04LogP4 q11EdgeS000G026082F04LogP3_exact hBridge19
theorem q11EdgeS000G026082F04LogP5_exact : (q11EdgeS000G026082F04LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G026082F04LogP5 := by
  have hBridge1 : q11EdgeS000G026082F04LogP5 = N3.frac (2991017205086958051749326659727586965647056467573317624872958988413091405457425357638344567974032905312560556640625) (676368834209966826949919738514087379996426019148693345552788008686094928362335846703609015393794371794458653587167402363249) := rfl
  have hBridge2 : q11EdgeS000G026082F04LogP4 = N3.frac (38076334108370300710890476449550619896892753583031564683730367899104171968554704900687890625) (183715953158164879738394016146535574255693334619598322172409200587964067185742708611706741374814401) := rfl
  have hBridge3 : q11EdgeS000G026082F04LogY = N3.frac (-280273405895) (1918749849657) := rfl
  have hInt4 : (1918749849657 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1918749849657 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3681600985558760103017649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-280273405895 : Int) * (-280273405895 : Int) * (3681600985558760103017649 : Int) = (78553182051983420751025 : Int) * 1918749849657 * 1918749849657 := rfl
  have hBridge8 : (q11EdgeS000G026082F04LogY * q11EdgeS000G026082F04LogY) = N3.frac (78553182051983420751025) (3681600985558760103017649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G026082F04LogY ^ 2) = (q11EdgeS000G026082F04LogY * q11EdgeS000G026082F04LogY) := pow_two q11EdgeS000G026082F04LogY
  have hBridge10 : (q11EdgeS000G026082F04LogY ^ 2) = N3.frac (78553182051983420751025) (3681600985558760103017649) := hBridge9.trans hBridge8
  have hInt11 : (183715953158164879738394016146535574255693334619598322172409200587964067185742708611706741374814401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3681600985558760103017649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (676368834209966826949919738514087379996426019148693345552788008686094928362335846703609015393794371794458653587167402363249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (38076334108370300710890476449550619896892753583031564683730367899104171968554704900687890625 : Int) * (78553182051983420751025 : Int) * (676368834209966826949919738514087379996426019148693345552788008686094928362335846703609015393794371794458653587167402363249 : Int) = (2991017205086958051749326659727586965647056467573317624872958988413091405457425357638344567974032905312560556640625 : Int) * 183715953158164879738394016146535574255693334619598322172409200587964067185742708611706741374814401 * 3681600985558760103017649 := rfl
  have hBridge15 : (q11EdgeS000G026082F04LogP4 * (q11EdgeS000G026082F04LogY ^ 2)) = N3.frac (2991017205086958051749326659727586965647056467573317624872958988413091405457425357638344567974032905312560556640625) (676368834209966826949919738514087379996426019148693345552788008686094928362335846703609015393794371794458653587167402363249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (676368834209966826949919738514087379996426019148693345552788008686094928362335846703609015393794371794458653587167402363249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (676368834209966826949919738514087379996426019148693345552788008686094928362335846703609015393794371794458653587167402363249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2991017205086958051749326659727586965647056467573317624872958988413091405457425357638344567974032905312560556640625 : Int) * 676368834209966826949919738514087379996426019148693345552788008686094928362335846703609015393794371794458653587167402363249 = (2991017205086958051749326659727586965647056467573317624872958988413091405457425357638344567974032905312560556640625 : Int) * 676368834209966826949919738514087379996426019148693345552788008686094928362335846703609015393794371794458653587167402363249 := rfl
  have hBridge19 : (q11EdgeS000G026082F04LogP4 * (q11EdgeS000G026082F04LogY ^ 2)) = q11EdgeS000G026082F04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G026082F04LogY ^ 2) 4 q11EdgeS000G026082F04LogP4 q11EdgeS000G026082F04LogP5 q11EdgeS000G026082F04LogP4_exact hBridge19
theorem q11EdgeS000G026082F04LogP6_exact : (q11EdgeS000G026082F04LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G026082F04LogP6 := by
  have hBridge1 : q11EdgeS000G026082F04LogP6 = N3.frac (234953919031810447511020448855932862618155267905231426723114008741773803313199815671205578295202731087056767065193453622399190488525390625) (2490120166628643486397237276392498568033614993440296552711050491163361352588548542529633242544041171357572320845666380875836224200156372138955981601) := rfl
  have hBridge2 : q11EdgeS000G026082F04LogP5 = N3.frac (2991017205086958051749326659727586965647056467573317624872958988413091405457425357638344567974032905312560556640625) (676368834209966826949919738514087379996426019148693345552788008686094928362335846703609015393794371794458653587167402363249) := rfl
  have hBridge3 : q11EdgeS000G026082F04LogY = N3.frac (-280273405895) (1918749849657) := rfl
  have hInt4 : (1918749849657 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1918749849657 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3681600985558760103017649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-280273405895 : Int) * (-280273405895 : Int) * (3681600985558760103017649 : Int) = (78553182051983420751025 : Int) * 1918749849657 * 1918749849657 := rfl
  have hBridge8 : (q11EdgeS000G026082F04LogY * q11EdgeS000G026082F04LogY) = N3.frac (78553182051983420751025) (3681600985558760103017649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G026082F04LogY ^ 2) = (q11EdgeS000G026082F04LogY * q11EdgeS000G026082F04LogY) := pow_two q11EdgeS000G026082F04LogY
  have hBridge10 : (q11EdgeS000G026082F04LogY ^ 2) = N3.frac (78553182051983420751025) (3681600985558760103017649) := hBridge9.trans hBridge8
  have hInt11 : (676368834209966826949919738514087379996426019148693345552788008686094928362335846703609015393794371794458653587167402363249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3681600985558760103017649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2490120166628643486397237276392498568033614993440296552711050491163361352588548542529633242544041171357572320845666380875836224200156372138955981601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2991017205086958051749326659727586965647056467573317624872958988413091405457425357638344567974032905312560556640625 : Int) * (78553182051983420751025 : Int) * (2490120166628643486397237276392498568033614993440296552711050491163361352588548542529633242544041171357572320845666380875836224200156372138955981601 : Int) = (234953919031810447511020448855932862618155267905231426723114008741773803313199815671205578295202731087056767065193453622399190488525390625 : Int) * 676368834209966826949919738514087379996426019148693345552788008686094928362335846703609015393794371794458653587167402363249 * 3681600985558760103017649 := rfl
  have hBridge15 : (q11EdgeS000G026082F04LogP5 * (q11EdgeS000G026082F04LogY ^ 2)) = N3.frac (234953919031810447511020448855932862618155267905231426723114008741773803313199815671205578295202731087056767065193453622399190488525390625) (2490120166628643486397237276392498568033614993440296552711050491163361352588548542529633242544041171357572320845666380875836224200156372138955981601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2490120166628643486397237276392498568033614993440296552711050491163361352588548542529633242544041171357572320845666380875836224200156372138955981601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2490120166628643486397237276392498568033614993440296552711050491163361352588548542529633242544041171357572320845666380875836224200156372138955981601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (234953919031810447511020448855932862618155267905231426723114008741773803313199815671205578295202731087056767065193453622399190488525390625 : Int) * 2490120166628643486397237276392498568033614993440296552711050491163361352588548542529633242544041171357572320845666380875836224200156372138955981601 = (234953919031810447511020448855932862618155267905231426723114008741773803313199815671205578295202731087056767065193453622399190488525390625 : Int) * 2490120166628643486397237276392498568033614993440296552711050491163361352588548542529633242544041171357572320845666380875836224200156372138955981601 := rfl
  have hBridge19 : (q11EdgeS000G026082F04LogP5 * (q11EdgeS000G026082F04LogY ^ 2)) = q11EdgeS000G026082F04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G026082F04LogY ^ 2) 5 q11EdgeS000G026082F04LogP5 q11EdgeS000G026082F04LogP6 q11EdgeS000G026082F04LogP5_exact hBridge19
def q11EdgeS000G026082F04LogPositive : QI := ⟨((2124606444169 : Rat) / 549755813888), ((2124606444201 : Rat) / 549755813888)⟩
theorem q11EdgeS000G026082F04LogPositive_exact : logPos q11EdgeS000G026082F04LogArgument q11EdgeS000G026082F04LogK = q11EdgeS000G026082F04LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G026082F04LogArgument q11EdgeS000G026082F04LogK q11EdgeS000G026082F04LogDown q11EdgeS000G026082F04LogUp q11EdgeS000G026082F04LogY q11EdgeS000G026082F04LogH0 q11EdgeS000G026082F04LogP6 q11EdgeS000G026082F04LogPositive
    q11EdgeS000G026082F04LogDown_exact q11EdgeS000G026082F04LogUp_exact q11EdgeS000G026082F04LogY_exact q11EdgeS000G026082F04LogH0_exact q11EdgeS000G026082F04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G026082F04LogDown = N3.frac (819238221881) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G026082F04LogUp = N3.frac (409619110941) (549755813888) := rfl
  have hBridge6 : q11EdgeS000G026082F04LogY = N3.frac (-280273405895) (1918749849657) := rfl
  have hBridge7 : q11EdgeS000G026082F04LogH0 = N3.frac (2497886832858694921993990227836330269898056702754586374831996460219673627709936044207637831323078747293198072620222336161388) (2480019058769878365483039041218320393320228736878542267026889365182348070661898104579899723110579363246348396486280475331913) := rfl
  have hBridge8 : q11EdgeS000G026082F04LogP6 = N3.frac (234953919031810447511020448855932862618155267905231426723114008741773803313199815671205578295202731087056767065193453622399190488525390625) (2490120166628643486397237276392498568033614993440296552711050491163361352588548542529633242544041171357572320845666380875836224200156372138955981601) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (819238221881 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 819238221880 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G026082F04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1918749849657 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1918749849656 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-280273405895 : Int) * 1 < (0 : Int) * 1918749849657 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 280273405894 rfl
  have hBridge16 : q11EdgeS000G026082F04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G026082F04LogY) = N3.frac (280273405895) (1918749849657) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-280273405895) (1918749849657))
  have hInt18 : (1918749849657 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2480019058769878365483039041218320393320228736878542267026889365182348070661898104579899723110579363246348396486280475331913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4758536196161198761130758058521113680797245995942553986327163917820002530972761000640935856862560081615097777212293689106242565924203841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-280273405895 : Int) * (2497886832858694921993990227836330269898056702754586374831996460219673627709936044207637831323078747293198072620222336161388 : Int) * (4758536196161198761130758058521113680797245995942553986327163917820002530972761000640935856862560081615097777212293689106242565924203841 : Int) = (-700091250185581025051996985877035321362412946522861551606124756328351807523574024242697941557570794621154635980119261008105835150582260 : Int) * 1918749849657 * 2480019058769878365483039041218320393320228736878542267026889365182348070661898104579899723110579363246348396486280475331913 := rfl
  have hBridge22 : (q11EdgeS000G026082F04LogY * q11EdgeS000G026082F04LogH0) = N3.frac (-700091250185581025051996985877035321362412946522861551606124756328351807523574024242697941557570794621154635980119261008105835150582260) (4758536196161198761130758058521113680797245995942553986327163917820002530972761000640935856862560081615097777212293689106242565924203841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (4758536196161198761130758058521113680797245995942553986327163917820002530972761000640935856862560081615097777212293689106242565924203841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4758536196161198761130758058521113680797245995942553986327163917820002530972761000640935856862560081615097777212293689106242565924203841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-700091250185581025051996985877035321362412946522861551606124756328351807523574024242697941557570794621154635980119261008105835150582260 : Int) * (4758536196161198761130758058521113680797245995942553986327163917820002530972761000640935856862560081615097777212293689106242565924203841 : Int) = (-1400182500371162050103993971754070642724825893045723103212249512656703615047148048485395883115141589242309271960238522016211670301164520 : Int) * 1 * 4758536196161198761130758058521113680797245995942553986327163917820002530972761000640935856862560081615097777212293689106242565924203841 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G026082F04LogY * q11EdgeS000G026082F04LogH0)) = N3.frac (-1400182500371162050103993971754070642724825893045723103212249512656703615047148048485395883115141589242309271960238522016211670301164520) (4758536196161198761130758058521113680797245995942553986327163917820002530972761000640935856862560081615097777212293689106242565924203841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1918749849657 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2490120166628643486397237276392498568033614993440296552711050491163361352588548542529633242544041171357572320845666380875836224200156372138955981601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4777917695346573478074551348658262782737086554785790051719823505682235602306041683758580254598728413743560065211126935405490055168204584117512333209859608160857 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (280273405895 : Int) * (234953919031810447511020448855932862618155267905231426723114008741773803313199815671205578295202731087056767065193453622399190488525390625 : Int) * (4777917695346573478074551348658262782737086554785790051719823505682235602306041683758580254598728413743560065211126935405490055168204584117512333209859608160857 : Int) = (65851335115423574971957826747843959583447503797735394055877282350443747418278347748854982909519557181275195856569432753807546379509900146654052734375 : Int) * 1918749849657 * 2490120166628643486397237276392498568033614993440296552711050491163361352588548542529633242544041171357572320845666380875836224200156372138955981601 := rfl
  have hBridge32 : ((-q11EdgeS000G026082F04LogY) * q11EdgeS000G026082F04LogP6) = N3.frac (65851335115423574971957826747843959583447503797735394055877282350443747418278347748854982909519557181275195856569432753807546379509900146654052734375) (4777917695346573478074551348658262782737086554785790051719823505682235602306041683758580254598728413743560065211126935405490055168204584117512333209859608160857) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1918749849657 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1918749849657 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3681600985558760103017649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-280273405895 : Int) * (-280273405895 : Int) * (3681600985558760103017649 : Int) = (78553182051983420751025 : Int) * 1918749849657 * 1918749849657 := rfl
  have hBridge37 : (q11EdgeS000G026082F04LogY * q11EdgeS000G026082F04LogY) = N3.frac (78553182051983420751025) (3681600985558760103017649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G026082F04LogY ^ 2) = (q11EdgeS000G026082F04LogY * q11EdgeS000G026082F04LogY) := pow_two q11EdgeS000G026082F04LogY
  have hBridge39 : (q11EdgeS000G026082F04LogY ^ 2) = N3.frac (78553182051983420751025) (3681600985558760103017649) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3681600985558760103017649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3681600985558760103017649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3681600985558760103017649 - (78553182051983420751025 : Int) * 1) * (3681600985558760103017649 : Int) = (3603047803506776682266624 : Int) * 1 * 3681600985558760103017649 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G026082F04LogY ^ 2)) = N3.frac (3603047803506776682266624) (3681600985558760103017649) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (4777917695346573478074551348658262782737086554785790051719823505682235602306041683758580254598728413743560065211126935405490055168204584117512333209859608160857 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3681600985558760103017649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (4675972742587118022565830823241641001519885326043382247973295785874865548946167623047151983100308459355264385791348158081848421599419198031738661890166496428032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3603047803506776682266624 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (65851335115423574971957826747843959583447503797735394055877282350443747418278347748854982909519557181275195856569432753807546379509900146654052734375 : Int) * 3681600985558760103017649 * (4675972742587118022565830823241641001519885326043382247973295785874865548946167623047151983100308459355264385791348158081848421599419198031738661890166496428032 : Int) = (65851335115423574971957826747843959583447503797735394055877282350443747418278347748854982909519557181275195856569432753807546379509900146654052734375 : Int) * 4777917695346573478074551348658262782737086554785790051719823505682235602306041683758580254598728413743560065211126935405490055168204584117512333209859608160857 * (3603047803506776682266624 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G026082F04LogY) * q11EdgeS000G026082F04LogP6) / ((1 : Rat) - (q11EdgeS000G026082F04LogY ^ 2))) = N3.frac (65851335115423574971957826747843959583447503797735394055877282350443747418278347748854982909519557181275195856569432753807546379509900146654052734375) (4675972742587118022565830823241641001519885326043382247973295785874865548946167623047151983100308459355264385791348158081848421599419198031738661890166496428032) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (4675972742587118022565830823241641001519885326043382247973295785874865548946167623047151983100308459355264385791348158081848421599419198031738661890166496428032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2337986371293559011282915411620820500759942663021691123986647892937432774473083811523575991550154229677632192895674079040924210799709599015869330945083248214016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (65851335115423574971957826747843959583447503797735394055877282350443747418278347748854982909519557181275195856569432753807546379509900146654052734375 : Int) * (2337986371293559011282915411620820500759942663021691123986647892937432774473083811523575991550154229677632192895674079040924210799709599015869330945083248214016 : Int) = (65851335115423574971957826747843959583447503797735394055877282350443747418278347748854982909519557181275195856569432753807546379509900146654052734375 : Int) * 1 * 4675972742587118022565830823241641001519885326043382247973295785874865548946167623047151983100308459355264385791348158081848421599419198031738661890166496428032 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G026082F04LogY) * q11EdgeS000G026082F04LogP6) / ((1 : Rat) - (q11EdgeS000G026082F04LogY ^ 2)))) = N3.frac (65851335115423574971957826747843959583447503797735394055877282350443747418278347748854982909519557181275195856569432753807546379509900146654052734375) (2337986371293559011282915411620820500759942663021691123986647892937432774473083811523575991550154229677632192895674079040924210799709599015869330945083248214016) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (6 : Rat) = N3.frac (6) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (6 : Int)
  have hBridge61 : (q11EdgeS000G026082F04LogK : Rat) = (6 : Rat) := by simp only [q11EdgeS000G026082F04LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS000G026082F04LogK : Rat) = N3.frac (6) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (6 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G026082F04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((409619110941 : Int) * 1099511627776 - (819238221881 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS000G026082F04LogUp - q11EdgeS000G026082F04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (819238221881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (819238221881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (819238221881 : Int) = (1 : Int) * 1099511627776 * (819238221881 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G026082F04LogUp - q11EdgeS000G026082F04LogDown) / q11EdgeS000G026082F04LogDown) = N3.frac (1) (819238221881) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (4758536196161198761130758058521113680797245995942553986327163917820002530972761000640935856862560081615097777212293689106242565924203841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (2337986371293559011282915411620820500759942663021691123986647892937432774473083811523575991550154229677632192895674079040924210799709599015869330945083248214016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (25717850084229149124112069527829025508359369293238602363853126822311760519203921926759335907051696526453954121852414869450166318796805589174562640395915730354176 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-1400182500371162050103993971754070642724825893045723103212249512656703615047148048485395883115141589242309271960238522016211670301164520 : Int) * 2337986371293559011282915411620820500759942663021691123986647892937432774473083811523575991550154229677632192895674079040924210799709599015869330945083248214016 - (65851335115423574971957826747843959583447503797735394055877282350443747418278347748854982909519557181275195856569432753807546379509900146654052734375 : Int) * 4758536196161198761130758058521113680797245995942553986327163917820002530972761000640935856862560081615097777212293689106242565924203841) * (25717850084229149124112069527829025508359369293238602363853126822311760519203921926759335907051696526453954121852414869450166318796805589174562640395915730354176 : Int) = (-7567386724430777613204741723694629318191691750219759004364839719679090425658274113597996355951090639306243620212501366509961816048869272634362016459345073548845 : Int) * 4758536196161198761130758058521113680797245995942553986327163917820002530972761000640935856862560081615097777212293689106242565924203841 * 2337986371293559011282915411620820500759942663021691123986647892937432774473083811523575991550154229677632192895674079040924210799709599015869330945083248214016 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G026082F04LogY * q11EdgeS000G026082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS000G026082F04LogY) * q11EdgeS000G026082F04LogP6) / ((1 : Rat) - (q11EdgeS000G026082F04LogY ^ 2))))) = N3.frac (-7567386724430777613204741723694629318191691750219759004364839719679090425658274113597996355951090639306243620212501366509961816048869272634362016459345073548845) (25717850084229149124112069527829025508359369293238602363853126822311760519203921926759335907051696526453954121852414869450166318796805589174562640395915730354176) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (6 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G026082F04LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (25717850084229149124112069527829025508359369293238602363853126822311760519203921926759335907051696526453954121852414869450166318796805589174562640395915730354176 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (12263226549257826387458834422983658556155857702845860654760898028522377261735878909473102525258873236872651158262450632786830100439455790126115150640447488000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-7567386724430777613204741723694629318191691750219759004364839719679090425658274113597996355951090639306243620212501366509961816048869272634362016459345073548845 : Int) * 500000000000000000000 + (2079441541679835928251 : Int) * 25717850084229149124112069527829025508359369293238602363853126822311760519203921926759335907051696526453954121852414869450166318796805589174562640395915730354176) * (12263226549257826387458834422983658556155857702845860654760898028522377261735878909473102525258873236872651158262450632786830100439455790126115150640447488000000000000000000000 : Int) = (47392914262413951234619153389342545435084882948977021848255481656334713540956848238098274604185898623115006427085888810429278174437809796561189998518288678331287954253883226351 : Int) * 25717850084229149124112069527829025508359369293238602363853126822311760519203921926759335907051696526453954121852414869450166318796805589174562640395915730354176 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G026082F04LogY * q11EdgeS000G026082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS000G026082F04LogY) * q11EdgeS000G026082F04LogP6) / ((1 : Rat) - (q11EdgeS000G026082F04LogY ^ 2))))) + ((q11EdgeS000G026082F04LogK : Rat) * L2.lo)) = N3.frac (47392914262413951234619153389342545435084882948977021848255481656334713540956848238098274604185898623115006427085888810429278174437809796561189998518288678331287954253883226351) (12263226549257826387458834422983658556155857702845860654760898028522377261735878909473102525258873236872651158262450632786830100439455790126115150640447488000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (4758536196161198761130758058521113680797245995942553986327163917820002530972761000640935856862560081615097777212293689106242565924203841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2337986371293559011282915411620820500759942663021691123986647892937432774473083811523575991550154229677632192895674079040924210799709599015869330945083248214016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (25717850084229149124112069527829025508359369293238602363853126822311760519203921926759335907051696526453954121852414869450166318796805589174562640395915730354176 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-1400182500371162050103993971754070642724825893045723103212249512656703615047148048485395883115141589242309271960238522016211670301164520 : Int) * 2337986371293559011282915411620820500759942663021691123986647892937432774473083811523575991550154229677632192895674079040924210799709599015869330945083248214016 + (65851335115423574971957826747843959583447503797735394055877282350443747418278347748854982909519557181275195856569432753807546379509900146654052734375 : Int) * 4758536196161198761130758058521113680797245995942553986327163917820002530972761000640935856862560081615097777212293689106242565924203841) * (25717850084229149124112069527829025508359369293238602363853126822311760519203921926759335907051696526453954121852414869450166318796805589174562640395915730354176 : Int) = (-7567386722982048240665423074311557129739124639383913920814661050449790213948511670395872705476281015296813362224447057665434295465103252285144213232955913392595 : Int) * 4758536196161198761130758058521113680797245995942553986327163917820002530972761000640935856862560081615097777212293689106242565924203841 * 2337986371293559011282915411620820500759942663021691123986647892937432774473083811523575991550154229677632192895674079040924210799709599015869330945083248214016 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G026082F04LogY * q11EdgeS000G026082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G026082F04LogY) * q11EdgeS000G026082F04LogP6) / ((1 : Rat) - (q11EdgeS000G026082F04LogY ^ 2))))) = N3.frac (-7567386722982048240665423074311557129739124639383913920814661050449790213948511670395872705476281015296813362224447057665434295465103252285144213232955913392595) (25717850084229149124112069527829025508359369293238602363853126822311760519203921926759335907051696526453954121852414869450166318796805589174562640395915730354176) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (25717850084229149124112069527829025508359369293238602363853126822311760519203921926759335907051696526453954121852414869450166318796805589174562640395915730354176 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (819238221881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (25717850084229149124112069527829025508359369293238602363853126822311760519203921926759335907051696526453954121852414869450166318796805589174562640395915730354176 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-7567386722982048240665423074311557129739124639383913920814661050449790213948511670395872705476281015296813362224447057665434295465103252285144213232955913392595 : Int) * 819238221881 + (1 : Int) * 25717850084229149124112069527829025508359369293238602363853126822311760519203921926759335907051696526453954121852414869450166318796805589174562640395915730354176) * (25717850084229149124112069527829025508359369293238602363853126822311760519203921926759335907051696526453954121852414869450166318796805589174562640395915730354176 : Int) = (-7567386722950655845392189784957503003391292364361287583904160875500430188066704603538658903649090659517139609570563764256713764863336591231569691102627464466899 : Int) * 25717850084229149124112069527829025508359369293238602363853126822311760519203921926759335907051696526453954121852414869450166318796805589174562640395915730354176 * 819238221881 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G026082F04LogY * q11EdgeS000G026082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G026082F04LogY) * q11EdgeS000G026082F04LogP6) / ((1 : Rat) - (q11EdgeS000G026082F04LogY ^ 2))))) + ((q11EdgeS000G026082F04LogUp - q11EdgeS000G026082F04LogDown) / q11EdgeS000G026082F04LogDown)) = N3.frac (-7567386722950655845392189784957503003391292364361287583904160875500430188066704603538658903649090659517139609570563764256713764863336591231569691102627464466899) (25717850084229149124112069527829025508359369293238602363853126822311760519203921926759335907051696526453954121852414869450166318796805589174562640395915730354176) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (6 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G026082F04LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (25717850084229149124112069527829025508359369293238602363853126822311760519203921926759335907051696526453954121852414869450166318796805589174562640395915730354176 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (12263226549257826387458834422983658556155857702845860654760898028522377261735878909473102525258873236872651158262450632786830100439455790126115150640447488000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-7567386722950655845392189784957503003391292364361287583904160875500430188066704603538658903649090659517139609570563764256713764863336591231569691102627464466899 : Int) * 250000000000000000000 + (1039720770839917964127 : Int) * 25717850084229149124112069527829025508359369293238602363853126822311760519203921926759335907051696526453954121852414869450166318796805589174562640395915730354176) * (12263226549257826387458834422983658556155857702845860654760898028522377261735878909473102525258873236872651158262450632786830100439455790126115150640447488000000000000000000000 : Int) = (47392914263119728292251055625919818427002050518626453827201611960641741287049972756966343306605763044649382583933007083883930853841423445271199250718176165083318029251964192529 : Int) * 25717850084229149124112069527829025508359369293238602363853126822311760519203921926759335907051696526453954121852414869450166318796805589174562640395915730354176 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G026082F04LogY * q11EdgeS000G026082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G026082F04LogY) * q11EdgeS000G026082F04LogP6) / ((1 : Rat) - (q11EdgeS000G026082F04LogY ^ 2))))) + ((q11EdgeS000G026082F04LogUp - q11EdgeS000G026082F04LogDown) / q11EdgeS000G026082F04LogDown)) + ((q11EdgeS000G026082F04LogK : Rat) * L2.hi)) = N3.frac (47392914263119728292251055625919818427002050518626453827201611960641741287049972756966343306605763044649382583933007083883930853841423445271199250718176165083318029251964192529) (12263226549257826387458834422983658556155857702845860654760898028522377261735878909473102525258873236872651158262450632786830100439455790126115150640447488000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (12263226549257826387458834422983658556155857702845860654760898028522377261735878909473102525258873236872651158262450632786830100439455790126115150640447488000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (4249212888338 : Int) * 12263226549257826387458834422983658556155857702845860654760898028522377261735878909473102525258873236872651158262450632786830100439455790126115150640447488000000000000000000000 ≤ (47392914262413951234619153389342545435084882948977021848255481656334713540956848238098274604185898623115006427085888810429278174437809796561189998518288678331287954253883226351 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 76643002284107981758236603998912352767171172073339311228916705323622238811917628221150391452585818018455320577797569207342038625721922376771804609483028268169774210666725376 rfl
  have hInt115 : (47392914262413951234619153389342545435084882948977021848255481656334713540956848238098274604185898623115006427085888810429278174437809796561189998518288678331287954253883226351 : Int) * 1099511627776 < ((4249212888338 : Int)+1) * 12263226549257826387458834422983658556155857702845860654760898028522377261735878909473102525258873236872651158262450632786830100439455790126115150640447488000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12186583546973718405700597818984746203388686530772521343531981323198755022923961281251952133806287418854195837684653063579488061813733867749343346030964459731830225789333274623 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G026082F04LogY * q11EdgeS000G026082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS000G026082F04LogY) * q11EdgeS000G026082F04LogP6) / ((1 : Rat) - (q11EdgeS000G026082F04LogY ^ 2))))) + ((q11EdgeS000G026082F04LogK : Rat) * L2.lo))) = N3.frac (4249212888338) 1099511627776 := root129_rdn_cert (4249212888338 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (12263226549257826387458834422983658556155857702845860654760898028522377261735878909473102525258873236872651158262450632786830100439455790126115150640447488000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((4249212888402 : Int)-1) * 12263226549257826387458834422983658556155857702845860654760898028522377261735878909473102525258873236872651158262450632786830100439455790126115150640447488000000000000000000000 < (47392914263119728292251055625919818427002050518626453827201611960641741287049972756966343306605763044649382583933007083883930853841423445271199250718176165083318029251964192529 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3503451882849637538224142105995028779552944737632809966114641691661618971938590318480971618634127650699533170963266155424157500692922614750316797039514317915532972826248085503 rfl
  have hInt119 : (47392914263119728292251055625919818427002050518626453827201611960641741287049972756966343306605763044649382583933007083883930853841423445271199250718176165083318029251964192529 : Int) * 1099511627776 ≤ (4249212888402 : Int) * 12263226549257826387458834422983658556155857702845860654760898028522377261735878909473102525258873236872651158262450632786830100439455790126115150640447488000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8759774666408188849234692316988629776602912965213050688646256336860758289797288590992130906624745586173117987299184477362672599746533175375798353600933170084467027173751914496 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G026082F04LogY * q11EdgeS000G026082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G026082F04LogY) * q11EdgeS000G026082F04LogP6) / ((1 : Rat) - (q11EdgeS000G026082F04LogY ^ 2))))) + ((q11EdgeS000G026082F04LogUp - q11EdgeS000G026082F04LogDown) / q11EdgeS000G026082F04LogDown)) + ((q11EdgeS000G026082F04LogK : Rat) * L2.hi))) = N3.frac (4249212888402) 1099511627776 := root129_rup_cert (4249212888402 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G026082F04LogPositive.lo = N3.frac (2124606444169) (549755813888) := rfl
  have hBridge122 : q11EdgeS000G026082F04LogPositive.hi = N3.frac (2124606444201) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (4249212888338 : Int) * 549755813888 = (2124606444169 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G026082F04LogY * q11EdgeS000G026082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS000G026082F04LogY) * q11EdgeS000G026082F04LogP6) / ((1 : Rat) - (q11EdgeS000G026082F04LogY ^ 2))))) + ((q11EdgeS000G026082F04LogK : Rat) * L2.lo))) = q11EdgeS000G026082F04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (4249212888402 : Int) * 549755813888 = (2124606444201 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G026082F04LogY * q11EdgeS000G026082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G026082F04LogY) * q11EdgeS000G026082F04LogP6) / ((1 : Rat) - (q11EdgeS000G026082F04LogY ^ 2))))) + ((q11EdgeS000G026082F04LogUp - q11EdgeS000G026082F04LogDown) / q11EdgeS000G026082F04LogDown)) + ((q11EdgeS000G026082F04LogK : Rat) * L2.hi))) = q11EdgeS000G026082F04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G026082F04LogValue : QI := ⟨((2124606444169 : Rat) / 549755813888), ((2124606444201 : Rat) / 549755813888)⟩
theorem q11EdgeS000G026082F04LogValue_exact : logI q11EdgeS000G026082F04LogArgument = q11EdgeS000G026082F04LogValue := by
  refine q11LogI082_exact q11EdgeS000G026082F04LogArgument q11EdgeS000G026082F04LogK q11EdgeS000G026082F04LogPositive q11EdgeS000G026082F04LogValue q11EdgeS000G026082F04LogK_exact q11EdgeS000G026082F04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G026082F04LogArgument = N3.frac (1909014369439415582614813618636565684315161) (40033065183423689990269516606404025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (40033065183423689990269516606404025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40033065183423689990269516606404024999999 rfl
  have hInt7 : (0 : Int) * 40033065183423689990269516606404025000000 < (1909014369439415582614813618636565684315161 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1909014369439415582614813618636565684315160 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G026082F04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G026082F04LogPositive.lo = N3.frac (2124606444169) (549755813888) := rfl
  have hBridge10 : q11EdgeS000G026082F04LogPositive.hi = N3.frac (2124606444201) (549755813888) := rfl
  have hBridge11 : q11EdgeS000G026082F04LogValue.lo = N3.frac (2124606444169) (549755813888) := rfl
  have hBridge12 : q11EdgeS000G026082F04LogValue.hi = N3.frac (2124606444201) (549755813888) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2124606444169 : Int) * 549755813888 = (2124606444169 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS000G026082F04LogPositive.lo = q11EdgeS000G026082F04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2124606444201 : Int) * 549755813888 = (2124606444201 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS000G026082F04LogPositive.hi = q11EdgeS000G026082F04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G026082F04AtanMagnitude : Rat := ((15524039247871771021 : Rat) / 104609490000000000)
def q11EdgeS000G026082F04AtanReduced : Rat := ((104609490000000000 : Rat) / 15524039247871771021)
def q11EdgeS000G026082F04AtanRatio : Rat := ((104609490000000000 : Rat) / 15524039247871771021)
def q11EdgeS000G026082F04AtanDown : Rat := ((7409112331 : Rat) / 1099511627776)
def q11EdgeS000G026082F04AtanUp : Rat := ((1852278083 : Rat) / 274877906944)
def q11EdgeS000G026082F04AtanIndex : Nat := 0
theorem q11EdgeS000G026082F04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G026082F04AtanArgument = q11EdgeS000G026082F04AtanMagnitude := by
  have hBridge1 : q11EdgeS000G026082F04AtanArgument = N3.frac (15524039247871771021) (104609490000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (104609490000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 104609489999999999 rfl
  have hInt5 : (0 : Int) * 104609490000000000 ≤ (15524039247871771021 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15524039247871771021 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G026082F04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G026082F04AtanMagnitude = N3.frac (15524039247871771021) (104609490000000000) := rfl
  have hInt8 : (104609490000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (104609490000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (15524039247871771021 : Int) * 104609490000000000 = (15524039247871771021 : Int) * 104609490000000000 := rfl
  have hBridge11 : q11EdgeS000G026082F04AtanArgument = q11EdgeS000G026082F04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G026082F04AtanReduced_exact : q11AtanPArg082 q11EdgeS000G026082F04AtanMagnitude = q11EdgeS000G026082F04AtanReduced := by
  have hBridge1 : q11EdgeS000G026082F04AtanMagnitude = N3.frac (15524039247871771021) (104609490000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (104609490000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 104609489999999999 rfl
  have hInt5 : (1 : Int) * 104609490000000000 < (15524039247871771021 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15419429757871771020 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G026082F04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (104609490000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (15524039247871771021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (15524039247871771021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 104609490000000000 * (15524039247871771021 : Int) = (104609490000000000 : Int) * 1 * (15524039247871771021 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G026082F04AtanMagnitude) = N3.frac (104609490000000000) (15524039247871771021) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G026082F04AtanReduced = N3.frac (104609490000000000) (15524039247871771021) := rfl
  have hInt14 : (15524039247871771021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (15524039247871771021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (104609490000000000 : Int) * 15524039247871771021 = (104609490000000000 : Int) * 15524039247871771021 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G026082F04AtanMagnitude) = q11EdgeS000G026082F04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G026082F04AtanIndex_exact : atIdx q11EdgeS000G026082F04AtanReduced = q11EdgeS000G026082F04AtanIndex := by
  have hBridge1 : q11EdgeS000G026082F04AtanReduced = N3.frac (104609490000000000) (15524039247871771021) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (15524039247871771021 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15524039247871771020 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (104609490000000000 : Int) * 8 < (1 : Int) * 15524039247871771021 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14687163327871771020 rfl
  have hBridge13 : q11EdgeS000G026082F04AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G026082F04AtanIndex]
theorem q11EdgeS000G026082F04AtanRatio_exact : (q11EdgeS000G026082F04AtanReduced - (q11EdgeS000G026082F04AtanIndex : Rat) / 4) / (1 + q11EdgeS000G026082F04AtanReduced * ((q11EdgeS000G026082F04AtanIndex : Rat) / 4)) = q11EdgeS000G026082F04AtanRatio := by
  have hBridge1 : q11EdgeS000G026082F04AtanReduced = N3.frac (104609490000000000) (15524039247871771021) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G026082F04AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G026082F04AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G026082F04AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G026082F04AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (15524039247871771021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (15524039247871771021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((104609490000000000 : Int) * 1 - (0 : Int) * 15524039247871771021) * (15524039247871771021 : Int) = (104609490000000000 : Int) * 15524039247871771021 * 1 := rfl
  have hBridge16 : (q11EdgeS000G026082F04AtanReduced - ((q11EdgeS000G026082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (104609490000000000) (15524039247871771021) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (15524039247871771021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (104609490000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 15524039247871771021 * 1 := rfl
  have hBridge22 : (q11EdgeS000G026082F04AtanReduced * ((q11EdgeS000G026082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G026082F04AtanReduced * ((q11EdgeS000G026082F04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (15524039247871771021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (15524039247871771021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (104609490000000000 : Int) * 1 * (15524039247871771021 : Int) = (104609490000000000 : Int) * 15524039247871771021 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G026082F04AtanReduced - ((q11EdgeS000G026082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G026082F04AtanReduced * ((q11EdgeS000G026082F04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (104609490000000000) (15524039247871771021) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G026082F04AtanRatio = N3.frac (104609490000000000) (15524039247871771021) := rfl
  have hInt35 : (15524039247871771021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (15524039247871771021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (104609490000000000 : Int) * 15524039247871771021 = (104609490000000000 : Int) * 15524039247871771021 := rfl
  have hBridge38 : ((q11EdgeS000G026082F04AtanReduced - ((q11EdgeS000G026082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G026082F04AtanReduced * ((q11EdgeS000G026082F04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G026082F04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G026082F04AtanDown_exact : rdn q11EdgeS000G026082F04AtanRatio = q11EdgeS000G026082F04AtanDown := by
  have hBridge1 : q11EdgeS000G026082F04AtanRatio = N3.frac (104609490000000000) (15524039247871771021) := rfl
  have hInt2 : 0 < (15524039247871771021 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (7409112331 : Int) * 15524039247871771021 ≤ (104609490000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12382490061500440049 rfl
  have hInt4 : (104609490000000000 : Int) * 1099511627776 < ((7409112331 : Int)+1) * 15524039247871771021 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3141549186371330971 rfl
  have hBridge5 : (rdn q11EdgeS000G026082F04AtanRatio) = N3.frac (7409112331) 1099511627776 := root129_rdn_cert (7409112331 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G026082F04AtanDown = N3.frac (7409112331) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (7409112331 : Int) * 1099511627776 = (7409112331 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G026082F04AtanRatio) = q11EdgeS000G026082F04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G026082F04AtanUp_exact : rup q11EdgeS000G026082F04AtanRatio = q11EdgeS000G026082F04AtanUp := by
  have hBridge1 : q11EdgeS000G026082F04AtanRatio = N3.frac (104609490000000000) (15524039247871771021) := rfl
  have hInt2 : 0 < (15524039247871771021 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((7409112332 : Int)-1) * 15524039247871771021 < (104609490000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12382490061500440048 rfl
  have hInt4 : (104609490000000000 : Int) * 1099511627776 ≤ (7409112332 : Int) * 15524039247871771021 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3141549186371330972 rfl
  have hBridge5 : (rup q11EdgeS000G026082F04AtanRatio) = N3.frac (7409112332) 1099511627776 := root129_rup_cert (7409112332 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G026082F04AtanUp = N3.frac (1852278083) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (7409112332 : Int) * 274877906944 = (1852278083 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G026082F04AtanRatio) = q11EdgeS000G026082F04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G026082F04AtanH0 : Rat := ((8947360401860511942446386133813488912847821997066038892200874443718906457490402810317507129061910693470945531578031144911613 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS000G026082F04AtanH1 : Rat := ((2466997813924080984866527531071651724108922436540856850577565915544484303323067416677277159653513307 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS000G026082F04AtanH2 : Rat := ((1224385303912814803009202402405133128372314378863591063147772973467043882893 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS000G026082F04AtanH3 : Rat := ((144683552263996390671046076467185315578997378799375 : Rat) / (693 * 2 ^ 160))
def q11EdgeS000G026082F04AtanH4 : Rat := ((13297689961251120535485887 : Rat) / (99 * 2 ^ 80))
def q11EdgeS000G026082F04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G026082F04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G026082F04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G026082F04AtanP1 : Rat := ((54894945533376253561 : Rat) / (1 * 2 ^ 80))
def q11EdgeS000G026082F04AtanP2 : Rat := ((3013455045112345491564526152768165180721 : Rat) / (1 * 2 ^ 160))
def q11EdgeS000G026082F04AtanP3 : Rat := ((165423450568720086816949709747425913198283048825975484797481 : Rat) / (1 * 2 ^ 240))
def q11EdgeS000G026082F04AtanP4 : Rat := ((9080911308913048201688874065662211175422919204843634729757699176056126590079841 : Rat) / (1 * 2 ^ 320))
def q11EdgeS000G026082F04AtanP5 : Rat := ((498496131696202243681818045871873433132471012767637867303633776572254653895543773381684580450563801 : Rat) / (1 * 2 ^ 400))
def q11EdgeS000G026082F04AtanP6 : Rat := ((27364917998061778014561216074914461399190067548538215913984357951044448341276830898531891130385892290609766547583945361 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS000G026082F04AtanH6_exact : hsum (-q11EdgeS000G026082F04AtanDown ^ 2) 6 0 = q11EdgeS000G026082F04AtanH6 := by
  have hBridge1 : q11EdgeS000G026082F04AtanDown = N3.frac (7409112331) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (7409112331 : Int) * (7409112331 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (54894945533376253561 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G026082F04AtanDown * q11EdgeS000G026082F04AtanDown) = N3.frac (54894945533376253561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G026082F04AtanDown ^ 2) = (q11EdgeS000G026082F04AtanDown * q11EdgeS000G026082F04AtanDown) := pow_two q11EdgeS000G026082F04AtanDown
  have hBridge8 : (q11EdgeS000G026082F04AtanDown ^ 2) = N3.frac (54894945533376253561) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G026082F04AtanDown ^ 2)) = N3.frac (-54894945533376253561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (54894945533376253561) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G026082F04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G026082F04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G026082F04AtanH5_exact : hsum (-q11EdgeS000G026082F04AtanDown ^ 2) 5 1 = q11EdgeS000G026082F04AtanH5 := by
  have hBridge1 : q11EdgeS000G026082F04AtanDown = N3.frac (7409112331) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (7409112331 : Int) * (7409112331 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (54894945533376253561 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G026082F04AtanDown * q11EdgeS000G026082F04AtanDown) = N3.frac (54894945533376253561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G026082F04AtanDown ^ 2) = (q11EdgeS000G026082F04AtanDown * q11EdgeS000G026082F04AtanDown) := pow_two q11EdgeS000G026082F04AtanDown
  have hBridge8 : (q11EdgeS000G026082F04AtanDown ^ 2) = N3.frac (54894945533376253561) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G026082F04AtanDown ^ 2)) = N3.frac (-54894945533376253561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (54894945533376253561) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G026082F04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G026082F04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-54894945533376253561 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G026082F04AtanDown ^ 2)) * q11EdgeS000G026082F04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G026082F04AtanDown ^ 2)) * q11EdgeS000G026082F04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G026082F04AtanDown ^ 2)) * q11EdgeS000G026082F04AtanH6)) = q11EdgeS000G026082F04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G026082F04AtanDown ^ 2) 5 0 q11EdgeS000G026082F04AtanH6 q11EdgeS000G026082F04AtanH5 q11EdgeS000G026082F04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_ff6349777f1ff249 : q11EdgeS000G026082F04AtanH4 = N3.frac (13297689961251120535485887) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G026082F04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G026082F04AtanH4_exact : hsum (-q11EdgeS000G026082F04AtanDown ^ 2) 4 2 = q11EdgeS000G026082F04AtanH4 := by
  have hBridge1 : q11EdgeS000G026082F04AtanDown = N3.frac (7409112331) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (7409112331 : Int) * (7409112331 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (54894945533376253561 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G026082F04AtanDown * q11EdgeS000G026082F04AtanDown) = N3.frac (54894945533376253561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G026082F04AtanDown ^ 2) = (q11EdgeS000G026082F04AtanDown * q11EdgeS000G026082F04AtanDown) := pow_two q11EdgeS000G026082F04AtanDown
  have hBridge8 : (q11EdgeS000G026082F04AtanDown ^ 2) = N3.frac (54894945533376253561) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G026082F04AtanDown ^ 2)) = N3.frac (-54894945533376253561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (54894945533376253561) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G026082F04AtanH4 = N3.frac (13297689961251120535485887) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_ff6349777f1ff249
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G026082F04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-54894945533376253561 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-54894945533376253561 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G026082F04AtanDown ^ 2)) * q11EdgeS000G026082F04AtanH5) = N3.frac (-54894945533376253561) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-54894945533376253561 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13297689961251120535485887 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G026082F04AtanDown ^ 2)) * q11EdgeS000G026082F04AtanH5)) = N3.frac (13297689961251120535485887) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13297689961251120535485887 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13297689961251120535485887 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G026082F04AtanDown ^ 2)) * q11EdgeS000G026082F04AtanH5)) = q11EdgeS000G026082F04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G026082F04AtanDown ^ 2) 4 1 q11EdgeS000G026082F04AtanH5 q11EdgeS000G026082F04AtanH4 q11EdgeS000G026082F04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_e83dfe86ab0856ab : q11EdgeS000G026082F04AtanH3 = N3.frac (144683552263996390671046076467185315578997378799375) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G026082F04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G026082F04AtanH3_exact : hsum (-q11EdgeS000G026082F04AtanDown ^ 2) 3 3 = q11EdgeS000G026082F04AtanH3 := by
  have hBridge1 : q11EdgeS000G026082F04AtanDown = N3.frac (7409112331) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (7409112331 : Int) * (7409112331 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (54894945533376253561 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G026082F04AtanDown * q11EdgeS000G026082F04AtanDown) = N3.frac (54894945533376253561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G026082F04AtanDown ^ 2) = (q11EdgeS000G026082F04AtanDown * q11EdgeS000G026082F04AtanDown) := pow_two q11EdgeS000G026082F04AtanDown
  have hBridge8 : (q11EdgeS000G026082F04AtanDown ^ 2) = N3.frac (54894945533376253561) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G026082F04AtanDown ^ 2)) = N3.frac (-54894945533376253561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (54894945533376253561) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G026082F04AtanH3 = N3.frac (144683552263996390671046076467185315578997378799375) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_e83dfe86ab0856ab
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G026082F04AtanH4 = N3.frac (13297689961251120535485887) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_ff6349777f1ff249
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-54894945533376253561 : Int) * (13297689961251120535485887 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-729975966142604445531710246671909562848993607 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G026082F04AtanDown ^ 2)) * q11EdgeS000G026082F04AtanH4) = N3.frac (-729975966142604445531710246671909562848993607) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-729975966142604445531710246671909562848993607 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144683552263996390671046076467185315578997378799375 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G026082F04AtanDown ^ 2)) * q11EdgeS000G026082F04AtanH4)) = N3.frac (144683552263996390671046076467185315578997378799375) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144683552263996390671046076467185315578997378799375 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144683552263996390671046076467185315578997378799375 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G026082F04AtanDown ^ 2)) * q11EdgeS000G026082F04AtanH4)) = q11EdgeS000G026082F04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G026082F04AtanDown ^ 2) 3 2 q11EdgeS000G026082F04AtanH4 q11EdgeS000G026082F04AtanH3 q11EdgeS000G026082F04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_9517fdb40ac7a68a : q11EdgeS000G026082F04AtanH2 = N3.frac (1224385303912814803009202402405133128372314378863591063147772973467043882893) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G026082F04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G026082F04AtanH2_exact : hsum (-q11EdgeS000G026082F04AtanDown ^ 2) 2 4 = q11EdgeS000G026082F04AtanH2 := by
  have hBridge1 : q11EdgeS000G026082F04AtanDown = N3.frac (7409112331) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (7409112331 : Int) * (7409112331 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (54894945533376253561 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G026082F04AtanDown * q11EdgeS000G026082F04AtanDown) = N3.frac (54894945533376253561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G026082F04AtanDown ^ 2) = (q11EdgeS000G026082F04AtanDown * q11EdgeS000G026082F04AtanDown) := pow_two q11EdgeS000G026082F04AtanDown
  have hBridge8 : (q11EdgeS000G026082F04AtanDown ^ 2) = N3.frac (54894945533376253561) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G026082F04AtanDown ^ 2)) = N3.frac (-54894945533376253561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (54894945533376253561) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G026082F04AtanH2 = N3.frac (1224385303912814803009202402405133128372314378863591063147772973467043882893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_9517fdb40ac7a68a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G026082F04AtanH3 = N3.frac (144683552263996390671046076467185315578997378799375) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_e83dfe86ab0856ab
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-54894945533376253561 : Int) * (144683552263996390671046076467185315578997378799375 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-7942395721107478404553121941880619226392334242574966100024805748324375 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G026082F04AtanDown ^ 2)) * q11EdgeS000G026082F04AtanH3) = N3.frac (-7942395721107478404553121941880619226392334242574966100024805748324375) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-7942395721107478404553121941880619226392334242574966100024805748324375 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1224385303912814803009202402405133128372314378863591063147772973467043882893 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G026082F04AtanDown ^ 2)) * q11EdgeS000G026082F04AtanH3)) = N3.frac (1224385303912814803009202402405133128372314378863591063147772973467043882893) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1224385303912814803009202402405133128372314378863591063147772973467043882893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1224385303912814803009202402405133128372314378863591063147772973467043882893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G026082F04AtanDown ^ 2)) * q11EdgeS000G026082F04AtanH3)) = q11EdgeS000G026082F04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G026082F04AtanDown ^ 2) 2 3 q11EdgeS000G026082F04AtanH3 q11EdgeS000G026082F04AtanH2 q11EdgeS000G026082F04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_c6ae71c502b4884d : q11EdgeS000G026082F04AtanH1 = N3.frac (2466997813924080984866527531071651724108922436540856850577565915544484303323067416677277159653513307) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G026082F04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G026082F04AtanH1_exact : hsum (-q11EdgeS000G026082F04AtanDown ^ 2) 1 5 = q11EdgeS000G026082F04AtanH1 := by
  have hBridge1 : q11EdgeS000G026082F04AtanDown = N3.frac (7409112331) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (7409112331 : Int) * (7409112331 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (54894945533376253561 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G026082F04AtanDown * q11EdgeS000G026082F04AtanDown) = N3.frac (54894945533376253561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G026082F04AtanDown ^ 2) = (q11EdgeS000G026082F04AtanDown * q11EdgeS000G026082F04AtanDown) := pow_two q11EdgeS000G026082F04AtanDown
  have hBridge8 : (q11EdgeS000G026082F04AtanDown ^ 2) = N3.frac (54894945533376253561) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G026082F04AtanDown ^ 2)) = N3.frac (-54894945533376253561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (54894945533376253561) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G026082F04AtanH1 = N3.frac (2466997813924080984866527531071651724108922436540856850577565915544484303323067416677277159653513307) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_c6ae71c502b4884d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G026082F04AtanH2 = N3.frac (1224385303912814803009202402405133128372314378863591063147772973467043882893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_9517fdb40ac7a68a
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-54894945533376253561 : Int) * (1224385303912814803009202402405133128372314378863591063147772973467043882893 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-67212564570160299722539554180968257201286781077098711267141490179479953572418599244050758231973 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G026082F04AtanDown ^ 2)) * q11EdgeS000G026082F04AtanH2) = N3.frac (-67212564570160299722539554180968257201286781077098711267141490179479953572418599244050758231973) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-67212564570160299722539554180968257201286781077098711267141490179479953572418599244050758231973 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2466997813924080984866527531071651724108922436540856850577565915544484303323067416677277159653513307 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G026082F04AtanDown ^ 2)) * q11EdgeS000G026082F04AtanH2)) = N3.frac (2466997813924080984866527531071651724108922436540856850577565915544484303323067416677277159653513307) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2466997813924080984866527531071651724108922436540856850577565915544484303323067416677277159653513307 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2466997813924080984866527531071651724108922436540856850577565915544484303323067416677277159653513307 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G026082F04AtanDown ^ 2)) * q11EdgeS000G026082F04AtanH2)) = q11EdgeS000G026082F04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G026082F04AtanDown ^ 2) 1 4 q11EdgeS000G026082F04AtanH2 q11EdgeS000G026082F04AtanH1 q11EdgeS000G026082F04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_27c40bcfce25039f : q11EdgeS000G026082F04AtanH0 = N3.frac (8947360401860511942446386133813488912847821997066038892200874443718906457490402810317507129061910693470945531578031144911613) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G026082F04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G026082F04AtanH0_exact : hsum (-q11EdgeS000G026082F04AtanDown ^ 2) 0 6 = q11EdgeS000G026082F04AtanH0 := by
  have hBridge1 : q11EdgeS000G026082F04AtanDown = N3.frac (7409112331) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (7409112331 : Int) * (7409112331 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (54894945533376253561 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G026082F04AtanDown * q11EdgeS000G026082F04AtanDown) = N3.frac (54894945533376253561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G026082F04AtanDown ^ 2) = (q11EdgeS000G026082F04AtanDown * q11EdgeS000G026082F04AtanDown) := pow_two q11EdgeS000G026082F04AtanDown
  have hBridge8 : (q11EdgeS000G026082F04AtanDown ^ 2) = N3.frac (54894945533376253561) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G026082F04AtanDown ^ 2)) = N3.frac (-54894945533376253561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (54894945533376253561) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G026082F04AtanH0 = N3.frac (8947360401860511942446386133813488912847821997066038892200874443718906457490402810317507129061910693470945531578031144911613) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_27c40bcfce25039f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G026082F04AtanH1 = N3.frac (2466997813924080984866527531071651724108922436540856850577565915544484303323067416677277159653513307) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_c6ae71c502b4884d
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-54894945533376253561 : Int) * (2466997813924080984866527531071651724108922436540856850577565915544484303323067416677277159653513307 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-135425710626320711373797176947231704608575087220579757360226694437552797951929074214020053766892454458959307538919636227 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G026082F04AtanDown ^ 2)) * q11EdgeS000G026082F04AtanH1) = N3.frac (-135425710626320711373797176947231704608575087220579757360226694437552797951929074214020053766892454458959307538919636227) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-135425710626320711373797176947231704608575087220579757360226694437552797951929074214020053766892454458959307538919636227 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8947360401860511942446386133813488912847821997066038892200874443718906457490402810317507129061910693470945531578031144911613 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G026082F04AtanDown ^ 2)) * q11EdgeS000G026082F04AtanH1)) = N3.frac (8947360401860511942446386133813488912847821997066038892200874443718906457490402810317507129061910693470945531578031144911613) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8947360401860511942446386133813488912847821997066038892200874443718906457490402810317507129061910693470945531578031144911613 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8947360401860511942446386133813488912847821997066038892200874443718906457490402810317507129061910693470945531578031144911613 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G026082F04AtanDown ^ 2)) * q11EdgeS000G026082F04AtanH1)) = q11EdgeS000G026082F04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G026082F04AtanDown ^ 2) 0 5 q11EdgeS000G026082F04AtanH1 q11EdgeS000G026082F04AtanH0 q11EdgeS000G026082F04AtanH1_exact hBridge33
theorem q11EdgeS000G026082F04AtanP0_exact : (q11EdgeS000G026082F04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G026082F04AtanP0 := by
  have hBridge1 : q11EdgeS000G026082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G026082F04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_0a2a0c87b98ac01c : q11EdgeS000G026082F04AtanP1 = N3.frac (54894945533376253561) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G026082F04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G026082F04AtanP1_exact : (q11EdgeS000G026082F04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G026082F04AtanP1 := by
  have hBridge1 : q11EdgeS000G026082F04AtanP1 = N3.frac (54894945533376253561) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_0a2a0c87b98ac01c
  have hBridge2 : q11EdgeS000G026082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G026082F04AtanDown = N3.frac (7409112331) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (7409112331 : Int) * (7409112331 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (54894945533376253561 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G026082F04AtanDown * q11EdgeS000G026082F04AtanDown) = N3.frac (54894945533376253561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G026082F04AtanDown ^ 2) = (q11EdgeS000G026082F04AtanDown * q11EdgeS000G026082F04AtanDown) := pow_two q11EdgeS000G026082F04AtanDown
  have hBridge10 : (q11EdgeS000G026082F04AtanDown ^ 2) = N3.frac (54894945533376253561) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (54894945533376253561 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (54894945533376253561 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G026082F04AtanP0 * (q11EdgeS000G026082F04AtanDown ^ 2)) = N3.frac (54894945533376253561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (54894945533376253561 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (54894945533376253561 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G026082F04AtanP0 * (q11EdgeS000G026082F04AtanDown ^ 2)) = q11EdgeS000G026082F04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G026082F04AtanDown ^ 2) 0 q11EdgeS000G026082F04AtanP0 q11EdgeS000G026082F04AtanP1 q11EdgeS000G026082F04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_75f3061b6cf34bd8 : q11EdgeS000G026082F04AtanP2 = N3.frac (3013455045112345491564526152768165180721) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G026082F04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G026082F04AtanP2_exact : (q11EdgeS000G026082F04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G026082F04AtanP2 := by
  have hBridge1 : q11EdgeS000G026082F04AtanP2 = N3.frac (3013455045112345491564526152768165180721) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_75f3061b6cf34bd8
  have hBridge2 : q11EdgeS000G026082F04AtanP1 = N3.frac (54894945533376253561) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_0a2a0c87b98ac01c
  have hBridge3 : q11EdgeS000G026082F04AtanDown = N3.frac (7409112331) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (7409112331 : Int) * (7409112331 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (54894945533376253561 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G026082F04AtanDown * q11EdgeS000G026082F04AtanDown) = N3.frac (54894945533376253561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G026082F04AtanDown ^ 2) = (q11EdgeS000G026082F04AtanDown * q11EdgeS000G026082F04AtanDown) := pow_two q11EdgeS000G026082F04AtanDown
  have hBridge10 : (q11EdgeS000G026082F04AtanDown ^ 2) = N3.frac (54894945533376253561) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (54894945533376253561 : Int) * (54894945533376253561 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (3013455045112345491564526152768165180721 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G026082F04AtanP1 * (q11EdgeS000G026082F04AtanDown ^ 2)) = N3.frac (3013455045112345491564526152768165180721) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3013455045112345491564526152768165180721 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (3013455045112345491564526152768165180721 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G026082F04AtanP1 * (q11EdgeS000G026082F04AtanDown ^ 2)) = q11EdgeS000G026082F04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G026082F04AtanDown ^ 2) 1 q11EdgeS000G026082F04AtanP1 q11EdgeS000G026082F04AtanP2 q11EdgeS000G026082F04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_4bde240dbcc705a7 : q11EdgeS000G026082F04AtanP3 = N3.frac (165423450568720086816949709747425913198283048825975484797481) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G026082F04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G026082F04AtanP3_exact : (q11EdgeS000G026082F04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G026082F04AtanP3 := by
  have hBridge1 : q11EdgeS000G026082F04AtanP3 = N3.frac (165423450568720086816949709747425913198283048825975484797481) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_4bde240dbcc705a7
  have hBridge2 : q11EdgeS000G026082F04AtanP2 = N3.frac (3013455045112345491564526152768165180721) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_75f3061b6cf34bd8
  have hBridge3 : q11EdgeS000G026082F04AtanDown = N3.frac (7409112331) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (7409112331 : Int) * (7409112331 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (54894945533376253561 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G026082F04AtanDown * q11EdgeS000G026082F04AtanDown) = N3.frac (54894945533376253561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G026082F04AtanDown ^ 2) = (q11EdgeS000G026082F04AtanDown * q11EdgeS000G026082F04AtanDown) := pow_two q11EdgeS000G026082F04AtanDown
  have hBridge10 : (q11EdgeS000G026082F04AtanDown ^ 2) = N3.frac (54894945533376253561) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3013455045112345491564526152768165180721 : Int) * (54894945533376253561 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (165423450568720086816949709747425913198283048825975484797481 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G026082F04AtanP2 * (q11EdgeS000G026082F04AtanDown ^ 2)) = N3.frac (165423450568720086816949709747425913198283048825975484797481) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (165423450568720086816949709747425913198283048825975484797481 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (165423450568720086816949709747425913198283048825975484797481 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G026082F04AtanP2 * (q11EdgeS000G026082F04AtanDown ^ 2)) = q11EdgeS000G026082F04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G026082F04AtanDown ^ 2) 2 q11EdgeS000G026082F04AtanP2 q11EdgeS000G026082F04AtanP3 q11EdgeS000G026082F04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_afe9b83fc7b591b6 : q11EdgeS000G026082F04AtanP4 = N3.frac (9080911308913048201688874065662211175422919204843634729757699176056126590079841) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G026082F04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G026082F04AtanP4_exact : (q11EdgeS000G026082F04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G026082F04AtanP4 := by
  have hBridge1 : q11EdgeS000G026082F04AtanP4 = N3.frac (9080911308913048201688874065662211175422919204843634729757699176056126590079841) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_afe9b83fc7b591b6
  have hBridge2 : q11EdgeS000G026082F04AtanP3 = N3.frac (165423450568720086816949709747425913198283048825975484797481) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_4bde240dbcc705a7
  have hBridge3 : q11EdgeS000G026082F04AtanDown = N3.frac (7409112331) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (7409112331 : Int) * (7409112331 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (54894945533376253561 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G026082F04AtanDown * q11EdgeS000G026082F04AtanDown) = N3.frac (54894945533376253561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G026082F04AtanDown ^ 2) = (q11EdgeS000G026082F04AtanDown * q11EdgeS000G026082F04AtanDown) := pow_two q11EdgeS000G026082F04AtanDown
  have hBridge10 : (q11EdgeS000G026082F04AtanDown ^ 2) = N3.frac (54894945533376253561) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (165423450568720086816949709747425913198283048825975484797481 : Int) * (54894945533376253561 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (9080911308913048201688874065662211175422919204843634729757699176056126590079841 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G026082F04AtanP3 * (q11EdgeS000G026082F04AtanDown ^ 2)) = N3.frac (9080911308913048201688874065662211175422919204843634729757699176056126590079841) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9080911308913048201688874065662211175422919204843634729757699176056126590079841 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (9080911308913048201688874065662211175422919204843634729757699176056126590079841 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G026082F04AtanP3 * (q11EdgeS000G026082F04AtanDown ^ 2)) = q11EdgeS000G026082F04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G026082F04AtanDown ^ 2) 3 q11EdgeS000G026082F04AtanP3 q11EdgeS000G026082F04AtanP4 q11EdgeS000G026082F04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_7f1ba3bea59114ae : q11EdgeS000G026082F04AtanP5 = N3.frac (498496131696202243681818045871873433132471012767637867303633776572254653895543773381684580450563801) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G026082F04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G026082F04AtanP5_exact : (q11EdgeS000G026082F04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G026082F04AtanP5 := by
  have hBridge1 : q11EdgeS000G026082F04AtanP5 = N3.frac (498496131696202243681818045871873433132471012767637867303633776572254653895543773381684580450563801) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_7f1ba3bea59114ae
  have hBridge2 : q11EdgeS000G026082F04AtanP4 = N3.frac (9080911308913048201688874065662211175422919204843634729757699176056126590079841) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_afe9b83fc7b591b6
  have hBridge3 : q11EdgeS000G026082F04AtanDown = N3.frac (7409112331) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (7409112331 : Int) * (7409112331 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (54894945533376253561 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G026082F04AtanDown * q11EdgeS000G026082F04AtanDown) = N3.frac (54894945533376253561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G026082F04AtanDown ^ 2) = (q11EdgeS000G026082F04AtanDown * q11EdgeS000G026082F04AtanDown) := pow_two q11EdgeS000G026082F04AtanDown
  have hBridge10 : (q11EdgeS000G026082F04AtanDown ^ 2) = N3.frac (54894945533376253561) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (9080911308913048201688874065662211175422919204843634729757699176056126590079841 : Int) * (54894945533376253561 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (498496131696202243681818045871873433132471012767637867303633776572254653895543773381684580450563801 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G026082F04AtanP4 * (q11EdgeS000G026082F04AtanDown ^ 2)) = N3.frac (498496131696202243681818045871873433132471012767637867303633776572254653895543773381684580450563801) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (498496131696202243681818045871873433132471012767637867303633776572254653895543773381684580450563801 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (498496131696202243681818045871873433132471012767637867303633776572254653895543773381684580450563801 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G026082F04AtanP4 * (q11EdgeS000G026082F04AtanDown ^ 2)) = q11EdgeS000G026082F04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G026082F04AtanDown ^ 2) 4 q11EdgeS000G026082F04AtanP4 q11EdgeS000G026082F04AtanP5 q11EdgeS000G026082F04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_6d3f24e518b0dece : q11EdgeS000G026082F04AtanP6 = N3.frac (27364917998061778014561216074914461399190067548538215913984357951044448341276830898531891130385892290609766547583945361) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS000G026082F04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G026082F04AtanP6_exact : (q11EdgeS000G026082F04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G026082F04AtanP6 := by
  have hBridge1 : q11EdgeS000G026082F04AtanP6 = N3.frac (27364917998061778014561216074914461399190067548538215913984357951044448341276830898531891130385892290609766547583945361) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_6d3f24e518b0dece
  have hBridge2 : q11EdgeS000G026082F04AtanP5 = N3.frac (498496131696202243681818045871873433132471012767637867303633776572254653895543773381684580450563801) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_7f1ba3bea59114ae
  have hBridge3 : q11EdgeS000G026082F04AtanDown = N3.frac (7409112331) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (7409112331 : Int) * (7409112331 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (54894945533376253561 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G026082F04AtanDown * q11EdgeS000G026082F04AtanDown) = N3.frac (54894945533376253561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G026082F04AtanDown ^ 2) = (q11EdgeS000G026082F04AtanDown * q11EdgeS000G026082F04AtanDown) := pow_two q11EdgeS000G026082F04AtanDown
  have hBridge10 : (q11EdgeS000G026082F04AtanDown ^ 2) = N3.frac (54894945533376253561) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (498496131696202243681818045871873433132471012767637867303633776572254653895543773381684580450563801 : Int) * (54894945533376253561 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (27364917998061778014561216074914461399190067548538215913984357951044448341276830898531891130385892290609766547583945361 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G026082F04AtanP5 * (q11EdgeS000G026082F04AtanDown ^ 2)) = N3.frac (27364917998061778014561216074914461399190067548538215913984357951044448341276830898531891130385892290609766547583945361) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (27364917998061778014561216074914461399190067548538215913984357951044448341276830898531891130385892290609766547583945361 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (27364917998061778014561216074914461399190067548538215913984357951044448341276830898531891130385892290609766547583945361 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G026082F04AtanP5 * (q11EdgeS000G026082F04AtanDown ^ 2)) = q11EdgeS000G026082F04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G026082F04AtanDown ^ 2) 5 q11EdgeS000G026082F04AtanP5 q11EdgeS000G026082F04AtanP6 q11EdgeS000G026082F04AtanP5_exact hBridge19
def q11EdgeS000G026082F04AtanSeries : QI := ⟨((1041847408661296569278174135571129289702040967349182802735218807758944403647361749453213516171434288521030446718715212600817997126091699513022389981560139120749 : Rat) / (45045 * 2 ^ 520)), ((1041847408801915732727158007038769113955440583952796916846341232409526244097806854740930515454628600517240824737366716203460846930864125456073000067662331281299 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS000G026082F04AtanShifted : QI := ⟨((1041847408661296569278174135571129289702040967349182802735218807758944403647361749453213516171434288521030446718715212600817997126091699513022389981560139120749 : Rat) / (45045 * 2 ^ 520)), ((1041847408801915732727158007038769113955440583952796916846341232409526244097806854740930515454628600517240824737366716203460846930864125456073000067662331281299 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS000G026082F04AtanPositive : QI := ⟨((4612402933384323588480113935704939106174028946667900873313733123346731868869132430002523143514613002666620170025594355526724705722201848817442311248680479153074062956438968057 : Rat) / (859165191650390625 * 2 ^ 520)), ((4612402933387005686186375492291568937693762355030101944247854764646703827427517880777388274530840016334029344478426378282824857369223057848905095252123630297328623288945780999 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS000G026082F04AtanValue : QI := ⟨((429924956497 : Rat) / 274877906944), ((859849912995 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_69a21f1e4078bec0 : q11EdgeS000G026082F04AtanSeries.lo = N3.frac (1041847408661296569278174135571129289702040967349182802735218807758944403647361749453213516171434288521030446718715212600817997126091699513022389981560139120749) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G026082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_3b6e38ea6f28d68d : q11EdgeS000G026082F04AtanSeries.hi = N3.frac (1041847408801915732727158007038769113955440583952796916846341232409526244097806854740930515454628600517240824737366716203460846930864125456073000067662331281299) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G026082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G026082F04AtanSeries_exact : atser q11EdgeS000G026082F04AtanRatio = q11EdgeS000G026082F04AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G026082F04AtanRatio q11EdgeS000G026082F04AtanDown q11EdgeS000G026082F04AtanUp q11EdgeS000G026082F04AtanH0 q11EdgeS000G026082F04AtanP6 q11EdgeS000G026082F04AtanSeries
    q11EdgeS000G026082F04AtanDown_exact q11EdgeS000G026082F04AtanUp_exact q11EdgeS000G026082F04AtanH0_exact q11EdgeS000G026082F04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G026082F04AtanDown = N3.frac (7409112331) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G026082F04AtanUp = N3.frac (1852278083) (274877906944) := rfl
  have hBridge6 : q11EdgeS000G026082F04AtanH0 = N3.frac (8947360401860511942446386133813488912847821997066038892200874443718906457490402810317507129061910693470945531578031144911613) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_27c40bcfce25039f
  have hBridge7 : q11EdgeS000G026082F04AtanP6 = N3.frac (27364917998061778014561216074914461399190067548538215913984357951044448341276830898531891130385892290609766547583945361) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_6d3f24e518b0dece
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (7409112331 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7409112331 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G026082F04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (7409112331 : Int) * (8947360401860511942446386133813488912847821997066038892200874443718906457490402810317507129061910693470945531578031144911613 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (66291998283325834374752281810424936758312582284955034577531078569940515332027670776080496095113010981416343728244140444466679783399903 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G026082F04AtanDown * q11EdgeS000G026082F04AtanH0) = N3.frac (66291998283325834374752281810424936758312582284955034577531078569940515332027670776080496095113010981416343728244140444466679783399903) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (7409112331 : Int) * (27364917998061778014561216074914461399190067548538215913984357951044448341276830898531891130385892290609766547583945361 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (202749751376243353587470203575004155722962642886597436553041941836201316534446664094914444370891643358794656836735507831815346491 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G026082F04AtanDown * q11EdgeS000G026082F04AtanP6) = N3.frac (202749751376243353587470203575004155722962642886597436553041941836201316534446664094914444370891643358794656836735507831815346491) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (202749751376243353587470203575004155722962642886597436553041941836201316534446664094914444370891643358794656836735507831815346491 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (202749751376243353587470203575004155722962642886597436553041941836201316534446664094914444370891643358794656836735507831815346491 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G026082F04AtanDown * q11EdgeS000G026082F04AtanP6) / (13 : Rat)) = N3.frac (202749751376243353587470203575004155722962642886597436553041941836201316534446664094914444370891643358794656836735507831815346491) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((66291998283325834374752281810424936758312582284955034577531078569940515332027670776080496095113010981416343728244140444466679783399903 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (202749751376243353587470203575004155722962642886597436553041941836201316534446664094914444370891643358794656836735507831815346491 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (1041847408661296569278174135571129289702040967349182802735218807758944403647361749453213516171434288521030446718715212600817997126091699513022389981560139120749 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G026082F04AtanDown * q11EdgeS000G026082F04AtanH0) - ((q11EdgeS000G026082F04AtanDown * q11EdgeS000G026082F04AtanP6) / (13 : Rat))) = N3.frac (1041847408661296569278174135571129289702040967349182802735218807758944403647361749453213516171434288521030446718715212600817997126091699513022389981560139120749) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((66291998283325834374752281810424936758312582284955034577531078569940515332027670776080496095113010981416343728244140444466679783399903 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (202749751376243353587470203575004155722962642886597436553041941836201316534446664094914444370891643358794656836735507831815346491 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (1041847408661296569278174136976185066739407407710351313509997606919075518851481984765794173096309412104745828896472312091097085602538671391599459256040490303379 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G026082F04AtanDown * q11EdgeS000G026082F04AtanH0) + ((q11EdgeS000G026082F04AtanDown * q11EdgeS000G026082F04AtanP6) / (13 : Rat))) = N3.frac (1041847408661296569278174136976185066739407407710351313509997606919075518851481984765794173096309412104745828896472312091097085602538671391599459256040490303379) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1852278083 : Int) * 1099511627776 - (7409112331 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS000G026082F04AtanUp - q11EdgeS000G026082F04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((1041847408661296569278174136976185066739407407710351313509997606919075518851481984765794173096309412104745828896472312091097085602538671391599459256040490303379 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (1041847408801915732727158007038769113955440583952796916846341232409526244097806854740930515454628600517240824737366716203460846930864125456073000067662331281299 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G026082F04AtanDown * q11EdgeS000G026082F04AtanH0) + ((q11EdgeS000G026082F04AtanDown * q11EdgeS000G026082F04AtanP6) / (13 : Rat))) + (q11EdgeS000G026082F04AtanUp - q11EdgeS000G026082F04AtanDown)) = N3.frac (1041847408801915732727158007038769113955440583952796916846341232409526244097806854740930515454628600517240824737366716203460846930864125456073000067662331281299) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G026082F04AtanSeries.lo = N3.frac (1041847408661296569278174135571129289702040967349182802735218807758944403647361749453213516171434288521030446718715212600817997126091699513022389981560139120749) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_69a21f1e4078bec0
  have hBridge52 : q11EdgeS000G026082F04AtanSeries.hi = N3.frac (1041847408801915732727158007038769113955440583952796916846341232409526244097806854740930515454628600517240824737366716203460846930864125456073000067662331281299) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3b6e38ea6f28d68d
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (1041847408661296569278174135571129289702040967349182802735218807758944403647361749453213516171434288521030446718715212600817997126091699513022389981560139120749 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (1041847408661296569278174135571129289702040967349182802735218807758944403647361749453213516171434288521030446718715212600817997126091699513022389981560139120749 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G026082F04AtanDown * q11EdgeS000G026082F04AtanH0) - ((q11EdgeS000G026082F04AtanDown * q11EdgeS000G026082F04AtanP6) / (13 : Rat))) = q11EdgeS000G026082F04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (1041847408801915732727158007038769113955440583952796916846341232409526244097806854740930515454628600517240824737366716203460846930864125456073000067662331281299 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (1041847408801915732727158007038769113955440583952796916846341232409526244097806854740930515454628600517240824737366716203460846930864125456073000067662331281299 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G026082F04AtanDown * q11EdgeS000G026082F04AtanH0) + ((q11EdgeS000G026082F04AtanDown * q11EdgeS000G026082F04AtanP6) / (13 : Rat))) + (q11EdgeS000G026082F04AtanUp - q11EdgeS000G026082F04AtanDown)) = q11EdgeS000G026082F04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_386bdb2ef7c50117 : q11EdgeS000G026082F04AtanShifted.lo = N3.frac (1041847408661296569278174135571129289702040967349182802735218807758944403647361749453213516171434288521030446718715212600817997126091699513022389981560139120749) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G026082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_6101410b79f9a604 : q11EdgeS000G026082F04AtanShifted.hi = N3.frac (1041847408801915732727158007038769113955440583952796916846341232409526244097806854740930515454628600517240824737366716203460846930864125456073000067662331281299) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G026082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G026082F04AtanShifted_exact : atanS q11EdgeS000G026082F04AtanReduced = q11EdgeS000G026082F04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G026082F04AtanReduced q11EdgeS000G026082F04AtanRatio q11EdgeS000G026082F04AtanIndex q11EdgeS000G026082F04AtanSeries q11EdgeS000G026082F04AtanShifted
    q11EdgeS000G026082F04AtanIndex_exact q11EdgeS000G026082F04AtanRatio_exact q11EdgeS000G026082F04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G026082F04AtanSeries.lo = N3.frac (1041847408661296569278174135571129289702040967349182802735218807758944403647361749453213516171434288521030446718715212600817997126091699513022389981560139120749) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_69a21f1e4078bec0
  have hBridge5 : q11EdgeS000G026082F04AtanSeries.hi = N3.frac (1041847408801915732727158007038769113955440583952796916846341232409526244097806854740930515454628600517240824737366716203460846930864125456073000067662331281299) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3b6e38ea6f28d68d
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (1041847408661296569278174135571129289702040967349182802735218807758944403647361749453213516171434288521030446718715212600817997126091699513022389981560139120749 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (1041847408661296569278174135571129289702040967349182802735218807758944403647361749453213516171434288521030446718715212600817997126091699513022389981560139120749 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G026082F04AtanSeries.lo) = N3.frac (1041847408661296569278174135571129289702040967349182802735218807758944403647361749453213516171434288521030446718715212600817997126091699513022389981560139120749) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (1041847408801915732727158007038769113955440583952796916846341232409526244097806854740930515454628600517240824737366716203460846930864125456073000067662331281299 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (1041847408801915732727158007038769113955440583952796916846341232409526244097806854740930515454628600517240824737366716203460846930864125456073000067662331281299 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G026082F04AtanSeries.hi) = N3.frac (1041847408801915732727158007038769113955440583952796916846341232409526244097806854740930515454628600517240824737366716203460846930864125456073000067662331281299) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G026082F04AtanShifted.lo = N3.frac (1041847408661296569278174135571129289702040967349182802735218807758944403647361749453213516171434288521030446718715212600817997126091699513022389981560139120749) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_386bdb2ef7c50117
  have hBridge17 : q11EdgeS000G026082F04AtanShifted.hi = N3.frac (1041847408801915732727158007038769113955440583952796916846341232409526244097806854740930515454628600517240824737366716203460846930864125456073000067662331281299) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6101410b79f9a604
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (1041847408661296569278174135571129289702040967349182802735218807758944403647361749453213516171434288521030446718715212600817997126091699513022389981560139120749 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (1041847408661296569278174135571129289702040967349182802735218807758944403647361749453213516171434288521030446718715212600817997126091699513022389981560139120749 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G026082F04AtanSeries.lo) = q11EdgeS000G026082F04AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (1041847408801915732727158007038769113955440583952796916846341232409526244097806854740930515454628600517240824737366716203460846930864125456073000067662331281299 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (1041847408801915732727158007038769113955440583952796916846341232409526244097806854740930515454628600517240824737366716203460846930864125456073000067662331281299 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G026082F04AtanSeries.hi) = q11EdgeS000G026082F04AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G026082F04AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_99f08c336df06897 : q11EdgeS000G026082F04AtanPositive.lo = N3.frac (4612402933384323588480113935704939106174028946667900873313733123346731868869132430002523143514613002666620170025594355526724705722201848817442311248680479153074062956438968057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G026082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_3f08d12f4dd7a374 : q11EdgeS000G026082F04AtanPositive.hi = N3.frac (4612402933387005686186375492291568937693762355030101944247854764646703827427517880777388274530840016334029344478426378282824857369223057848905095252123630297328623288945780999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G026082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G026082F04AtanPositive_exact : atanP q11EdgeS000G026082F04AtanMagnitude = q11EdgeS000G026082F04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G026082F04AtanMagnitude q11EdgeS000G026082F04AtanReduced q11EdgeS000G026082F04AtanShifted q11EdgeS000G026082F04AtanPositive
    q11EdgeS000G026082F04AtanReduced_exact q11EdgeS000G026082F04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G026082F04AtanMagnitude = N3.frac (15524039247871771021) (104609490000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (104609490000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 104609489999999999 rfl
  have hInt7 : (1 : Int) * 104609490000000000 < (15524039247871771021 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15419429757871771020 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G026082F04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G026082F04AtanShifted.lo = N3.frac (1041847408661296569278174135571129289702040967349182802735218807758944403647361749453213516171434288521030446718715212600817997126091699513022389981560139120749) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_386bdb2ef7c50117
  have hBridge24 : q11EdgeS000G026082F04AtanShifted.hi = N3.frac (1041847408801915732727158007038769113955440583952796916846341232409526244097806854740930515454628600517240824737366716203460846930864125456073000067662331281299) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6101410b79f9a604
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (1041847408801915732727158007038769113955440583952796916846341232409526244097806854740930515454628600517240824737366716203460846930864125456073000067662331281299 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4612402933384323588480113935704939106174028946667900873313733123346731868869132430002523143514613002666620170025594355526724705722201848817442311248680479153074062956438968057 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G026082F04AtanShifted.hi) = N3.frac (4612402933384323588480113935704939106174028946667900873313733123346731868869132430002523143514613002666620170025594355526724705722201848817442311248680479153074062956438968057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (1041847408661296569278174135571129289702040967349182802735218807758944403647361749453213516171434288521030446718715212600817997126091699513022389981560139120749 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4612402933387005686186375492291568937693762355030101944247854764646703827427517880777388274530840016334029344478426378282824857369223057848905095252123630297328623288945780999 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G026082F04AtanShifted.lo) = N3.frac (4612402933387005686186375492291568937693762355030101944247854764646703827427517880777388274530840016334029344478426378282824857369223057848905095252123630297328623288945780999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G026082F04AtanPositive.lo = N3.frac (4612402933384323588480113935704939106174028946667900873313733123346731868869132430002523143514613002666620170025594355526724705722201848817442311248680479153074062956438968057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_99f08c336df06897
  have hBridge46 : q11EdgeS000G026082F04AtanPositive.hi = N3.frac (4612402933387005686186375492291568937693762355030101944247854764646703827427517880777388274530840016334029344478426378282824857369223057848905095252123630297328623288945780999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3f08d12f4dd7a374
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4612402933384323588480113935704939106174028946667900873313733123346731868869132430002523143514613002666620170025594355526724705722201848817442311248680479153074062956438968057 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4612402933384323588480113935704939106174028946667900873313733123346731868869132430002523143514613002666620170025594355526724705722201848817442311248680479153074062956438968057 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G026082F04AtanShifted.hi) = q11EdgeS000G026082F04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4612402933387005686186375492291568937693762355030101944247854764646703827427517880777388274530840016334029344478426378282824857369223057848905095252123630297328623288945780999 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4612402933387005686186375492291568937693762355030101944247854764646703827427517880777388274530840016334029344478426378282824857369223057848905095252123630297328623288945780999 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G026082F04AtanShifted.lo) = q11EdgeS000G026082F04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G026082F04AtanValue_exact : atanI q11EdgeS000G026082F04AtanArgument = q11EdgeS000G026082F04AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G026082F04AtanArgument q11EdgeS000G026082F04AtanMagnitude q11EdgeS000G026082F04AtanPositive q11EdgeS000G026082F04AtanValue
    q11EdgeS000G026082F04AtanMagnitude_exact q11EdgeS000G026082F04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G026082F04AtanArgument = N3.frac (15524039247871771021) (104609490000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (104609490000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 104609489999999999 rfl
  have hInt7 : (0 : Int) * 104609490000000000 ≤ (15524039247871771021 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15524039247871771021 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G026082F04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G026082F04AtanPositive.lo = N3.frac (4612402933384323588480113935704939106174028946667900873313733123346731868869132430002523143514613002666620170025594355526724705722201848817442311248680479153074062956438968057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_99f08c336df06897
  have hBridge10 : q11EdgeS000G026082F04AtanPositive.hi = N3.frac (4612402933387005686186375492291568937693762355030101944247854764646703827427517880777388274530840016334029344478426378282824857369223057848905095252123630297328623288945780999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3f08d12f4dd7a374
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1719699825988 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4612402933384323588480113935704939106174028946667900873313733123346731868869132430002523143514613002666620170025594355526724705722201848817442311248680479153074062956438968057 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 510306154690303130339007675934474648865709798245485836298794540618775389850483390045998425326067833592231050317076339348017244088528644721079332073204496320112748749737951232 rfl
  have hInt13 : (4612402933384323588480113935704939106174028946667900873313733123346731868869132430002523143514613002666620170025594355526724705722201848817442311248680479153074062956438968057 : Int) * 1099511627776 < ((1719699825988 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2438691443963331080355874921937509427366263021034711232546702652899031547330487916448339600850339221585002763413442528624186582333659505880664338432064342079887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS000G026082F04AtanPositive.lo) = N3.frac (1719699825988) 1099511627776 := root129_rdn_cert (1719699825988 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1719699825990 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4612402933387005686186375492291568937693762355030101944247854764646703827427517880777388274530840016334029344478426378282824857369223057848905095252123630297328623288945780999 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 510306170902588909821025490285202266525966671951815453974254204786169768576992794066929266546121661684688710244909042472550341445538532109808764866064279225878453218101428223 rfl
  have hInt17 : (4612402933387005686186375492291568937693762355030101944247854764646703827427517880777388274530840016334029344478426378282824857369223057848905095252123630297328623288945780999 : Int) * 1099511627776 ≤ (1719699825990 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2438691427751045300873857107586781809706006147328381614871242988731637168603978512427408759630285393492545103485609825499653484976649618491934905639204559174121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS000G026082F04AtanPositive.hi) = N3.frac (1719699825990) 1099511627776 := root129_rup_cert (1719699825990 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G026082F04AtanValue.lo = N3.frac (429924956497) (274877906944) := rfl
  have hBridge20 : q11EdgeS000G026082F04AtanValue.hi = N3.frac (859849912995) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1719699825988 : Int) * 274877906944 = (429924956497 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G026082F04AtanPositive.lo) = q11EdgeS000G026082F04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1719699825990 : Int) * 549755813888 = (859849912995 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G026082F04AtanPositive.hi) = q11EdgeS000G026082F04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G026082F04 : EV := ⟨⟨((7158653376343 : Rat) / 1099511627776), ((7158653376565 : Rat) / 1099511627776)⟩, ⟨((2124606444169 : Rat) / 1099511627776), ((2124606444201 : Rat) / 1099511627776)⟩, ⟨((429924956497 : Rat) / 274877906944), ((859849912995 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS000G026082F04AtU_exact : edge q11EdgeS000G026082F04U q11EdgeS000G026082Y = q11EdgeS000G026082F04 := by
  refine q11Edge082_exact q11EdgeS000G026082F04U q11EdgeS000G026082Y q11EdgeS000G026082F04LogArgument q11EdgeS000G026082F04AtanArgument q11EdgeS000G026082F04LogValue q11EdgeS000G026082F04AtanValue q11EdgeS000G026082F04
    q11EdgeS000G026082F04LogArgument_exact q11EdgeS000G026082F04AtanArgument_exact q11EdgeS000G026082F04LogValue_exact q11EdgeS000G026082F04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G026082F04U = N3.frac (1381639493060587620869) (200082645882704405000) := rfl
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
  have hInt17 : 0 < (200082645882704405000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 200082645882704404999 rfl
  have hInt18 : (0 : Int) * 200082645882704405000 ≤ (1381639493060587620869 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1381639493060587620869 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G026082F04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (40016529176540881 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40016529176540880 rfl
  have hInt22 : (0 : Int) * 40016529176540881 ≤ (1862048922000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1862048922000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G026082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G026082F04LogValue.lo = N3.frac (2124606444169) (549755813888) := rfl
  have hBridge25 : q11EdgeS000G026082F04LogValue.hi = N3.frac (2124606444201) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (2124606444169 : Int) * (1099511627776 : Int) = (2124606444169 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G026082F04LogValue.lo) = N3.frac (2124606444169) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (2124606444201 : Int) * (1099511627776 : Int) = (2124606444201 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G026082F04LogValue.hi) = N3.frac (2124606444201) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G026082F04AtanValue.lo = N3.frac (429924956497) (274877906944) := rfl
  have hBridge37 : q11EdgeS000G026082F04AtanValue.hi = N3.frac (859849912995) (549755813888) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((2124606444169 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1025094816393 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G026082F04LogValue.lo) - (1 : Rat)) = N3.frac (1025094816393) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (200082645882704405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (219993195664221304706595553280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1381639493060587620869 : Int) * (1025094816393 : Int) * (219993195664221304706595553280000 : Int) = (1416311482460260664839396250105517 : Int) * 200082645882704405000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS000G026082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G026082F04LogValue.lo) - (1 : Rat))) = N3.frac (1416311482460260664839396250105517) (219993195664221304706595553280000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (40016529176540881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (85934842056336447151013888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (1862048922000000 : Int) * (429924956497 : Int) * (85934842056336447151013888 : Int) = (6254228920204185517453125 : Int) * 40016529176540881 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS000G026082Y * q11EdgeS000G026082F04AtanValue.lo) = N3.frac (6254228920204185517453125) (85934842056336447151013888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (219993195664221304706595553280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (85934842056336447151013888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (219993195664221304706595553280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((1416311482460260664839396250105517 : Int) * 85934842056336447151013888 + (6254228920204185517453125 : Int) * 219993195664221304706595553280000) * (219993195664221304706595553280000 : Int) = (1432322308495983379764076250105517 : Int) * 219993195664221304706595553280000 * 85934842056336447151013888 := rfl
  have hBridge57 : ((q11EdgeS000G026082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G026082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS000G026082Y * q11EdgeS000G026082F04AtanValue.lo)) = N3.frac (1432322308495983379764076250105517) (219993195664221304706595553280000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((2124606444201 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1025094816425 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G026082F04LogValue.hi) - (1 : Rat)) = N3.frac (1025094816425) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (200082645882704405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (8799727826568852188263822131200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (1381639493060587620869 : Int) * (1025094816425 : Int) * (8799727826568852188263822131200 : Int) = (56652459300178925144693402158933 : Int) * 200082645882704405000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS000G026082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G026082F04LogValue.hi) - (1 : Rat))) = N3.frac (56652459300178925144693402158933) (8799727826568852188263822131200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (40016529176540881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (171869684112672894302027776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (1862048922000000 : Int) * (859849912995 : Int) * (171869684112672894302027776 : Int) = (12508457840422918292109375 : Int) * 40016529176540881 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS000G026082Y * q11EdgeS000G026082F04AtanValue.hi) = N3.frac (12508457840422918292109375) (171869684112672894302027776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (8799727826568852188263822131200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (171869684112672894302027776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (8799727826568852188263822131200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((56652459300178925144693402158933 : Int) * 171869684112672894302027776 + (12508457840422918292109375 : Int) * 8799727826568852188263822131200) * (8799727826568852188263822131200 : Int) = (57292892341608578561249402158933 : Int) * 8799727826568852188263822131200 * 171869684112672894302027776 := rfl
  have hBridge77 : ((q11EdgeS000G026082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G026082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS000G026082Y * q11EdgeS000G026082F04AtanValue.hi)) = N3.frac (57292892341608578561249402158933) (8799727826568852188263822131200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (219993195664221304706595553280000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (7158653376343 : Int) * 219993195664221304706595553280000 ≤ (1432322308495983379764076250105517 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 132648780418602133676940373000192 rfl
  have hInt80 : (1432322308495983379764076250105517 : Int) * 1099511627776 < ((7158653376343 : Int)+1) * 219993195664221304706595553280000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 87344415245619171029655180279807 rfl
  have hBridge81 : (rdn ((q11EdgeS000G026082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G026082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS000G026082Y * q11EdgeS000G026082F04AtanValue.lo))) = N3.frac (7158653376343) 1099511627776 := root129_rdn_cert (7158653376343 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (8799727826568852188263822131200 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((7158653376565 : Int)-1) * 8799727826568852188263822131200 < (57292892341608578561249402158933 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5869759980275771716080876126207 rfl
  have hInt84 : (57292892341608578561249402158933 : Int) * 1099511627776 ≤ (7158653376565 : Int) * 8799727826568852188263822131200 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2929967846293080472182946004992 rfl
  have hBridge85 : (rup ((q11EdgeS000G026082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G026082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS000G026082Y * q11EdgeS000G026082F04AtanValue.hi))) = N3.frac (7158653376565) 1099511627776 := root129_rup_cert (7158653376565 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G026082F04.g.lo = N3.frac (7158653376343) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (7158653376343 : Int) * 1099511627776 = (7158653376343 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G026082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G026082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS000G026082Y * q11EdgeS000G026082F04AtanValue.lo))) = q11EdgeS000G026082F04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G026082F04.g.hi = N3.frac (7158653376565) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (7158653376565 : Int) * 1099511627776 = (7158653376565 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G026082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G026082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS000G026082Y * q11EdgeS000G026082F04AtanValue.hi))) = q11EdgeS000G026082F04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G026082F04.l.lo = N3.frac (2124606444169) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (2124606444169 : Int) * 1099511627776 = (2124606444169 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G026082F04LogValue.lo) = q11EdgeS000G026082F04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G026082F04.l.hi = N3.frac (2124606444201) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (2124606444201 : Int) * 1099511627776 = (2124606444201 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G026082F04LogValue.hi) = q11EdgeS000G026082F04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G026082F04.a.lo = N3.frac (429924956497) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (429924956497 : Int) * 274877906944 = (429924956497 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS000G026082F04AtanValue.lo = q11EdgeS000G026082F04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G026082F04.a.hi = N3.frac (859849912995) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (859849912995 : Int) * 549755813888 = (859849912995 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS000G026082F04AtanValue.hi = q11EdgeS000G026082F04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G026082F04_exact : edge (q11EdgeS000G026082X + frequencyEdge 4) q11EdgeS000G026082Y = q11EdgeS000G026082F04 := by
  rw [q11EdgeS000G026082F04U_exact]
  exact q11EdgeS000G026082F04AtU_exact

end Li2Lean.P0.Q11Data
end
