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
def q11EdgeS000G026082F02U : Rat := ((981474201295178810869 : Rat) / 200082645882704405000)
def q11EdgeS000G026082F02LogArgument : Rat := ((963378288462707210238794311724036872535161 : Rat) / 40033065183423689990269516606404025000000)
def q11EdgeS000G026082F02AtanArgument : Rat := ((981474201295178810869 : Rat) / 9310244610000000000)
theorem q11EdgeS000G026082F02U_exact : q11EdgeS000G026082X + frequencyEdge 2 = q11EdgeS000G026082F02U := by
  have hBridge1 : q11EdgeS000G026082X = N3.frac (481267586588417798369) (200082645882704405000) := rfl
  have hBridge2 : frequencyEdge 2 = N3.frac (5) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200082645882704405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (200082645882704405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((481267586588417798369 : Int) * 2 + (5 : Int) * 200082645882704405000) * (200082645882704405000 : Int) = (981474201295178810869 : Int) * 200082645882704405000 * 2 := rfl
  have hBridge7 : (q11EdgeS000G026082X + frequencyEdge 2) = N3.frac (981474201295178810869) (200082645882704405000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G026082F02U = N3.frac (981474201295178810869) (200082645882704405000) := rfl
  have hInt9 : (200082645882704405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (200082645882704405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (981474201295178810869 : Int) * 200082645882704405000 = (981474201295178810869 : Int) * 200082645882704405000 := rfl
  have hBridge12 : (q11EdgeS000G026082X + frequencyEdge 2) = q11EdgeS000G026082F02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G026082F02LogArgument_exact : q11EdgeS000G026082F02U ^ 2 + q11EdgeS000G026082Y ^ 2 = q11EdgeS000G026082F02LogArgument := by
  have hBridge1 : q11EdgeS000G026082F02U = N3.frac (981474201295178810869) (200082645882704405000) := rfl
  have hInt2 : (200082645882704405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (200082645882704405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (40033065183423689990269516606404025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (981474201295178810869 : Int) * (981474201295178810869 : Int) * (40033065183423689990269516606404025000000 : Int) = (963291607808009176186694311724036872535161 : Int) * 200082645882704405000 * 200082645882704405000 := rfl
  have hBridge6 : (q11EdgeS000G026082F02U * q11EdgeS000G026082F02U) = N3.frac (963291607808009176186694311724036872535161) (40033065183423689990269516606404025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G026082F02U ^ 2) = (q11EdgeS000G026082F02U * q11EdgeS000G026082F02U) := pow_two q11EdgeS000G026082F02U
  have hBridge8 : (q11EdgeS000G026082F02U ^ 2) = N3.frac (963291607808009176186694311724036872535161) (40033065183423689990269516606404025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((963291607808009176186694311724036872535161 : Int) * 1601322607336947599610780664256161 + (3467226187921362084000000000000 : Int) * 40033065183423689990269516606404025000000) * (40033065183423689990269516606404025000000 : Int) = (963378288462707210238794311724036872535161 : Int) * 40033065183423689990269516606404025000000 * 1601322607336947599610780664256161 := rfl
  have hBridge21 : ((q11EdgeS000G026082F02U ^ 2) + (q11EdgeS000G026082Y ^ 2)) = N3.frac (963378288462707210238794311724036872535161) (40033065183423689990269516606404025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G026082F02LogArgument = N3.frac (963378288462707210238794311724036872535161) (40033065183423689990269516606404025000000) := rfl
  have hInt23 : (40033065183423689990269516606404025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (40033065183423689990269516606404025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (963378288462707210238794311724036872535161 : Int) * 40033065183423689990269516606404025000000 = (963378288462707210238794311724036872535161 : Int) * 40033065183423689990269516606404025000000 := rfl
  have hBridge26 : ((q11EdgeS000G026082F02U ^ 2) + (q11EdgeS000G026082Y ^ 2)) = q11EdgeS000G026082F02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G026082F02AtanArgument_exact : q11EdgeS000G026082F02U / q11EdgeS000G026082Y = q11EdgeS000G026082F02AtanArgument := by
  have hBridge1 : q11EdgeS000G026082F02U = N3.frac (981474201295178810869) (200082645882704405000) := rfl
  have hBridge2 : q11EdgeS000G026082Y = N3.frac (1862048922000000) (40016529176540881) := rfl
  have hInt3 : (200082645882704405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (40016529176540881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (9310244610000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1862048922000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (981474201295178810869 : Int) * 40016529176540881 * (9310244610000000000 : Int) = (981474201295178810869 : Int) * 200082645882704405000 * (1862048922000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G026082F02U / q11EdgeS000G026082Y) = N3.frac (981474201295178810869) (9310244610000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G026082F02AtanArgument = N3.frac (981474201295178810869) (9310244610000000000) := rfl
  have hInt10 : (9310244610000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (9310244610000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (981474201295178810869 : Int) * 9310244610000000000 = (981474201295178810869 : Int) * 9310244610000000000 := rfl
  have hBridge13 : (q11EdgeS000G026082F02U / q11EdgeS000G026082Y) = q11EdgeS000G026082F02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G026082F02LogK : Int := 5
def q11EdgeS000G026082F02LogDown : Rat := ((206713037019 : Rat) / 274877906944)
def q11EdgeS000G026082F02LogUp : Rat := ((826852148077 : Rat) / 1099511627776)
def q11EdgeS000G026082F02LogY : Rat := ((-68164869925 : Rat) / 481590943963)
theorem q11EdgeS000G026082F02LogK_exact : logRed q11EdgeS000G026082F02LogArgument = q11EdgeS000G026082F02LogK := by
  have hBridge1 : q11EdgeS000G026082F02LogArgument = N3.frac (963378288462707210238794311724036872535161) (40033065183423689990269516606404025000000) := rfl
  have hInt2 : (40033065183423689990269516606404025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (12512190761671718295559131061864640354441 : Int) * 963378288462707210238794311724036872535161 + (-301100424503326086845115005127062123629651 : Int) * 40033065183423689990269516606404025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G026082F02LogArgument.num = (963378288462707210238794311724036872535161 : Int) ∧ q11EdgeS000G026082F02LogArgument.den = (40033065183423689990269516606404025000000 : Nat) := N3.canonical hInt2 (12512190761671718295559131061864640354441) (-301100424503326086845115005127062123629651) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 139 ≤ 963378288462707210238794311724036872535161 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (963378288462707210238794311724036872535161 : Nat) < 2 ^ (139 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 963378288462707210238794311724036872535161 = 139 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 134 ≤ 40033065183423689990269516606404025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (40033065183423689990269516606404025000000 : Nat) < 2 ^ (134 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 40033065183423689990269516606404025000000 = 134 := N3.log2 hInt8 hInt9
  have hBridge11 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt12 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt13 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge14 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (5 : Int) = (32 : Rat) := hBridge14
  have hBridge16 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge15.trans hBridge11
  have hInt17 : (40033065183423689990269516606404025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1281058085869558079688624531404928800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (963378288462707210238794311724036872535161 : Int) * 1 * (1281058085869558079688624531404928800000000 : Int) = (963378288462707210238794311724036872535161 : Int) * 40033065183423689990269516606404025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS000G026082F02LogArgument / pow2z (5 : Int)) = N3.frac (963378288462707210238794311724036872535161) (1281058085869558079688624531404928800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (1281058085869558079688624531404928800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1281058085869558079688624531404928799999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (963378288462707210238794311724036872535161 : Int) * 3 ≤ (4 : Int) * 1281058085869558079688624531404928800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2234097478090110688038115190447604582394517 rfl
  have hBridge42 : (q11EdgeS000G026082F02LogArgument / pow2z (5 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (1281058085869558079688624531404928800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1281058085869558079688624531404928799999999 rfl
  have hInt45 : (2 : Int) * 1281058085869558079688624531404928800000000 ≤ (963378288462707210238794311724036872535161 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 328018693649005471339133872362253017605483 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G026082F02LogArgument / pow2z (5 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (139 : Int) - 134 = 5 := rfl
  have he : (Nat.log2 q11EdgeS000G026082F02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G026082F02LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 963378288462707210238794311724036872535161 : Int) - (Nat.log2 40033065183423689990269516606404025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS000G026082F02LogArgument (5) he hBridge42 hBridge46
theorem q11EdgeS000G026082F02LogDown_exact : rdn (q11EdgeS000G026082F02LogArgument / pow2z q11EdgeS000G026082F02LogK) = q11EdgeS000G026082F02LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G026082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS000G026082F02LogK]
  have hBridge8 : pow2z q11EdgeS000G026082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G026082F02LogArgument = N3.frac (963378288462707210238794311724036872535161) (40033065183423689990269516606404025000000) := rfl
  have hInt10 : (40033065183423689990269516606404025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1281058085869558079688624531404928800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (963378288462707210238794311724036872535161 : Int) * 1 * (1281058085869558079688624531404928800000000 : Int) = (963378288462707210238794311724036872535161 : Int) * 40033065183423689990269516606404025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS000G026082F02LogArgument / pow2z q11EdgeS000G026082F02LogK) = N3.frac (963378288462707210238794311724036872535161) (1281058085869558079688624531404928800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1281058085869558079688624531404928800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (826852148076 : Int) * 1281058085869558079688624531404928800000000 ≤ (963378288462707210238794311724036872535161 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 315124873967808333351042173142110104231936 rfl
  have hInt18 : (963378288462707210238794311724036872535161 : Int) * 1099511627776 < ((826852148076 : Int)+1) * 1281058085869558079688624531404928800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 965933211901749746337582358262818695768063 rfl
  have hBridge19 : (rdn (q11EdgeS000G026082F02LogArgument / pow2z q11EdgeS000G026082F02LogK)) = N3.frac (826852148076) 1099511627776 := root129_rdn_cert (826852148076 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G026082F02LogDown = N3.frac (206713037019) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (826852148076 : Int) * 274877906944 = (206713037019 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G026082F02LogArgument / pow2z q11EdgeS000G026082F02LogK)) = q11EdgeS000G026082F02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G026082F02LogUp_exact : rup (q11EdgeS000G026082F02LogArgument / pow2z q11EdgeS000G026082F02LogK) = q11EdgeS000G026082F02LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G026082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS000G026082F02LogK]
  have hBridge8 : pow2z q11EdgeS000G026082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G026082F02LogArgument = N3.frac (963378288462707210238794311724036872535161) (40033065183423689990269516606404025000000) := rfl
  have hInt10 : (40033065183423689990269516606404025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1281058085869558079688624531404928800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (963378288462707210238794311724036872535161 : Int) * 1 * (1281058085869558079688624531404928800000000 : Int) = (963378288462707210238794311724036872535161 : Int) * 40033065183423689990269516606404025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS000G026082F02LogArgument / pow2z q11EdgeS000G026082F02LogK) = N3.frac (963378288462707210238794311724036872535161) (1281058085869558079688624531404928800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1281058085869558079688624531404928800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((826852148077 : Int)-1) * 1281058085869558079688624531404928800000000 < (963378288462707210238794311724036872535161 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 315124873967808333351042173142110104231935 rfl
  have hInt18 : (963378288462707210238794311724036872535161 : Int) * 1099511627776 ≤ (826852148077 : Int) * 1281058085869558079688624531404928800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 965933211901749746337582358262818695768064 rfl
  have hBridge19 : (rup (q11EdgeS000G026082F02LogArgument / pow2z q11EdgeS000G026082F02LogK)) = N3.frac (826852148077) 1099511627776 := root129_rup_cert (826852148077 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G026082F02LogUp = N3.frac (826852148077) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (826852148077 : Int) * 1099511627776 = (826852148077 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G026082F02LogArgument / pow2z q11EdgeS000G026082F02LogK)) = q11EdgeS000G026082F02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G026082F02LogY_exact : logCoordinate q11EdgeS000G026082F02LogDown = q11EdgeS000G026082F02LogY := by
  have hBridge1 : q11EdgeS000G026082F02LogDown = N3.frac (206713037019) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((206713037019 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-68164869925 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS000G026082F02LogDown - (1 : Rat)) = N3.frac (-68164869925) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((206713037019 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (481590943963 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS000G026082F02LogDown + (1 : Rat)) = N3.frac (481590943963) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (481590943963 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (481590943963 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-68164869925 : Int) * 274877906944 * (481590943963 : Int) = (-68164869925 : Int) * 274877906944 * (481590943963 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G026082F02LogDown - (1 : Rat)) / (q11EdgeS000G026082F02LogDown + (1 : Rat))) = N3.frac (-68164869925) (481590943963) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G026082F02LogDown = ((q11EdgeS000G026082F02LogDown - (1 : Rat)) / (q11EdgeS000G026082F02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G026082F02LogDown = N3.frac (-68164869925) (481590943963) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G026082F02LogY = N3.frac (-68164869925) (481590943963) := rfl
  have hInt23 : (481590943963 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (481590943963 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-68164869925 : Int) * 481590943963 = (-68164869925 : Int) * 481590943963 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G026082F02LogDown = q11EdgeS000G026082F02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G026082F02LogH0 : Rat := ((468211461348233289351051942975144126185783351503997702775417071822770169759426834987036965885927290515031962538538328732 : Rat) / 465067885797191150763620288830928467927833760547584852431260910771125769208938993342129207054792163438999093323417729357)
def q11EdgeS000G026082F02LogH1 : Rat := ((676554336064026191282870396059959686789981459155390772015728759058502534100724758875099869035751 : Rat) / 2005209382272122904033434020206943738886677859131708707400024046130320073441664864150119545279253)
def q11EdgeS000G026082F02LogH2 : Rat := ((8771437905661828045192435036568105649268813198932734873780372035902409312 : Rat) / 43228792930518374624421407335144630930802206130677527763476318214609687185)
def q11EdgeS000G026082F02LogH3 : Rat := ((5409692703104057307640105195484831631842589277439 : Rat) / 37277474457299024115378261938109095690188781289573)
def q11EdgeS000G026082F02LogH4 : Rat := ((2593046255805936993149684 : Rat) / 22961053893410167208391531)
def q11EdgeS000G026082F02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G026082F02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G026082F02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G026082F02LogP1 : Rat := ((4646449491892169505625 : Rat) / 231929837307173406145369)
def q11EdgeS000G026082F02LogP2 : Rat := ((21589492880705000172389972200517156906640625 : Rat) / 53791449433331925130415962392653817734760146161)
def q11EdgeS000G026082F02LogP3 : Rat := ((100314488225761358962229335689863794918470351797899995685791015625 : Rat) / 12475842115589718506326524483447223933853450542764077276616542053278409)
def q11EdgeS000G026082F02LogP4 : Rat := ((466106202846011886804921180055996073228552902845941450767898129547336100122222900390625 : Rat) / 2893520032138705489225734516893136708350184500911556576334811033377085243061565460534083037921)
def q11EdgeS000G026082F02LogP5 : Rat := ((2165738929381640423386548026419922295978457988564356446302524062844362833677436686790322339539432525634765625 : Rat) / 671093630298977129529033605816635595855459971930136872195181689424423909392408359801052246832311924154399846065537849)
def q11EdgeS000G026082F02LogP6 : Rat := ((10062996547996414319928685497090194745415038981383753619972225558012446453097364972161742447849885282865790096774160861968994140625 : Rat) / 155646636493122143179794464101042980564818160533500843364275219151483984427759878771935945743729582801639447797492307340128524521944865571281)
theorem q11EdgeS000G026082F02LogH6_exact : hsum (q11EdgeS000G026082F02LogY ^ 2) 6 0 = q11EdgeS000G026082F02LogH6 := by
  have hBridge1 : q11EdgeS000G026082F02LogY = N3.frac (-68164869925) (481590943963) := rfl
  have hInt2 : (481590943963 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (481590943963 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (231929837307173406145369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-68164869925 : Int) * (-68164869925 : Int) * (231929837307173406145369 : Int) = (4646449491892169505625 : Int) * 481590943963 * 481590943963 := rfl
  have hBridge6 : (q11EdgeS000G026082F02LogY * q11EdgeS000G026082F02LogY) = N3.frac (4646449491892169505625) (231929837307173406145369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G026082F02LogY ^ 2) = (q11EdgeS000G026082F02LogY * q11EdgeS000G026082F02LogY) := pow_two q11EdgeS000G026082F02LogY
  have hBridge8 : (q11EdgeS000G026082F02LogY ^ 2) = N3.frac (4646449491892169505625) (231929837307173406145369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G026082F02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G026082F02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G026082F02LogH5_exact : hsum (q11EdgeS000G026082F02LogY ^ 2) 5 1 = q11EdgeS000G026082F02LogH5 := by
  have hBridge1 : q11EdgeS000G026082F02LogY = N3.frac (-68164869925) (481590943963) := rfl
  have hInt2 : (481590943963 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (481590943963 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (231929837307173406145369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-68164869925 : Int) * (-68164869925 : Int) * (231929837307173406145369 : Int) = (4646449491892169505625 : Int) * 481590943963 * 481590943963 := rfl
  have hBridge6 : (q11EdgeS000G026082F02LogY * q11EdgeS000G026082F02LogY) = N3.frac (4646449491892169505625) (231929837307173406145369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G026082F02LogY ^ 2) = (q11EdgeS000G026082F02LogY * q11EdgeS000G026082F02LogY) := pow_two q11EdgeS000G026082F02LogY
  have hBridge8 : (q11EdgeS000G026082F02LogY ^ 2) = N3.frac (4646449491892169505625) (231929837307173406145369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G026082F02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G026082F02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (231929837307173406145369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4646449491892169505625 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 231929837307173406145369 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G026082F02LogY ^ 2) * q11EdgeS000G026082F02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G026082F02LogY ^ 2) * q11EdgeS000G026082F02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G026082F02LogY ^ 2) * q11EdgeS000G026082F02LogH6)) = q11EdgeS000G026082F02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G026082F02LogY ^ 2) 5 0 q11EdgeS000G026082F02LogH6 q11EdgeS000G026082F02LogH5 q11EdgeS000G026082F02LogH6_exact hBridge32
theorem q11EdgeS000G026082F02LogH4_exact : hsum (q11EdgeS000G026082F02LogY ^ 2) 4 2 = q11EdgeS000G026082F02LogH4 := by
  have hBridge1 : q11EdgeS000G026082F02LogY = N3.frac (-68164869925) (481590943963) := rfl
  have hInt2 : (481590943963 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (481590943963 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (231929837307173406145369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-68164869925 : Int) * (-68164869925 : Int) * (231929837307173406145369 : Int) = (4646449491892169505625 : Int) * 481590943963 * 481590943963 := rfl
  have hBridge6 : (q11EdgeS000G026082F02LogY * q11EdgeS000G026082F02LogY) = N3.frac (4646449491892169505625) (231929837307173406145369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G026082F02LogY ^ 2) = (q11EdgeS000G026082F02LogY * q11EdgeS000G026082F02LogY) := pow_two q11EdgeS000G026082F02LogY
  have hBridge8 : (q11EdgeS000G026082F02LogY ^ 2) = N3.frac (4646449491892169505625) (231929837307173406145369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G026082F02LogH4 = N3.frac (2593046255805936993149684) (22961053893410167208391531) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G026082F02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (231929837307173406145369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2551228210378907467599059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4646449491892169505625 : Int) * (1 : Int) * (2551228210378907467599059 : Int) = (4646449491892169505625 : Int) * 231929837307173406145369 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G026082F02LogY ^ 2) * q11EdgeS000G026082F02LogH5) = N3.frac (4646449491892169505625) (2551228210378907467599059) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2551228210378907467599059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (22961053893410167208391531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2551228210378907467599059 + (4646449491892169505625 : Int) * 9) * (22961053893410167208391531 : Int) = (2593046255805936993149684 : Int) * 9 * 2551228210378907467599059 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G026082F02LogY ^ 2) * q11EdgeS000G026082F02LogH5)) = N3.frac (2593046255805936993149684) (22961053893410167208391531) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (22961053893410167208391531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (22961053893410167208391531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2593046255805936993149684 : Int) * 22961053893410167208391531 = (2593046255805936993149684 : Int) * 22961053893410167208391531 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G026082F02LogY ^ 2) * q11EdgeS000G026082F02LogH5)) = q11EdgeS000G026082F02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G026082F02LogY ^ 2) 4 1 q11EdgeS000G026082F02LogH5 q11EdgeS000G026082F02LogH4 q11EdgeS000G026082F02LogH5_exact hBridge32
theorem q11EdgeS000G026082F02LogH3_exact : hsum (q11EdgeS000G026082F02LogY ^ 2) 3 3 = q11EdgeS000G026082F02LogH3 := by
  have hBridge1 : q11EdgeS000G026082F02LogY = N3.frac (-68164869925) (481590943963) := rfl
  have hInt2 : (481590943963 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (481590943963 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (231929837307173406145369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-68164869925 : Int) * (-68164869925 : Int) * (231929837307173406145369 : Int) = (4646449491892169505625 : Int) * 481590943963 * 481590943963 := rfl
  have hBridge6 : (q11EdgeS000G026082F02LogY * q11EdgeS000G026082F02LogY) = N3.frac (4646449491892169505625) (231929837307173406145369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G026082F02LogY ^ 2) = (q11EdgeS000G026082F02LogY * q11EdgeS000G026082F02LogY) := pow_two q11EdgeS000G026082F02LogY
  have hBridge8 : (q11EdgeS000G026082F02LogY ^ 2) = N3.frac (4646449491892169505625) (231929837307173406145369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G026082F02LogH3 = N3.frac (5409692703104057307640105195484831631842589277439) (37277474457299024115378261938109095690188781289573) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G026082F02LogH4 = N3.frac (2593046255805936993149684) (22961053893410167208391531) := rfl
  have hInt19 : (231929837307173406145369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (22961053893410167208391531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5325353493899860587911180276872727955741254469939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4646449491892169505625 : Int) * (2593046255805936993149684 : Int) * (5325353493899860587911180276872727955741254469939 : Int) = (12048458457742388532703559801729096585904972500 : Int) * 231929837307173406145369 * 22961053893410167208391531 := rfl
  have hBridge23 : ((q11EdgeS000G026082F02LogY ^ 2) * q11EdgeS000G026082F02LogH4) = N3.frac (12048458457742388532703559801729096585904972500) (5325353493899860587911180276872727955741254469939) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5325353493899860587911180276872727955741254469939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (37277474457299024115378261938109095690188781289573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 5325353493899860587911180276872727955741254469939 + (12048458457742388532703559801729096585904972500 : Int) * 7) * (37277474457299024115378261938109095690188781289573 : Int) = (5409692703104057307640105195484831631842589277439 : Int) * 7 * 5325353493899860587911180276872727955741254469939 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G026082F02LogY ^ 2) * q11EdgeS000G026082F02LogH4)) = N3.frac (5409692703104057307640105195484831631842589277439) (37277474457299024115378261938109095690188781289573) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (37277474457299024115378261938109095690188781289573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (37277474457299024115378261938109095690188781289573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5409692703104057307640105195484831631842589277439 : Int) * 37277474457299024115378261938109095690188781289573 = (5409692703104057307640105195484831631842589277439 : Int) * 37277474457299024115378261938109095690188781289573 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G026082F02LogY ^ 2) * q11EdgeS000G026082F02LogH4)) = q11EdgeS000G026082F02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G026082F02LogY ^ 2) 3 2 q11EdgeS000G026082F02LogH4 q11EdgeS000G026082F02LogH3 q11EdgeS000G026082F02LogH4_exact hBridge32
theorem q11EdgeS000G026082F02LogH2_exact : hsum (q11EdgeS000G026082F02LogY ^ 2) 2 4 = q11EdgeS000G026082F02LogH2 := by
  have hBridge1 : q11EdgeS000G026082F02LogY = N3.frac (-68164869925) (481590943963) := rfl
  have hInt2 : (481590943963 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (481590943963 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (231929837307173406145369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-68164869925 : Int) * (-68164869925 : Int) * (231929837307173406145369 : Int) = (4646449491892169505625 : Int) * 481590943963 * 481590943963 := rfl
  have hBridge6 : (q11EdgeS000G026082F02LogY * q11EdgeS000G026082F02LogY) = N3.frac (4646449491892169505625) (231929837307173406145369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G026082F02LogY ^ 2) = (q11EdgeS000G026082F02LogY * q11EdgeS000G026082F02LogY) := pow_two q11EdgeS000G026082F02LogY
  have hBridge8 : (q11EdgeS000G026082F02LogY ^ 2) = N3.frac (4646449491892169505625) (231929837307173406145369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G026082F02LogH2 = N3.frac (8771437905661828045192435036568105649268813198932734873780372035902409312) (43228792930518374624421407335144630930802206130677527763476318214609687185) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G026082F02LogH3 = N3.frac (5409692703104057307640105195484831631842589277439) (37277474457299024115378261938109095690188781289573) := rfl
  have hInt19 : (231929837307173406145369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (37277474457299024115378261938109095690188781289573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (8645758586103674924884281467028926186160441226135505552695263642921937437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4646449491892169505625 : Int) * (5409692703104057307640105195484831631842589277439 : Int) * (8645758586103674924884281467028926186160441226135505552695263642921937437 : Int) = (25135863911630624061630713907835892621674394559445864217021678596094375 : Int) * 231929837307173406145369 * 37277474457299024115378261938109095690188781289573 := rfl
  have hBridge23 : ((q11EdgeS000G026082F02LogY ^ 2) * q11EdgeS000G026082F02LogH3) = N3.frac (25135863911630624061630713907835892621674394559445864217021678596094375) (8645758586103674924884281467028926186160441226135505552695263642921937437) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (8645758586103674924884281467028926186160441226135505552695263642921937437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (43228792930518374624421407335144630930802206130677527763476318214609687185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 8645758586103674924884281467028926186160441226135505552695263642921937437 + (25135863911630624061630713907835892621674394559445864217021678596094375 : Int) * 5) * (43228792930518374624421407335144630930802206130677527763476318214609687185 : Int) = (8771437905661828045192435036568105649268813198932734873780372035902409312 : Int) * 5 * 8645758586103674924884281467028926186160441226135505552695263642921937437 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G026082F02LogY ^ 2) * q11EdgeS000G026082F02LogH3)) = N3.frac (8771437905661828045192435036568105649268813198932734873780372035902409312) (43228792930518374624421407335144630930802206130677527763476318214609687185) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (43228792930518374624421407335144630930802206130677527763476318214609687185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (43228792930518374624421407335144630930802206130677527763476318214609687185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8771437905661828045192435036568105649268813198932734873780372035902409312 : Int) * 43228792930518374624421407335144630930802206130677527763476318214609687185 = (8771437905661828045192435036568105649268813198932734873780372035902409312 : Int) * 43228792930518374624421407335144630930802206130677527763476318214609687185 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G026082F02LogY ^ 2) * q11EdgeS000G026082F02LogH3)) = q11EdgeS000G026082F02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G026082F02LogY ^ 2) 2 3 q11EdgeS000G026082F02LogH3 q11EdgeS000G026082F02LogH2 q11EdgeS000G026082F02LogH3_exact hBridge32
theorem q11EdgeS000G026082F02LogH1_exact : hsum (q11EdgeS000G026082F02LogY ^ 2) 1 5 = q11EdgeS000G026082F02LogH1 := by
  have hBridge1 : q11EdgeS000G026082F02LogY = N3.frac (-68164869925) (481590943963) := rfl
  have hInt2 : (481590943963 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (481590943963 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (231929837307173406145369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-68164869925 : Int) * (-68164869925 : Int) * (231929837307173406145369 : Int) = (4646449491892169505625 : Int) * 481590943963 * 481590943963 := rfl
  have hBridge6 : (q11EdgeS000G026082F02LogY * q11EdgeS000G026082F02LogY) = N3.frac (4646449491892169505625) (231929837307173406145369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G026082F02LogY ^ 2) = (q11EdgeS000G026082F02LogY * q11EdgeS000G026082F02LogY) := pow_two q11EdgeS000G026082F02LogY
  have hBridge8 : (q11EdgeS000G026082F02LogY ^ 2) = N3.frac (4646449491892169505625) (231929837307173406145369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G026082F02LogH1 = N3.frac (676554336064026191282870396059959686789981459155390772015728759058502534100724758875099869035751) (2005209382272122904033434020206943738886677859131708707400024046130320073441664864150119545279253) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G026082F02LogH2 = N3.frac (8771437905661828045192435036568105649268813198932734873780372035902409312) (43228792930518374624421407335144630930802206130677527763476318214609687185) := rfl
  have hInt19 : (231929837307173406145369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (43228792930518374624421407335144630930802206130677527763476318214609687185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2005209382272122904033434020206943738886677859131708707400024046130320073441664864150119545279253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4646449491892169505625 : Int) * (8771437905661828045192435036568105649268813198932734873780372035902409312 : Int) * (2005209382272122904033434020206943738886677859131708707400024046130320073441664864150119545279253 : Int) = (8151208639985223271725722657645107161088839444821202882387410348395842953503137491726687276000 : Int) * 231929837307173406145369 * 43228792930518374624421407335144630930802206130677527763476318214609687185 := rfl
  have hBridge23 : ((q11EdgeS000G026082F02LogY ^ 2) * q11EdgeS000G026082F02LogH2) = N3.frac (8151208639985223271725722657645107161088839444821202882387410348395842953503137491726687276000) (2005209382272122904033434020206943738886677859131708707400024046130320073441664864150119545279253) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2005209382272122904033434020206943738886677859131708707400024046130320073441664864150119545279253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2005209382272122904033434020206943738886677859131708707400024046130320073441664864150119545279253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2005209382272122904033434020206943738886677859131708707400024046130320073441664864150119545279253 + (8151208639985223271725722657645107161088839444821202882387410348395842953503137491726687276000 : Int) * 3) * (2005209382272122904033434020206943738886677859131708707400024046130320073441664864150119545279253 : Int) = (676554336064026191282870396059959686789981459155390772015728759058502534100724758875099869035751 : Int) * 3 * 2005209382272122904033434020206943738886677859131708707400024046130320073441664864150119545279253 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G026082F02LogY ^ 2) * q11EdgeS000G026082F02LogH2)) = N3.frac (676554336064026191282870396059959686789981459155390772015728759058502534100724758875099869035751) (2005209382272122904033434020206943738886677859131708707400024046130320073441664864150119545279253) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2005209382272122904033434020206943738886677859131708707400024046130320073441664864150119545279253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2005209382272122904033434020206943738886677859131708707400024046130320073441664864150119545279253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (676554336064026191282870396059959686789981459155390772015728759058502534100724758875099869035751 : Int) * 2005209382272122904033434020206943738886677859131708707400024046130320073441664864150119545279253 = (676554336064026191282870396059959686789981459155390772015728759058502534100724758875099869035751 : Int) * 2005209382272122904033434020206943738886677859131708707400024046130320073441664864150119545279253 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G026082F02LogY ^ 2) * q11EdgeS000G026082F02LogH2)) = q11EdgeS000G026082F02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G026082F02LogY ^ 2) 1 4 q11EdgeS000G026082F02LogH2 q11EdgeS000G026082F02LogH1 q11EdgeS000G026082F02LogH2_exact hBridge32
theorem q11EdgeS000G026082F02LogH0_exact : hsum (q11EdgeS000G026082F02LogY ^ 2) 0 6 = q11EdgeS000G026082F02LogH0 := by
  have hBridge1 : q11EdgeS000G026082F02LogY = N3.frac (-68164869925) (481590943963) := rfl
  have hInt2 : (481590943963 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (481590943963 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (231929837307173406145369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-68164869925 : Int) * (-68164869925 : Int) * (231929837307173406145369 : Int) = (4646449491892169505625 : Int) * 481590943963 * 481590943963 := rfl
  have hBridge6 : (q11EdgeS000G026082F02LogY * q11EdgeS000G026082F02LogY) = N3.frac (4646449491892169505625) (231929837307173406145369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G026082F02LogY ^ 2) = (q11EdgeS000G026082F02LogY * q11EdgeS000G026082F02LogY) := pow_two q11EdgeS000G026082F02LogY
  have hBridge8 : (q11EdgeS000G026082F02LogY ^ 2) = N3.frac (4646449491892169505625) (231929837307173406145369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G026082F02LogH0 = N3.frac (468211461348233289351051942975144126185783351503997702775417071822770169759426834987036965885927290515031962538538328732) (465067885797191150763620288830928467927833760547584852431260910771125769208938993342129207054792163438999093323417729357) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G026082F02LogH1 = N3.frac (676554336064026191282870396059959686789981459155390772015728759058502534100724758875099869035751) (2005209382272122904033434020206943738886677859131708707400024046130320073441664864150119545279253) := rfl
  have hInt19 : (231929837307173406145369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2005209382272122904033434020206943738886677859131708707400024046130320073441664864150119545279253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (465067885797191150763620288830928467927833760547584852431260910771125769208938993342129207054792163438999093323417729357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4646449491892169505625 : Int) * (676554336064026191282870396059959686789981459155390772015728759058502534100724758875099869035751 : Int) * (465067885797191150763620288830928467927833760547584852431260910771125769208938993342129207054792163438999093323417729357 : Int) = (3143575551042138587431654144215658257949590956412850344156161051644400550487841644907758831135127076032869215120599375 : Int) * 231929837307173406145369 * 2005209382272122904033434020206943738886677859131708707400024046130320073441664864150119545279253 := rfl
  have hBridge23 : ((q11EdgeS000G026082F02LogY ^ 2) * q11EdgeS000G026082F02LogH1) = N3.frac (3143575551042138587431654144215658257949590956412850344156161051644400550487841644907758831135127076032869215120599375) (465067885797191150763620288830928467927833760547584852431260910771125769208938993342129207054792163438999093323417729357) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (465067885797191150763620288830928467927833760547584852431260910771125769208938993342129207054792163438999093323417729357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (465067885797191150763620288830928467927833760547584852431260910771125769208938993342129207054792163438999093323417729357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 465067885797191150763620288830928467927833760547584852431260910771125769208938993342129207054792163438999093323417729357 + (3143575551042138587431654144215658257949590956412850344156161051644400550487841644907758831135127076032869215120599375 : Int) * 1) * (465067885797191150763620288830928467927833760547584852431260910771125769208938993342129207054792163438999093323417729357 : Int) = (468211461348233289351051942975144126185783351503997702775417071822770169759426834987036965885927290515031962538538328732 : Int) * 1 * 465067885797191150763620288830928467927833760547584852431260910771125769208938993342129207054792163438999093323417729357 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G026082F02LogY ^ 2) * q11EdgeS000G026082F02LogH1)) = N3.frac (468211461348233289351051942975144126185783351503997702775417071822770169759426834987036965885927290515031962538538328732) (465067885797191150763620288830928467927833760547584852431260910771125769208938993342129207054792163438999093323417729357) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (465067885797191150763620288830928467927833760547584852431260910771125769208938993342129207054792163438999093323417729357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (465067885797191150763620288830928467927833760547584852431260910771125769208938993342129207054792163438999093323417729357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (468211461348233289351051942975144126185783351503997702775417071822770169759426834987036965885927290515031962538538328732 : Int) * 465067885797191150763620288830928467927833760547584852431260910771125769208938993342129207054792163438999093323417729357 = (468211461348233289351051942975144126185783351503997702775417071822770169759426834987036965885927290515031962538538328732 : Int) * 465067885797191150763620288830928467927833760547584852431260910771125769208938993342129207054792163438999093323417729357 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G026082F02LogY ^ 2) * q11EdgeS000G026082F02LogH1)) = q11EdgeS000G026082F02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G026082F02LogY ^ 2) 0 5 q11EdgeS000G026082F02LogH1 q11EdgeS000G026082F02LogH0 q11EdgeS000G026082F02LogH1_exact hBridge32
theorem q11EdgeS000G026082F02LogP0_exact : (q11EdgeS000G026082F02LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G026082F02LogP0 := by
  have hBridge1 : q11EdgeS000G026082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G026082F02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G026082F02LogP1_exact : (q11EdgeS000G026082F02LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G026082F02LogP1 := by
  have hBridge1 : q11EdgeS000G026082F02LogP1 = N3.frac (4646449491892169505625) (231929837307173406145369) := rfl
  have hBridge2 : q11EdgeS000G026082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G026082F02LogY = N3.frac (-68164869925) (481590943963) := rfl
  have hInt4 : (481590943963 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (481590943963 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (231929837307173406145369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-68164869925 : Int) * (-68164869925 : Int) * (231929837307173406145369 : Int) = (4646449491892169505625 : Int) * 481590943963 * 481590943963 := rfl
  have hBridge8 : (q11EdgeS000G026082F02LogY * q11EdgeS000G026082F02LogY) = N3.frac (4646449491892169505625) (231929837307173406145369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G026082F02LogY ^ 2) = (q11EdgeS000G026082F02LogY * q11EdgeS000G026082F02LogY) := pow_two q11EdgeS000G026082F02LogY
  have hBridge10 : (q11EdgeS000G026082F02LogY ^ 2) = N3.frac (4646449491892169505625) (231929837307173406145369) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (231929837307173406145369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (231929837307173406145369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (4646449491892169505625 : Int) * (231929837307173406145369 : Int) = (4646449491892169505625 : Int) * 1 * 231929837307173406145369 := rfl
  have hBridge15 : (q11EdgeS000G026082F02LogP0 * (q11EdgeS000G026082F02LogY ^ 2)) = N3.frac (4646449491892169505625) (231929837307173406145369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (231929837307173406145369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (231929837307173406145369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4646449491892169505625 : Int) * 231929837307173406145369 = (4646449491892169505625 : Int) * 231929837307173406145369 := rfl
  have hBridge19 : (q11EdgeS000G026082F02LogP0 * (q11EdgeS000G026082F02LogY ^ 2)) = q11EdgeS000G026082F02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G026082F02LogY ^ 2) 0 q11EdgeS000G026082F02LogP0 q11EdgeS000G026082F02LogP1 q11EdgeS000G026082F02LogP0_exact hBridge19
theorem q11EdgeS000G026082F02LogP2_exact : (q11EdgeS000G026082F02LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G026082F02LogP2 := by
  have hBridge1 : q11EdgeS000G026082F02LogP2 = N3.frac (21589492880705000172389972200517156906640625) (53791449433331925130415962392653817734760146161) := rfl
  have hBridge2 : q11EdgeS000G026082F02LogP1 = N3.frac (4646449491892169505625) (231929837307173406145369) := rfl
  have hBridge3 : q11EdgeS000G026082F02LogY = N3.frac (-68164869925) (481590943963) := rfl
  have hInt4 : (481590943963 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (481590943963 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (231929837307173406145369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-68164869925 : Int) * (-68164869925 : Int) * (231929837307173406145369 : Int) = (4646449491892169505625 : Int) * 481590943963 * 481590943963 := rfl
  have hBridge8 : (q11EdgeS000G026082F02LogY * q11EdgeS000G026082F02LogY) = N3.frac (4646449491892169505625) (231929837307173406145369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G026082F02LogY ^ 2) = (q11EdgeS000G026082F02LogY * q11EdgeS000G026082F02LogY) := pow_two q11EdgeS000G026082F02LogY
  have hBridge10 : (q11EdgeS000G026082F02LogY ^ 2) = N3.frac (4646449491892169505625) (231929837307173406145369) := hBridge9.trans hBridge8
  have hInt11 : (231929837307173406145369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (231929837307173406145369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (53791449433331925130415962392653817734760146161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4646449491892169505625 : Int) * (4646449491892169505625 : Int) * (53791449433331925130415962392653817734760146161 : Int) = (21589492880705000172389972200517156906640625 : Int) * 231929837307173406145369 * 231929837307173406145369 := rfl
  have hBridge15 : (q11EdgeS000G026082F02LogP1 * (q11EdgeS000G026082F02LogY ^ 2)) = N3.frac (21589492880705000172389972200517156906640625) (53791449433331925130415962392653817734760146161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (53791449433331925130415962392653817734760146161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (53791449433331925130415962392653817734760146161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (21589492880705000172389972200517156906640625 : Int) * 53791449433331925130415962392653817734760146161 = (21589492880705000172389972200517156906640625 : Int) * 53791449433331925130415962392653817734760146161 := rfl
  have hBridge19 : (q11EdgeS000G026082F02LogP1 * (q11EdgeS000G026082F02LogY ^ 2)) = q11EdgeS000G026082F02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G026082F02LogY ^ 2) 1 q11EdgeS000G026082F02LogP1 q11EdgeS000G026082F02LogP2 q11EdgeS000G026082F02LogP1_exact hBridge19
theorem q11EdgeS000G026082F02LogP3_exact : (q11EdgeS000G026082F02LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G026082F02LogP3 := by
  have hBridge1 : q11EdgeS000G026082F02LogP3 = N3.frac (100314488225761358962229335689863794918470351797899995685791015625) (12475842115589718506326524483447223933853450542764077276616542053278409) := rfl
  have hBridge2 : q11EdgeS000G026082F02LogP2 = N3.frac (21589492880705000172389972200517156906640625) (53791449433331925130415962392653817734760146161) := rfl
  have hBridge3 : q11EdgeS000G026082F02LogY = N3.frac (-68164869925) (481590943963) := rfl
  have hInt4 : (481590943963 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (481590943963 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (231929837307173406145369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-68164869925 : Int) * (-68164869925 : Int) * (231929837307173406145369 : Int) = (4646449491892169505625 : Int) * 481590943963 * 481590943963 := rfl
  have hBridge8 : (q11EdgeS000G026082F02LogY * q11EdgeS000G026082F02LogY) = N3.frac (4646449491892169505625) (231929837307173406145369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G026082F02LogY ^ 2) = (q11EdgeS000G026082F02LogY * q11EdgeS000G026082F02LogY) := pow_two q11EdgeS000G026082F02LogY
  have hBridge10 : (q11EdgeS000G026082F02LogY ^ 2) = N3.frac (4646449491892169505625) (231929837307173406145369) := hBridge9.trans hBridge8
  have hInt11 : (53791449433331925130415962392653817734760146161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (231929837307173406145369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (12475842115589718506326524483447223933853450542764077276616542053278409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (21589492880705000172389972200517156906640625 : Int) * (4646449491892169505625 : Int) * (12475842115589718506326524483447223933853450542764077276616542053278409 : Int) = (100314488225761358962229335689863794918470351797899995685791015625 : Int) * 53791449433331925130415962392653817734760146161 * 231929837307173406145369 := rfl
  have hBridge15 : (q11EdgeS000G026082F02LogP2 * (q11EdgeS000G026082F02LogY ^ 2)) = N3.frac (100314488225761358962229335689863794918470351797899995685791015625) (12475842115589718506326524483447223933853450542764077276616542053278409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (12475842115589718506326524483447223933853450542764077276616542053278409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (12475842115589718506326524483447223933853450542764077276616542053278409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (100314488225761358962229335689863794918470351797899995685791015625 : Int) * 12475842115589718506326524483447223933853450542764077276616542053278409 = (100314488225761358962229335689863794918470351797899995685791015625 : Int) * 12475842115589718506326524483447223933853450542764077276616542053278409 := rfl
  have hBridge19 : (q11EdgeS000G026082F02LogP2 * (q11EdgeS000G026082F02LogY ^ 2)) = q11EdgeS000G026082F02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G026082F02LogY ^ 2) 2 q11EdgeS000G026082F02LogP2 q11EdgeS000G026082F02LogP3 q11EdgeS000G026082F02LogP2_exact hBridge19
theorem q11EdgeS000G026082F02LogP4_exact : (q11EdgeS000G026082F02LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G026082F02LogP4 := by
  have hBridge1 : q11EdgeS000G026082F02LogP4 = N3.frac (466106202846011886804921180055996073228552902845941450767898129547336100122222900390625) (2893520032138705489225734516893136708350184500911556576334811033377085243061565460534083037921) := rfl
  have hBridge2 : q11EdgeS000G026082F02LogP3 = N3.frac (100314488225761358962229335689863794918470351797899995685791015625) (12475842115589718506326524483447223933853450542764077276616542053278409) := rfl
  have hBridge3 : q11EdgeS000G026082F02LogY = N3.frac (-68164869925) (481590943963) := rfl
  have hInt4 : (481590943963 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (481590943963 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (231929837307173406145369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-68164869925 : Int) * (-68164869925 : Int) * (231929837307173406145369 : Int) = (4646449491892169505625 : Int) * 481590943963 * 481590943963 := rfl
  have hBridge8 : (q11EdgeS000G026082F02LogY * q11EdgeS000G026082F02LogY) = N3.frac (4646449491892169505625) (231929837307173406145369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G026082F02LogY ^ 2) = (q11EdgeS000G026082F02LogY * q11EdgeS000G026082F02LogY) := pow_two q11EdgeS000G026082F02LogY
  have hBridge10 : (q11EdgeS000G026082F02LogY ^ 2) = N3.frac (4646449491892169505625) (231929837307173406145369) := hBridge9.trans hBridge8
  have hInt11 : (12475842115589718506326524483447223933853450542764077276616542053278409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (231929837307173406145369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2893520032138705489225734516893136708350184500911556576334811033377085243061565460534083037921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (100314488225761358962229335689863794918470351797899995685791015625 : Int) * (4646449491892169505625 : Int) * (2893520032138705489225734516893136708350184500911556576334811033377085243061565460534083037921 : Int) = (466106202846011886804921180055996073228552902845941450767898129547336100122222900390625 : Int) * 12475842115589718506326524483447223933853450542764077276616542053278409 * 231929837307173406145369 := rfl
  have hBridge15 : (q11EdgeS000G026082F02LogP3 * (q11EdgeS000G026082F02LogY ^ 2)) = N3.frac (466106202846011886804921180055996073228552902845941450767898129547336100122222900390625) (2893520032138705489225734516893136708350184500911556576334811033377085243061565460534083037921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2893520032138705489225734516893136708350184500911556576334811033377085243061565460534083037921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2893520032138705489225734516893136708350184500911556576334811033377085243061565460534083037921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (466106202846011886804921180055996073228552902845941450767898129547336100122222900390625 : Int) * 2893520032138705489225734516893136708350184500911556576334811033377085243061565460534083037921 = (466106202846011886804921180055996073228552902845941450767898129547336100122222900390625 : Int) * 2893520032138705489225734516893136708350184500911556576334811033377085243061565460534083037921 := rfl
  have hBridge19 : (q11EdgeS000G026082F02LogP3 * (q11EdgeS000G026082F02LogY ^ 2)) = q11EdgeS000G026082F02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G026082F02LogY ^ 2) 3 q11EdgeS000G026082F02LogP3 q11EdgeS000G026082F02LogP4 q11EdgeS000G026082F02LogP3_exact hBridge19
theorem q11EdgeS000G026082F02LogP5_exact : (q11EdgeS000G026082F02LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G026082F02LogP5 := by
  have hBridge1 : q11EdgeS000G026082F02LogP5 = N3.frac (2165738929381640423386548026419922295978457988564356446302524062844362833677436686790322339539432525634765625) (671093630298977129529033605816635595855459971930136872195181689424423909392408359801052246832311924154399846065537849) := rfl
  have hBridge2 : q11EdgeS000G026082F02LogP4 = N3.frac (466106202846011886804921180055996073228552902845941450767898129547336100122222900390625) (2893520032138705489225734516893136708350184500911556576334811033377085243061565460534083037921) := rfl
  have hBridge3 : q11EdgeS000G026082F02LogY = N3.frac (-68164869925) (481590943963) := rfl
  have hInt4 : (481590943963 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (481590943963 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (231929837307173406145369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-68164869925 : Int) * (-68164869925 : Int) * (231929837307173406145369 : Int) = (4646449491892169505625 : Int) * 481590943963 * 481590943963 := rfl
  have hBridge8 : (q11EdgeS000G026082F02LogY * q11EdgeS000G026082F02LogY) = N3.frac (4646449491892169505625) (231929837307173406145369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G026082F02LogY ^ 2) = (q11EdgeS000G026082F02LogY * q11EdgeS000G026082F02LogY) := pow_two q11EdgeS000G026082F02LogY
  have hBridge10 : (q11EdgeS000G026082F02LogY ^ 2) = N3.frac (4646449491892169505625) (231929837307173406145369) := hBridge9.trans hBridge8
  have hInt11 : (2893520032138705489225734516893136708350184500911556576334811033377085243061565460534083037921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (231929837307173406145369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (671093630298977129529033605816635595855459971930136872195181689424423909392408359801052246832311924154399846065537849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (466106202846011886804921180055996073228552902845941450767898129547336100122222900390625 : Int) * (4646449491892169505625 : Int) * (671093630298977129529033605816635595855459971930136872195181689424423909392408359801052246832311924154399846065537849 : Int) = (2165738929381640423386548026419922295978457988564356446302524062844362833677436686790322339539432525634765625 : Int) * 2893520032138705489225734516893136708350184500911556576334811033377085243061565460534083037921 * 231929837307173406145369 := rfl
  have hBridge15 : (q11EdgeS000G026082F02LogP4 * (q11EdgeS000G026082F02LogY ^ 2)) = N3.frac (2165738929381640423386548026419922295978457988564356446302524062844362833677436686790322339539432525634765625) (671093630298977129529033605816635595855459971930136872195181689424423909392408359801052246832311924154399846065537849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (671093630298977129529033605816635595855459971930136872195181689424423909392408359801052246832311924154399846065537849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (671093630298977129529033605816635595855459971930136872195181689424423909392408359801052246832311924154399846065537849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2165738929381640423386548026419922295978457988564356446302524062844362833677436686790322339539432525634765625 : Int) * 671093630298977129529033605816635595855459971930136872195181689424423909392408359801052246832311924154399846065537849 = (2165738929381640423386548026419922295978457988564356446302524062844362833677436686790322339539432525634765625 : Int) * 671093630298977129529033605816635595855459971930136872195181689424423909392408359801052246832311924154399846065537849 := rfl
  have hBridge19 : (q11EdgeS000G026082F02LogP4 * (q11EdgeS000G026082F02LogY ^ 2)) = q11EdgeS000G026082F02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G026082F02LogY ^ 2) 4 q11EdgeS000G026082F02LogP4 q11EdgeS000G026082F02LogP5 q11EdgeS000G026082F02LogP4_exact hBridge19
theorem q11EdgeS000G026082F02LogP6_exact : (q11EdgeS000G026082F02LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G026082F02LogP6 := by
  have hBridge1 : q11EdgeS000G026082F02LogP6 = N3.frac (10062996547996414319928685497090194745415038981383753619972225558012446453097364972161742447849885282865790096774160861968994140625) (155646636493122143179794464101042980564818160533500843364275219151483984427759878771935945743729582801639447797492307340128524521944865571281) := rfl
  have hBridge2 : q11EdgeS000G026082F02LogP5 = N3.frac (2165738929381640423386548026419922295978457988564356446302524062844362833677436686790322339539432525634765625) (671093630298977129529033605816635595855459971930136872195181689424423909392408359801052246832311924154399846065537849) := rfl
  have hBridge3 : q11EdgeS000G026082F02LogY = N3.frac (-68164869925) (481590943963) := rfl
  have hInt4 : (481590943963 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (481590943963 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (231929837307173406145369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-68164869925 : Int) * (-68164869925 : Int) * (231929837307173406145369 : Int) = (4646449491892169505625 : Int) * 481590943963 * 481590943963 := rfl
  have hBridge8 : (q11EdgeS000G026082F02LogY * q11EdgeS000G026082F02LogY) = N3.frac (4646449491892169505625) (231929837307173406145369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G026082F02LogY ^ 2) = (q11EdgeS000G026082F02LogY * q11EdgeS000G026082F02LogY) := pow_two q11EdgeS000G026082F02LogY
  have hBridge10 : (q11EdgeS000G026082F02LogY ^ 2) = N3.frac (4646449491892169505625) (231929837307173406145369) := hBridge9.trans hBridge8
  have hInt11 : (671093630298977129529033605816635595855459971930136872195181689424423909392408359801052246832311924154399846065537849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (231929837307173406145369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (155646636493122143179794464101042980564818160533500843364275219151483984427759878771935945743729582801639447797492307340128524521944865571281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2165738929381640423386548026419922295978457988564356446302524062844362833677436686790322339539432525634765625 : Int) * (4646449491892169505625 : Int) * (155646636493122143179794464101042980564818160533500843364275219151483984427759878771935945743729582801639447797492307340128524521944865571281 : Int) = (10062996547996414319928685497090194745415038981383753619972225558012446453097364972161742447849885282865790096774160861968994140625 : Int) * 671093630298977129529033605816635595855459971930136872195181689424423909392408359801052246832311924154399846065537849 * 231929837307173406145369 := rfl
  have hBridge15 : (q11EdgeS000G026082F02LogP5 * (q11EdgeS000G026082F02LogY ^ 2)) = N3.frac (10062996547996414319928685497090194745415038981383753619972225558012446453097364972161742447849885282865790096774160861968994140625) (155646636493122143179794464101042980564818160533500843364275219151483984427759878771935945743729582801639447797492307340128524521944865571281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (155646636493122143179794464101042980564818160533500843364275219151483984427759878771935945743729582801639447797492307340128524521944865571281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (155646636493122143179794464101042980564818160533500843364275219151483984427759878771935945743729582801639447797492307340128524521944865571281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (10062996547996414319928685497090194745415038981383753619972225558012446453097364972161742447849885282865790096774160861968994140625 : Int) * 155646636493122143179794464101042980564818160533500843364275219151483984427759878771935945743729582801639447797492307340128524521944865571281 = (10062996547996414319928685497090194745415038981383753619972225558012446453097364972161742447849885282865790096774160861968994140625 : Int) * 155646636493122143179794464101042980564818160533500843364275219151483984427759878771935945743729582801639447797492307340128524521944865571281 := rfl
  have hBridge19 : (q11EdgeS000G026082F02LogP5 * (q11EdgeS000G026082F02LogY ^ 2)) = q11EdgeS000G026082F02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G026082F02LogY ^ 2) 5 q11EdgeS000G026082F02LogP5 q11EdgeS000G026082F02LogP6 q11EdgeS000G026082F02LogP5_exact hBridge19
def q11EdgeS000G026082F02LogPositive : QI := ⟨((874315267897 : Rat) / 274877906944), ((218578816977 : Rat) / 68719476736)⟩
theorem q11EdgeS000G026082F02LogPositive_exact : logPos q11EdgeS000G026082F02LogArgument q11EdgeS000G026082F02LogK = q11EdgeS000G026082F02LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G026082F02LogArgument q11EdgeS000G026082F02LogK q11EdgeS000G026082F02LogDown q11EdgeS000G026082F02LogUp q11EdgeS000G026082F02LogY q11EdgeS000G026082F02LogH0 q11EdgeS000G026082F02LogP6 q11EdgeS000G026082F02LogPositive
    q11EdgeS000G026082F02LogDown_exact q11EdgeS000G026082F02LogUp_exact q11EdgeS000G026082F02LogY_exact q11EdgeS000G026082F02LogH0_exact q11EdgeS000G026082F02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G026082F02LogDown = N3.frac (206713037019) (274877906944) := rfl
  have hBridge5 : q11EdgeS000G026082F02LogUp = N3.frac (826852148077) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G026082F02LogY = N3.frac (-68164869925) (481590943963) := rfl
  have hBridge7 : q11EdgeS000G026082F02LogH0 = N3.frac (468211461348233289351051942975144126185783351503997702775417071822770169759426834987036965885927290515031962538538328732) (465067885797191150763620288830928467927833760547584852431260910771125769208938993342129207054792163438999093323417729357) := rfl
  have hBridge8 : q11EdgeS000G026082F02LogP6 = N3.frac (10062996547996414319928685497090194745415038981383753619972225558012446453097364972161742447849885282865790096774160861968994140625) (155646636493122143179794464101042980564818160533500843364275219151483984427759878771935945743729582801639447797492307340128524521944865571281) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (206713037019 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 206713037018 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G026082F02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (481590943963 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 481590943962 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-68164869925 : Int) * 1 < (0 : Int) * 481590943963 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 68164869924 rfl
  have hBridge16 : q11EdgeS000G026082F02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G026082F02LogY) = N3.frac (68164869925) (481590943963) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-68164869925) (481590943963))
  have hInt18 : (481590943963 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (465067885797191150763620288830928467927833760547584852431260910771125769208938993342129207054792163438999093323417729357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (223972482127945967070202143177385546579094831303851496862210997588609573437527409581314977041830037053362549721525875134407687021791 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-68164869925 : Int) * (468211461348233289351051942975144126185783351503997702775417071822770169759426834987036965885927290515031962538538328732 : Int) * (223972482127945967070202143177385546579094831303851496862210997588609573437527409581314977041830037053362549721525875134407687021791 : Int) = (-31915573360196487297169343354819216869581708539500556527185116188423511274821498749445813840780896145964839983656937977643670185100 : Int) * 481590943963 * 465067885797191150763620288830928467927833760547584852431260910771125769208938993342129207054792163438999093323417729357 := rfl
  have hBridge22 : (q11EdgeS000G026082F02LogY * q11EdgeS000G026082F02LogH0) = N3.frac (-31915573360196487297169343354819216869581708539500556527185116188423511274821498749445813840780896145964839983656937977643670185100) (223972482127945967070202143177385546579094831303851496862210997588609573437527409581314977041830037053362549721525875134407687021791) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (223972482127945967070202143177385546579094831303851496862210997588609573437527409581314977041830037053362549721525875134407687021791 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (223972482127945967070202143177385546579094831303851496862210997588609573437527409581314977041830037053362549721525875134407687021791 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-31915573360196487297169343354819216869581708539500556527185116188423511274821498749445813840780896145964839983656937977643670185100 : Int) * (223972482127945967070202143177385546579094831303851496862210997588609573437527409581314977041830037053362549721525875134407687021791 : Int) = (-63831146720392974594338686709638433739163417079001113054370232376847022549642997498891627681561792291929679967313875955287340370200 : Int) * 1 * 223972482127945967070202143177385546579094831303851496862210997588609573437527409581314977041830037053362549721525875134407687021791 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G026082F02LogY * q11EdgeS000G026082F02LogH0)) = N3.frac (-63831146720392974594338686709638433739163417079001113054370232376847022549642997498891627681561792291929679967313875955287340370200) (223972482127945967070202143177385546579094831303851496862210997588609573437527409581314977041830037053362549721525875134407687021791) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (481590943963 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (155646636493122143179794464101042980564818160533500843364275219151483984427759878771935945743729582801639447797492307340128524521944865571281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (74958010593388616891014858394743005223045840838773942840857907462491867952841272399275077303693881869649711848772381556163409834265821119114356053126603 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (68164869925 : Int) * (10062996547996414319928685497090194745415038981383753619972225558012446453097364972161742447849885282865790096774160861968994140625 : Int) * (74958010593388616891014858394743005223045840838773942840857907462491867952841272399275077303693881869649711848772381556163409834265821119114356053126603 : Int) = (685942850749899601484346182185387090814134622304828062013654637274678954006409496687656420019038526232718413178963837257142364978790283203125 : Int) * 481590943963 * 155646636493122143179794464101042980564818160533500843364275219151483984427759878771935945743729582801639447797492307340128524521944865571281 := rfl
  have hBridge32 : ((-q11EdgeS000G026082F02LogY) * q11EdgeS000G026082F02LogP6) = N3.frac (685942850749899601484346182185387090814134622304828062013654637274678954006409496687656420019038526232718413178963837257142364978790283203125) (74958010593388616891014858394743005223045840838773942840857907462491867952841272399275077303693881869649711848772381556163409834265821119114356053126603) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (481590943963 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (481590943963 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (231929837307173406145369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-68164869925 : Int) * (-68164869925 : Int) * (231929837307173406145369 : Int) = (4646449491892169505625 : Int) * 481590943963 * 481590943963 := rfl
  have hBridge37 : (q11EdgeS000G026082F02LogY * q11EdgeS000G026082F02LogY) = N3.frac (4646449491892169505625) (231929837307173406145369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G026082F02LogY ^ 2) = (q11EdgeS000G026082F02LogY * q11EdgeS000G026082F02LogY) := pow_two q11EdgeS000G026082F02LogY
  have hBridge39 : (q11EdgeS000G026082F02LogY ^ 2) = N3.frac (4646449491892169505625) (231929837307173406145369) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (231929837307173406145369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (231929837307173406145369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 231929837307173406145369 - (4646449491892169505625 : Int) * 1) * (231929837307173406145369 : Int) = (227283387815281236639744 : Int) * 1 * 231929837307173406145369 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G026082F02LogY ^ 2)) = N3.frac (227283387815281236639744) (231929837307173406145369) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (74958010593388616891014858394743005223045840838773942840857907462491867952841272399275077303693881869649711848772381556163409834265821119114356053126603 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (231929837307173406145369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (73456312432088151444806290990888161108528415874958642552922325426425241395323820418304586020843612702723412731751862087201589667760484777965998181449728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (227283387815281236639744 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (685942850749899601484346182185387090814134622304828062013654637274678954006409496687656420019038526232718413178963837257142364978790283203125 : Int) * 231929837307173406145369 * (73456312432088151444806290990888161108528415874958642552922325426425241395323820418304586020843612702723412731751862087201589667760484777965998181449728 : Int) = (685942850749899601484346182185387090814134622304828062013654637274678954006409496687656420019038526232718413178963837257142364978790283203125 : Int) * 74958010593388616891014858394743005223045840838773942840857907462491867952841272399275077303693881869649711848772381556163409834265821119114356053126603 * (227283387815281236639744 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G026082F02LogY) * q11EdgeS000G026082F02LogP6) / ((1 : Rat) - (q11EdgeS000G026082F02LogY ^ 2))) = N3.frac (685942850749899601484346182185387090814134622304828062013654637274678954006409496687656420019038526232718413178963837257142364978790283203125) (73456312432088151444806290990888161108528415874958642552922325426425241395323820418304586020843612702723412731751862087201589667760484777965998181449728) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (73456312432088151444806290990888161108528415874958642552922325426425241395323820418304586020843612702723412731751862087201589667760484777965998181449728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (36728156216044075722403145495444080554264207937479321276461162713212620697661910209152293010421806351361706365875931043600794833880242388982999090724864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (685942850749899601484346182185387090814134622304828062013654637274678954006409496687656420019038526232718413178963837257142364978790283203125 : Int) * (36728156216044075722403145495444080554264207937479321276461162713212620697661910209152293010421806351361706365875931043600794833880242388982999090724864 : Int) = (685942850749899601484346182185387090814134622304828062013654637274678954006409496687656420019038526232718413178963837257142364978790283203125 : Int) * 1 * 73456312432088151444806290990888161108528415874958642552922325426425241395323820418304586020843612702723412731751862087201589667760484777965998181449728 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G026082F02LogY) * q11EdgeS000G026082F02LogP6) / ((1 : Rat) - (q11EdgeS000G026082F02LogY ^ 2)))) = N3.frac (685942850749899601484346182185387090814134622304828062013654637274678954006409496687656420019038526232718413178963837257142364978790283203125) (36728156216044075722403145495444080554264207937479321276461162713212620697661910209152293010421806351361706365875931043600794833880242388982999090724864) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge61 : (q11EdgeS000G026082F02LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS000G026082F02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS000G026082F02LogK : Rat) = N3.frac (5) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G026082F02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((826852148077 : Int) * 274877906944 - (206713037019 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge71 : (q11EdgeS000G026082F02LogUp - q11EdgeS000G026082F02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (826852148076 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (206713037019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 274877906944 * (826852148076 : Int) = (1 : Int) * 1099511627776 * (206713037019 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G026082F02LogUp - q11EdgeS000G026082F02LogDown) / q11EdgeS000G026082F02LogDown) = N3.frac (1) (826852148076) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (223972482127945967070202143177385546579094831303851496862210997588609573437527409581314977041830037053362549721525875134407687021791 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (36728156216044075722403145495444080554264207937479321276461162713212620697661910209152293010421806351361706365875931043600794833880242388982999090724864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (8484204085906181491875126609447582608035032033557723214862528586752115381159901258314179685407437267164554170517340071071783606626335991855072789957443584 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-63831146720392974594338686709638433739163417079001113054370232376847022549642997498891627681561792291929679967313875955287340370200 : Int) * 36728156216044075722403145495444080554264207937479321276461162713212620697661910209152293010421806351361706365875931043600794833880242388982999090724864 - (685942850749899601484346182185387090814134622304828062013654637274678954006409496687656420019038526232718413178963837257142364978790283203125 : Int) * 223972482127945967070202143177385546579094831303851496862210997588609573437527409581314977041830037053362549721525875134407687021791) * (8484204085906181491875126609447582608035032033557723214862528586752115381159901258314179685407437267164554170517340071071783606626335991855072789957443584 : Int) = (-2417959879282651710380088741439323136042081108402932095743428575444827219478171568586656233576249673042182619301410716120994787630980172761550196252126675 : Int) * 223972482127945967070202143177385546579094831303851496862210997588609573437527409581314977041830037053362549721525875134407687021791 * 36728156216044075722403145495444080554264207937479321276461162713212620697661910209152293010421806351361706365875931043600794833880242388982999090724864 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G026082F02LogY * q11EdgeS000G026082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS000G026082F02LogY) * q11EdgeS000G026082F02LogP6) / ((1 : Rat) - (q11EdgeS000G026082F02LogY ^ 2))))) = N3.frac (-2417959879282651710380088741439323136042081108402932095743428575444827219478171568586656233576249673042182619301410716120994787630980172761550196252126675) (8484204085906181491875126609447582608035032033557723214862528586752115381159901258314179685407437267164554170517340071071783606626335991855072789957443584) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G026082F02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (8484204085906181491875126609447582608035032033557723214862528586752115381159901258314179685407437267164554170517340071071783606626335991855072789957443584 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (809116753187769078433525715775259266665938571315548249708416804003917253604879499274652451077216841427283684779867179019144402182229613481051711078400000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-2417959879282651710380088741439323136042081108402932095743428575444827219478171568586656233576249673042182619301410716120994787630980172761550196252126675 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 8484204085906181491875126609447582608035032033557723214862528586752115381159901258314179685407437267164554170517340071071783606626335991855072789957443584) * (809116753187769078433525715775259266665938571315548249708416804003917253604879499274652451077216841427283684779867179019144402182229613481051711078400000000000000000000 : Int) = (2573590357582334225475850876567204025374073187107304876737497384721704117878864930507879142130901024769584644158613418295572849291410786802763248569298424936519297554589 : Int) * 8484204085906181491875126609447582608035032033557723214862528586752115381159901258314179685407437267164554170517340071071783606626335991855072789957443584 * 200000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G026082F02LogY * q11EdgeS000G026082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS000G026082F02LogY) * q11EdgeS000G026082F02LogP6) / ((1 : Rat) - (q11EdgeS000G026082F02LogY ^ 2))))) + ((q11EdgeS000G026082F02LogK : Rat) * L2.lo)) = N3.frac (2573590357582334225475850876567204025374073187107304876737497384721704117878864930507879142130901024769584644158613418295572849291410786802763248569298424936519297554589) (809116753187769078433525715775259266665938571315548249708416804003917253604879499274652451077216841427283684779867179019144402182229613481051711078400000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (223972482127945967070202143177385546579094831303851496862210997588609573437527409581314977041830037053362549721525875134407687021791 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (36728156216044075722403145495444080554264207937479321276461162713212620697661910209152293010421806351361706365875931043600794833880242388982999090724864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (8484204085906181491875126609447582608035032033557723214862528586752115381159901258314179685407437267164554170517340071071783606626335991855072789957443584 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-63831146720392974594338686709638433739163417079001113054370232376847022549642997498891627681561792291929679967313875955287340370200 : Int) * 36728156216044075722403145495444080554264207937479321276461162713212620697661910209152293010421806351361706365875931043600794833880242388982999090724864 + (685942850749899601484346182185387090814134622304828062013654637274678954006409496687656420019038526232718413178963837257142364978790283203125 : Int) * 223972482127945967070202143177385546579094831303851496862210997588609573437527409581314977041830037053362549721525875134407687021791) * (8484204085906181491875126609447582608035032033557723214862528586752115381159901258314179685407437267164554170517340071071783606626335991855072789957443584 : Int) = (-2417959878965746113333635125553555199872432272446801900238598010794518777057269891835695046106552406993386820181894809232313494818180400141349085412282925 : Int) * 223972482127945967070202143177385546579094831303851496862210997588609573437527409581314977041830037053362549721525875134407687021791 * 36728156216044075722403145495444080554264207937479321276461162713212620697661910209152293010421806351361706365875931043600794833880242388982999090724864 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G026082F02LogY * q11EdgeS000G026082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G026082F02LogY) * q11EdgeS000G026082F02LogP6) / ((1 : Rat) - (q11EdgeS000G026082F02LogY ^ 2))))) = N3.frac (-2417959878965746113333635125553555199872432272446801900238598010794518777057269891835695046106552406993386820181894809232313494818180400141349085412282925) (8484204085906181491875126609447582608035032033557723214862528586752115381159901258314179685407437267164554170517340071071783606626335991855072789957443584) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (8484204085906181491875126609447582608035032033557723214862528586752115381159901258314179685407437267164554170517340071071783606626335991855072789957443584 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (826852148076 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (8484204085906181491875126609447582608035032033557723214862528586752115381159901258314179685407437267164554170517340071071783606626335991855072789957443584 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-2417959878965746113333635125553555199872432272446801900238598010794518777057269891835695046106552406993386820181894809232313494818180400141349085412282925 : Int) * 826852148076 + (1 : Int) * 8484204085906181491875126609447582608035032033557723214862528586752115381159901258314179685407437267164554170517340071071783606626335991855072789957443584) * (8484204085906181491875126609447582608035032033557723214862528586752115381159901258314179685407437267164554170517340071071783606626335991855072789957443584 : Int) = (-2417959878955485265483571419780524681034501814320505399142782765803971119959727353382077013858495394949977211295125098748205467715033086860393394912580141 : Int) * 8484204085906181491875126609447582608035032033557723214862528586752115381159901258314179685407437267164554170517340071071783606626335991855072789957443584 * 826852148076 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G026082F02LogY * q11EdgeS000G026082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G026082F02LogY) * q11EdgeS000G026082F02LogP6) / ((1 : Rat) - (q11EdgeS000G026082F02LogY ^ 2))))) + ((q11EdgeS000G026082F02LogUp - q11EdgeS000G026082F02LogDown) / q11EdgeS000G026082F02LogDown)) = N3.frac (-2417959878955485265483571419780524681034501814320505399142782765803971119959727353382077013858495394949977211295125098748205467715033086860393394912580141) (8484204085906181491875126609447582608035032033557723214862528586752115381159901258314179685407437267164554170517340071071783606626335991855072789957443584) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G026082F02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (8484204085906181491875126609447582608035032033557723214862528586752115381159901258314179685407437267164554170517340071071783606626335991855072789957443584 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (809116753187769078433525715775259266665938571315548249708416804003917253604879499274652451077216841427283684779867179019144402182229613481051711078400000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-2417959878955485265483571419780524681034501814320505399142782765803971119959727353382077013858495394949977211295125098748205467715033086860393394912580141 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 8484204085906181491875126609447582608035032033557723214862528586752115381159901258314179685407437267164554170517340071071783606626335991855072789957443584) * (809116753187769078433525715775259266665938571315548249708416804003917253604879499274652451077216841427283684779867179019144402182229613481051711078400000000000000000000 : Int) = (2573590357613535249048671381908574547154750498730846194643001703894434059780334815202773913384825755488557451702684883187827878089374290283342216557568060514605708453731 : Int) * 8484204085906181491875126609447582608035032033557723214862528586752115381159901258314179685407437267164554170517340071071783606626335991855072789957443584 * 100000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G026082F02LogY * q11EdgeS000G026082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G026082F02LogY) * q11EdgeS000G026082F02LogP6) / ((1 : Rat) - (q11EdgeS000G026082F02LogY ^ 2))))) + ((q11EdgeS000G026082F02LogUp - q11EdgeS000G026082F02LogDown) / q11EdgeS000G026082F02LogDown)) + ((q11EdgeS000G026082F02LogK : Rat) * L2.hi)) = N3.frac (2573590357613535249048671381908574547154750498730846194643001703894434059780334815202773913384825755488557451702684883187827878089374290283342216557568060514605708453731) (809116753187769078433525715775259266665938571315548249708416804003917253604879499274652451077216841427283684779867179019144402182229613481051711078400000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (809116753187769078433525715775259266665938571315548249708416804003917253604879499274652451077216841427283684779867179019144402182229613481051711078400000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (3497261071588 : Int) * 809116753187769078433525715775259266665938571315548249708416804003917253604879499274652451077216841427283684779867179019144402182229613481051711078400000000000000000000 ≤ (2573590357582334225475850876567204025374073187107304876737497384721704117878864930507879142130901024769584644158613418295572849291410786802763248569298424936519297554589 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 709605977105640295905013877499441324912971140973225218217984113750130551075418177247331231329696620943273096477300276053418679181160069892859259766082321882247608664064 rfl
  have hInt115 : (2573590357582334225475850876567204025374073187107304876737497384721704117878864930507879142130901024769584644158613418295572849291410786802763248569298424936519297554589 : Int) * 1099511627776 < ((3497261071588 : Int)+1) * 809116753187769078433525715775259266665938571315548249708416804003917253604879499274652451077216841427283684779867179019144402182229613481051711078400000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 99510776082128782528511838275817941752967430342323031490432690253786702529461322027321219747520220484010588302566902965725723001069543588192451312317678117752391335935 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G026082F02LogY * q11EdgeS000G026082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS000G026082F02LogY) * q11EdgeS000G026082F02LogP6) / ((1 : Rat) - (q11EdgeS000G026082F02LogY ^ 2))))) + ((q11EdgeS000G026082F02LogK : Rat) * L2.lo))) = N3.frac (3497261071588) 1099511627776 := root129_rdn_cert (3497261071588 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (809116753187769078433525715775259266665938571315548249708416804003917253604879499274652451077216841427283684779867179019144402182229613481051711078400000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((3497261071632 : Int)-1) * 809116753187769078433525715775259266665938571315548249708416804003917253604879499274652451077216841427283684779867179019144402182229613481051711078400000000000000000000 < (2573590357613535249048671381908574547154750498730846194643001703894434059780334815202773913384825755488557451702684883187827878089374290283342216557568060514605708453731 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 223473806860791022624613056978265825269132346277999404563005671320750173992378766871229136409634869032863873099174747200817731116509385900178771450994724783455790432255 rfl
  have hInt119 : (2573590357613535249048671381908574547154750498730846194643001703894434059780334815202773913384825755488557451702684883187827878089374290283342216557568060514605708453731 : Int) * 1099511627776 ≤ (3497261071632 : Int) * 809116753187769078433525715775259266665938571315548249708416804003917253604879499274652451077216841427283684779867179019144402182229613481051711078400000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 585642946326978055808912658796993441396806225037548845145411132683167079612500732403423314667581972394419811680692431818326671065720227580872939627405275216544209567744 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G026082F02LogY * q11EdgeS000G026082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G026082F02LogY) * q11EdgeS000G026082F02LogP6) / ((1 : Rat) - (q11EdgeS000G026082F02LogY ^ 2))))) + ((q11EdgeS000G026082F02LogUp - q11EdgeS000G026082F02LogDown) / q11EdgeS000G026082F02LogDown)) + ((q11EdgeS000G026082F02LogK : Rat) * L2.hi))) = N3.frac (3497261071632) 1099511627776 := root129_rup_cert (3497261071632 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G026082F02LogPositive.lo = N3.frac (874315267897) (274877906944) := rfl
  have hBridge122 : q11EdgeS000G026082F02LogPositive.hi = N3.frac (218578816977) (68719476736) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (3497261071588 : Int) * 274877906944 = (874315267897 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G026082F02LogY * q11EdgeS000G026082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS000G026082F02LogY) * q11EdgeS000G026082F02LogP6) / ((1 : Rat) - (q11EdgeS000G026082F02LogY ^ 2))))) + ((q11EdgeS000G026082F02LogK : Rat) * L2.lo))) = q11EdgeS000G026082F02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (3497261071632 : Int) * 68719476736 = (218578816977 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G026082F02LogY * q11EdgeS000G026082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G026082F02LogY) * q11EdgeS000G026082F02LogP6) / ((1 : Rat) - (q11EdgeS000G026082F02LogY ^ 2))))) + ((q11EdgeS000G026082F02LogUp - q11EdgeS000G026082F02LogDown) / q11EdgeS000G026082F02LogDown)) + ((q11EdgeS000G026082F02LogK : Rat) * L2.hi))) = q11EdgeS000G026082F02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G026082F02LogValue : QI := ⟨((874315267897 : Rat) / 274877906944), ((218578816977 : Rat) / 68719476736)⟩
theorem q11EdgeS000G026082F02LogValue_exact : logI q11EdgeS000G026082F02LogArgument = q11EdgeS000G026082F02LogValue := by
  refine q11LogI082_exact q11EdgeS000G026082F02LogArgument q11EdgeS000G026082F02LogK q11EdgeS000G026082F02LogPositive q11EdgeS000G026082F02LogValue q11EdgeS000G026082F02LogK_exact q11EdgeS000G026082F02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G026082F02LogArgument = N3.frac (963378288462707210238794311724036872535161) (40033065183423689990269516606404025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (40033065183423689990269516606404025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40033065183423689990269516606404024999999 rfl
  have hInt7 : (0 : Int) * 40033065183423689990269516606404025000000 < (963378288462707210238794311724036872535161 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 963378288462707210238794311724036872535160 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G026082F02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G026082F02LogPositive.lo = N3.frac (874315267897) (274877906944) := rfl
  have hBridge10 : q11EdgeS000G026082F02LogPositive.hi = N3.frac (218578816977) (68719476736) := rfl
  have hBridge11 : q11EdgeS000G026082F02LogValue.lo = N3.frac (874315267897) (274877906944) := rfl
  have hBridge12 : q11EdgeS000G026082F02LogValue.hi = N3.frac (218578816977) (68719476736) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (874315267897 : Int) * 274877906944 = (874315267897 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS000G026082F02LogPositive.lo = q11EdgeS000G026082F02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (218578816977 : Int) * 68719476736 = (218578816977 : Int) * 68719476736 := rfl
  have hBridge20 : q11EdgeS000G026082F02LogPositive.hi = q11EdgeS000G026082F02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G026082F02AtanMagnitude : Rat := ((981474201295178810869 : Rat) / 9310244610000000000)
def q11EdgeS000G026082F02AtanReduced : Rat := ((9310244610000000000 : Rat) / 981474201295178810869)
def q11EdgeS000G026082F02AtanRatio : Rat := ((9310244610000000000 : Rat) / 981474201295178810869)
def q11EdgeS000G026082F02AtanDown : Rat := ((1303743159 : Rat) / 137438953472)
def q11EdgeS000G026082F02AtanUp : Rat := ((10429945273 : Rat) / 1099511627776)
def q11EdgeS000G026082F02AtanIndex : Nat := 0
theorem q11EdgeS000G026082F02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G026082F02AtanArgument = q11EdgeS000G026082F02AtanMagnitude := by
  have hBridge1 : q11EdgeS000G026082F02AtanArgument = N3.frac (981474201295178810869) (9310244610000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (9310244610000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9310244609999999999 rfl
  have hInt5 : (0 : Int) * 9310244610000000000 ≤ (981474201295178810869 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 981474201295178810869 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G026082F02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G026082F02AtanMagnitude = N3.frac (981474201295178810869) (9310244610000000000) := rfl
  have hInt8 : (9310244610000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (9310244610000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (981474201295178810869 : Int) * 9310244610000000000 = (981474201295178810869 : Int) * 9310244610000000000 := rfl
  have hBridge11 : q11EdgeS000G026082F02AtanArgument = q11EdgeS000G026082F02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G026082F02AtanReduced_exact : q11AtanPArg082 q11EdgeS000G026082F02AtanMagnitude = q11EdgeS000G026082F02AtanReduced := by
  have hBridge1 : q11EdgeS000G026082F02AtanMagnitude = N3.frac (981474201295178810869) (9310244610000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (9310244610000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9310244609999999999 rfl
  have hInt5 : (1 : Int) * 9310244610000000000 < (981474201295178810869 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 972163956685178810868 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G026082F02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (9310244610000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (981474201295178810869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (981474201295178810869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 9310244610000000000 * (981474201295178810869 : Int) = (9310244610000000000 : Int) * 1 * (981474201295178810869 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G026082F02AtanMagnitude) = N3.frac (9310244610000000000) (981474201295178810869) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G026082F02AtanReduced = N3.frac (9310244610000000000) (981474201295178810869) := rfl
  have hInt14 : (981474201295178810869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (981474201295178810869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9310244610000000000 : Int) * 981474201295178810869 = (9310244610000000000 : Int) * 981474201295178810869 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G026082F02AtanMagnitude) = q11EdgeS000G026082F02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G026082F02AtanIndex_exact : atIdx q11EdgeS000G026082F02AtanReduced = q11EdgeS000G026082F02AtanIndex := by
  have hBridge1 : q11EdgeS000G026082F02AtanReduced = N3.frac (9310244610000000000) (981474201295178810869) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (981474201295178810869 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 981474201295178810868 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (9310244610000000000 : Int) * 8 < (1 : Int) * 981474201295178810869 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 906992244415178810868 rfl
  have hBridge13 : q11EdgeS000G026082F02AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G026082F02AtanIndex]
theorem q11EdgeS000G026082F02AtanRatio_exact : (q11EdgeS000G026082F02AtanReduced - (q11EdgeS000G026082F02AtanIndex : Rat) / 4) / (1 + q11EdgeS000G026082F02AtanReduced * ((q11EdgeS000G026082F02AtanIndex : Rat) / 4)) = q11EdgeS000G026082F02AtanRatio := by
  have hBridge1 : q11EdgeS000G026082F02AtanReduced = N3.frac (9310244610000000000) (981474201295178810869) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G026082F02AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G026082F02AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G026082F02AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G026082F02AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (981474201295178810869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (981474201295178810869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((9310244610000000000 : Int) * 1 - (0 : Int) * 981474201295178810869) * (981474201295178810869 : Int) = (9310244610000000000 : Int) * 981474201295178810869 * 1 := rfl
  have hBridge16 : (q11EdgeS000G026082F02AtanReduced - ((q11EdgeS000G026082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (9310244610000000000) (981474201295178810869) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (981474201295178810869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9310244610000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 981474201295178810869 * 1 := rfl
  have hBridge22 : (q11EdgeS000G026082F02AtanReduced * ((q11EdgeS000G026082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G026082F02AtanReduced * ((q11EdgeS000G026082F02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (981474201295178810869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (981474201295178810869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (9310244610000000000 : Int) * 1 * (981474201295178810869 : Int) = (9310244610000000000 : Int) * 981474201295178810869 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G026082F02AtanReduced - ((q11EdgeS000G026082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G026082F02AtanReduced * ((q11EdgeS000G026082F02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (9310244610000000000) (981474201295178810869) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G026082F02AtanRatio = N3.frac (9310244610000000000) (981474201295178810869) := rfl
  have hInt35 : (981474201295178810869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (981474201295178810869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (9310244610000000000 : Int) * 981474201295178810869 = (9310244610000000000 : Int) * 981474201295178810869 := rfl
  have hBridge38 : ((q11EdgeS000G026082F02AtanReduced - ((q11EdgeS000G026082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G026082F02AtanReduced * ((q11EdgeS000G026082F02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G026082F02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G026082F02AtanDown_exact : rdn q11EdgeS000G026082F02AtanRatio = q11EdgeS000G026082F02AtanDown := by
  have hBridge1 : q11EdgeS000G026082F02AtanRatio = N3.frac (9310244610000000000) (981474201295178810869) := rfl
  have hInt2 : 0 < (981474201295178810869 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (10429945272 : Int) * 981474201295178810869 ≤ (9310244610000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 745203772542291238632 rfl
  have hInt4 : (9310244610000000000 : Int) * 1099511627776 < ((10429945272 : Int)+1) * 981474201295178810869 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 236270428752887572236 rfl
  have hBridge5 : (rdn q11EdgeS000G026082F02AtanRatio) = N3.frac (10429945272) 1099511627776 := root129_rdn_cert (10429945272 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G026082F02AtanDown = N3.frac (1303743159) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (10429945272 : Int) * 137438953472 = (1303743159 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G026082F02AtanRatio) = q11EdgeS000G026082F02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G026082F02AtanUp_exact : rup q11EdgeS000G026082F02AtanRatio = q11EdgeS000G026082F02AtanUp := by
  have hBridge1 : q11EdgeS000G026082F02AtanRatio = N3.frac (9310244610000000000) (981474201295178810869) := rfl
  have hInt2 : 0 < (981474201295178810869 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((10429945273 : Int)-1) * 981474201295178810869 < (9310244610000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 745203772542291238631 rfl
  have hInt4 : (9310244610000000000 : Int) * 1099511627776 ≤ (10429945273 : Int) * 981474201295178810869 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 236270428752887572237 rfl
  have hBridge5 : (rup q11EdgeS000G026082F02AtanRatio) = N3.frac (10429945273) 1099511627776 := root129_rup_cert (10429945273 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G026082F02AtanUp = N3.frac (10429945273) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (10429945273 : Int) * 1099511627776 = (10429945273 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G026082F02AtanRatio) = q11EdgeS000G026082F02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G026082F02AtanH0 : Rat := ((925861657644124906726632092277650004798045131814175158222044626786370817680298989642970402540196743225459560526253 : Rat) / (385 * 2 ^ 370))
def q11EdgeS000G026082F02AtanH1 : Rat := ((49013531952979819541228218839365795508866266354942397323089053120166240942351544850352698281 : Rat) / (1155 * 2 ^ 296))
def q11EdgeS000G026082F02AtanH2 : Rat := ((518945618742480568368860638873512133387106688803415876002263512787853 : Rat) / (385 * 2 ^ 222))
def q11EdgeS000G026082F02AtanH3 : Rat := ((3924656479390129023421916141277189231106928231 : Rat) / (77 * 2 ^ 148))
def q11EdgeS000G026082F02AtanH4 : Rat := ((207768827530242635709095 : Rat) / (99 * 2 ^ 74))
def q11EdgeS000G026082F02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G026082F02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G026082F02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G026082F02AtanP1 : Rat := ((1699746224639299281 : Rat) / (1 * 2 ^ 74))
def q11EdgeS000G026082F02AtanP2 : Rat := ((2889137228175551254180033458687116961 : Rat) / (1 * 2 ^ 148))
def q11EdgeS000G026082F02AtanP3 : Rat := ((4910800096056243006093938946173030686600722341130205041 : Rat) / (1 * 2 ^ 222))
def q11EdgeS000G026082F02AtanP4 : Rat := ((8347113923229907311778068802401281946932021414543284037550691994093875521 : Rat) / (1 * 2 ^ 296))
def q11EdgeS000G026082F02AtanP5 : Rat := ((14187975377644164766610732115010143339000742406209007173580387354133029611222453571078800401 : Rat) / (1 * 2 ^ 370))
def q11EdgeS000G026082F02AtanP6 : Rat := ((24115957583426005535454051199503798710174857782480547976837804187438751706554291690262730687095995314701811681 : Rat) / (1 * 2 ^ 444))
theorem q11EdgeS000G026082F02AtanH6_exact : hsum (-q11EdgeS000G026082F02AtanDown ^ 2) 6 0 = q11EdgeS000G026082F02AtanH6 := by
  have hBridge1 : q11EdgeS000G026082F02AtanDown = N3.frac (1303743159) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1303743159 : Int) * (1303743159 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (1699746224639299281 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS000G026082F02AtanDown * q11EdgeS000G026082F02AtanDown) = N3.frac (1699746224639299281) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G026082F02AtanDown ^ 2) = (q11EdgeS000G026082F02AtanDown * q11EdgeS000G026082F02AtanDown) := pow_two q11EdgeS000G026082F02AtanDown
  have hBridge8 : (q11EdgeS000G026082F02AtanDown ^ 2) = N3.frac (1699746224639299281) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G026082F02AtanDown ^ 2)) = N3.frac (-1699746224639299281) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1699746224639299281) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G026082F02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G026082F02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G026082F02AtanH5_exact : hsum (-q11EdgeS000G026082F02AtanDown ^ 2) 5 1 = q11EdgeS000G026082F02AtanH5 := by
  have hBridge1 : q11EdgeS000G026082F02AtanDown = N3.frac (1303743159) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1303743159 : Int) * (1303743159 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (1699746224639299281 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS000G026082F02AtanDown * q11EdgeS000G026082F02AtanDown) = N3.frac (1699746224639299281) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G026082F02AtanDown ^ 2) = (q11EdgeS000G026082F02AtanDown * q11EdgeS000G026082F02AtanDown) := pow_two q11EdgeS000G026082F02AtanDown
  have hBridge8 : (q11EdgeS000G026082F02AtanDown ^ 2) = N3.frac (1699746224639299281) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G026082F02AtanDown ^ 2)) = N3.frac (-1699746224639299281) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1699746224639299281) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G026082F02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G026082F02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1699746224639299281 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G026082F02AtanDown ^ 2)) * q11EdgeS000G026082F02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G026082F02AtanDown ^ 2)) * q11EdgeS000G026082F02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G026082F02AtanDown ^ 2)) * q11EdgeS000G026082F02AtanH6)) = q11EdgeS000G026082F02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G026082F02AtanDown ^ 2) 5 0 q11EdgeS000G026082F02AtanH6 q11EdgeS000G026082F02AtanH5 q11EdgeS000G026082F02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_22915242a5ea48d5 : q11EdgeS000G026082F02AtanH4 = N3.frac (207768827530242635709095) (((99 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS000G026082F02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G026082F02AtanH4_exact : hsum (-q11EdgeS000G026082F02AtanDown ^ 2) 4 2 = q11EdgeS000G026082F02AtanH4 := by
  have hBridge1 : q11EdgeS000G026082F02AtanDown = N3.frac (1303743159) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1303743159 : Int) * (1303743159 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (1699746224639299281 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS000G026082F02AtanDown * q11EdgeS000G026082F02AtanDown) = N3.frac (1699746224639299281) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G026082F02AtanDown ^ 2) = (q11EdgeS000G026082F02AtanDown * q11EdgeS000G026082F02AtanDown) := pow_two q11EdgeS000G026082F02AtanDown
  have hBridge8 : (q11EdgeS000G026082F02AtanDown ^ 2) = N3.frac (1699746224639299281) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G026082F02AtanDown ^ 2)) = N3.frac (-1699746224639299281) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1699746224639299281) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G026082F02AtanH4 = N3.frac (207768827530242635709095) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_22915242a5ea48d5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G026082F02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1699746224639299281 : Int) * (1 : Int) * (((11 * 2 ^ 74 : Nat) : Int) : Int) = (-1699746224639299281 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G026082F02AtanDown ^ 2)) * q11EdgeS000G026082F02AtanH5) = N3.frac (-1699746224639299281) (((11 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 74 : Nat) : Int) + (-1699746224639299281 : Int) * 9) * (((99 * 2 ^ 74 : Nat) : Int) : Int) = (207768827530242635709095 : Int) * 9 * ((11 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G026082F02AtanDown ^ 2)) * q11EdgeS000G026082F02AtanH5)) = N3.frac (207768827530242635709095) (((99 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (207768827530242635709095 : Int) * ((99 * 2 ^ 74 : Nat) : Int) = (207768827530242635709095 : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G026082F02AtanDown ^ 2)) * q11EdgeS000G026082F02AtanH5)) = q11EdgeS000G026082F02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G026082F02AtanDown ^ 2) 4 1 q11EdgeS000G026082F02AtanH5 q11EdgeS000G026082F02AtanH4 q11EdgeS000G026082F02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_49b908385e491a48 : q11EdgeS000G026082F02AtanH3 = N3.frac (3924656479390129023421916141277189231106928231) (((77 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS000G026082F02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G026082F02AtanH3_exact : hsum (-q11EdgeS000G026082F02AtanDown ^ 2) 3 3 = q11EdgeS000G026082F02AtanH3 := by
  have hBridge1 : q11EdgeS000G026082F02AtanDown = N3.frac (1303743159) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1303743159 : Int) * (1303743159 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (1699746224639299281 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS000G026082F02AtanDown * q11EdgeS000G026082F02AtanDown) = N3.frac (1699746224639299281) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G026082F02AtanDown ^ 2) = (q11EdgeS000G026082F02AtanDown * q11EdgeS000G026082F02AtanDown) := pow_two q11EdgeS000G026082F02AtanDown
  have hBridge8 : (q11EdgeS000G026082F02AtanDown ^ 2) = N3.frac (1699746224639299281) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G026082F02AtanDown ^ 2)) = N3.frac (-1699746224639299281) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1699746224639299281) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G026082F02AtanH3 = N3.frac (3924656479390129023421916141277189231106928231) (((77 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_49b908385e491a48
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G026082F02AtanH4 = N3.frac (207768827530242635709095) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_22915242a5ea48d5
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1699746224639299281 : Int) * (207768827530242635709095 : Int) * (((11 * 2 ^ 148 : Nat) : Int) : Int) = (-39239364465807069767182101274627706517855 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G026082F02AtanDown ^ 2)) * q11EdgeS000G026082F02AtanH4) = N3.frac (-39239364465807069767182101274627706517855) (((11 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 148 : Nat) : Int) + (-39239364465807069767182101274627706517855 : Int) * 7) * (((77 * 2 ^ 148 : Nat) : Int) : Int) = (3924656479390129023421916141277189231106928231 : Int) * 7 * ((11 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G026082F02AtanDown ^ 2)) * q11EdgeS000G026082F02AtanH4)) = N3.frac (3924656479390129023421916141277189231106928231) (((77 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (3924656479390129023421916141277189231106928231 : Int) * ((77 * 2 ^ 148 : Nat) : Int) = (3924656479390129023421916141277189231106928231 : Int) * ((77 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G026082F02AtanDown ^ 2)) * q11EdgeS000G026082F02AtanH4)) = q11EdgeS000G026082F02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G026082F02AtanDown ^ 2) 3 2 q11EdgeS000G026082F02AtanH4 q11EdgeS000G026082F02AtanH3 q11EdgeS000G026082F02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_f23f3514e7c71389 : q11EdgeS000G026082F02AtanH2 = N3.frac (518945618742480568368860638873512133387106688803415876002263512787853) (((385 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS000G026082F02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G026082F02AtanH2_exact : hsum (-q11EdgeS000G026082F02AtanDown ^ 2) 2 4 = q11EdgeS000G026082F02AtanH2 := by
  have hBridge1 : q11EdgeS000G026082F02AtanDown = N3.frac (1303743159) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1303743159 : Int) * (1303743159 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (1699746224639299281 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS000G026082F02AtanDown * q11EdgeS000G026082F02AtanDown) = N3.frac (1699746224639299281) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G026082F02AtanDown ^ 2) = (q11EdgeS000G026082F02AtanDown * q11EdgeS000G026082F02AtanDown) := pow_two q11EdgeS000G026082F02AtanDown
  have hBridge8 : (q11EdgeS000G026082F02AtanDown ^ 2) = N3.frac (1699746224639299281) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G026082F02AtanDown ^ 2)) = N3.frac (-1699746224639299281) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1699746224639299281) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G026082F02AtanH2 = N3.frac (518945618742480568368860638873512133387106688803415876002263512787853) (((385 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_f23f3514e7c71389
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G026082F02AtanH3 = N3.frac (3924656479390129023421916141277189231106928231) (((77 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_49b908385e491a48
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-1699746224639299281 : Int) * (3924656479390129023421916141277189231106928231 : Int) * (((77 * 2 ^ 222 : Nat) : Int) : Int) = (-6670920033849535695880310323151416081668266098028851796196901911 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((77 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G026082F02AtanDown ^ 2)) * q11EdgeS000G026082F02AtanH3) = N3.frac (-6670920033849535695880310323151416081668266098028851796196901911) (((77 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 222 : Nat) : Int) + (-6670920033849535695880310323151416081668266098028851796196901911 : Int) * 5) * (((385 * 2 ^ 222 : Nat) : Int) : Int) = (518945618742480568368860638873512133387106688803415876002263512787853 : Int) * 5 * ((77 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G026082F02AtanDown ^ 2)) * q11EdgeS000G026082F02AtanH3)) = N3.frac (518945618742480568368860638873512133387106688803415876002263512787853) (((385 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (518945618742480568368860638873512133387106688803415876002263512787853 : Int) * ((385 * 2 ^ 222 : Nat) : Int) = (518945618742480568368860638873512133387106688803415876002263512787853 : Int) * ((385 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G026082F02AtanDown ^ 2)) * q11EdgeS000G026082F02AtanH3)) = q11EdgeS000G026082F02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G026082F02AtanDown ^ 2) 2 3 q11EdgeS000G026082F02AtanH3 q11EdgeS000G026082F02AtanH2 q11EdgeS000G026082F02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_e5603e8d496818c5 : q11EdgeS000G026082F02AtanH1 = N3.frac (49013531952979819541228218839365795508866266354942397323089053120166240942351544850352698281) (((1155 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS000G026082F02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G026082F02AtanH1_exact : hsum (-q11EdgeS000G026082F02AtanDown ^ 2) 1 5 = q11EdgeS000G026082F02AtanH1 := by
  have hBridge1 : q11EdgeS000G026082F02AtanDown = N3.frac (1303743159) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1303743159 : Int) * (1303743159 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (1699746224639299281 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS000G026082F02AtanDown * q11EdgeS000G026082F02AtanDown) = N3.frac (1699746224639299281) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G026082F02AtanDown ^ 2) = (q11EdgeS000G026082F02AtanDown * q11EdgeS000G026082F02AtanDown) := pow_two q11EdgeS000G026082F02AtanDown
  have hBridge8 : (q11EdgeS000G026082F02AtanDown ^ 2) = N3.frac (1699746224639299281) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G026082F02AtanDown ^ 2)) = N3.frac (-1699746224639299281) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1699746224639299281) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G026082F02AtanH1 = N3.frac (49013531952979819541228218839365795508866266354942397323089053120166240942351544850352698281) (((1155 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_e5603e8d496818c5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G026082F02AtanH2 = N3.frac (518945618742480568368860638873512133387106688803415876002263512787853) (((385 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_f23f3514e7c71389
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-1699746224639299281 : Int) * (518945618742480568368860638873512133387106688803415876002263512787853 : Int) * (((385 * 2 ^ 296 : Nat) : Int) : Int) = (-882075856250636535418512661622163811563955881397902614358814141186361067914880728433693 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((385 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G026082F02AtanDown ^ 2)) * q11EdgeS000G026082F02AtanH2) = N3.frac (-882075856250636535418512661622163811563955881397902614358814141186361067914880728433693) (((385 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 296 : Nat) : Int) + (-882075856250636535418512661622163811563955881397902614358814141186361067914880728433693 : Int) * 3) * (((1155 * 2 ^ 296 : Nat) : Int) : Int) = (49013531952979819541228218839365795508866266354942397323089053120166240942351544850352698281 : Int) * 3 * ((385 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G026082F02AtanDown ^ 2)) * q11EdgeS000G026082F02AtanH2)) = N3.frac (49013531952979819541228218839365795508866266354942397323089053120166240942351544850352698281) (((1155 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (49013531952979819541228218839365795508866266354942397323089053120166240942351544850352698281 : Int) * ((1155 * 2 ^ 296 : Nat) : Int) = (49013531952979819541228218839365795508866266354942397323089053120166240942351544850352698281 : Int) * ((1155 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G026082F02AtanDown ^ 2)) * q11EdgeS000G026082F02AtanH2)) = q11EdgeS000G026082F02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G026082F02AtanDown ^ 2) 1 4 q11EdgeS000G026082F02AtanH2 q11EdgeS000G026082F02AtanH1 q11EdgeS000G026082F02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_05f2fdb97724284b : q11EdgeS000G026082F02AtanH0 = N3.frac (925861657644124906726632092277650004798045131814175158222044626786370817680298989642970402540196743225459560526253) (((385 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS000G026082F02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G026082F02AtanH0_exact : hsum (-q11EdgeS000G026082F02AtanDown ^ 2) 0 6 = q11EdgeS000G026082F02AtanH0 := by
  have hBridge1 : q11EdgeS000G026082F02AtanDown = N3.frac (1303743159) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1303743159 : Int) * (1303743159 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (1699746224639299281 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS000G026082F02AtanDown * q11EdgeS000G026082F02AtanDown) = N3.frac (1699746224639299281) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G026082F02AtanDown ^ 2) = (q11EdgeS000G026082F02AtanDown * q11EdgeS000G026082F02AtanDown) := pow_two q11EdgeS000G026082F02AtanDown
  have hBridge8 : (q11EdgeS000G026082F02AtanDown ^ 2) = N3.frac (1699746224639299281) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G026082F02AtanDown ^ 2)) = N3.frac (-1699746224639299281) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1699746224639299281) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G026082F02AtanH0 = N3.frac (925861657644124906726632092277650004798045131814175158222044626786370817680298989642970402540196743225459560526253) (((385 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_05f2fdb97724284b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G026082F02AtanH1 = N3.frac (49013531952979819541228218839365795508866266354942397323089053120166240942351544850352698281) (((1155 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_e5603e8d496818c5
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-1699746224639299281 : Int) * (49013531952979819541228218839365795508866266354942397323089053120166240942351544850352698281 : Int) * (((385 * 2 ^ 370 : Nat) : Int) : Int) = (-27770188631105036516738200578224874543956267440867605597765830487268380884243108158290583014470257850484411987 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((1155 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G026082F02AtanDown ^ 2)) * q11EdgeS000G026082F02AtanH1) = N3.frac (-27770188631105036516738200578224874543956267440867605597765830487268380884243108158290583014470257850484411987) (((385 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 370 : Nat) : Int) + (-27770188631105036516738200578224874543956267440867605597765830487268380884243108158290583014470257850484411987 : Int) * 1) * (((385 * 2 ^ 370 : Nat) : Int) : Int) = (925861657644124906726632092277650004798045131814175158222044626786370817680298989642970402540196743225459560526253 : Int) * 1 * ((385 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G026082F02AtanDown ^ 2)) * q11EdgeS000G026082F02AtanH1)) = N3.frac (925861657644124906726632092277650004798045131814175158222044626786370817680298989642970402540196743225459560526253) (((385 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (925861657644124906726632092277650004798045131814175158222044626786370817680298989642970402540196743225459560526253 : Int) * ((385 * 2 ^ 370 : Nat) : Int) = (925861657644124906726632092277650004798045131814175158222044626786370817680298989642970402540196743225459560526253 : Int) * ((385 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G026082F02AtanDown ^ 2)) * q11EdgeS000G026082F02AtanH1)) = q11EdgeS000G026082F02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G026082F02AtanDown ^ 2) 0 5 q11EdgeS000G026082F02AtanH1 q11EdgeS000G026082F02AtanH0 q11EdgeS000G026082F02AtanH1_exact hBridge33
theorem q11EdgeS000G026082F02AtanP0_exact : (q11EdgeS000G026082F02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G026082F02AtanP0 := by
  have hBridge1 : q11EdgeS000G026082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G026082F02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_040501df5ff1a4b9 : q11EdgeS000G026082F02AtanP1 = N3.frac (1699746224639299281) (((1 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS000G026082F02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G026082F02AtanP1_exact : (q11EdgeS000G026082F02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G026082F02AtanP1 := by
  have hBridge1 : q11EdgeS000G026082F02AtanP1 = N3.frac (1699746224639299281) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_040501df5ff1a4b9
  have hBridge2 : q11EdgeS000G026082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G026082F02AtanDown = N3.frac (1303743159) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1303743159 : Int) * (1303743159 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (1699746224639299281 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS000G026082F02AtanDown * q11EdgeS000G026082F02AtanDown) = N3.frac (1699746224639299281) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G026082F02AtanDown ^ 2) = (q11EdgeS000G026082F02AtanDown * q11EdgeS000G026082F02AtanDown) := pow_two q11EdgeS000G026082F02AtanDown
  have hBridge10 : (q11EdgeS000G026082F02AtanDown ^ 2) = N3.frac (1699746224639299281) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1699746224639299281 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (1699746224639299281 : Int) * 1 * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G026082F02AtanP0 * (q11EdgeS000G026082F02AtanDown ^ 2)) = N3.frac (1699746224639299281) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1699746224639299281 : Int) * ((1 * 2 ^ 74 : Nat) : Int) = (1699746224639299281 : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G026082F02AtanP0 * (q11EdgeS000G026082F02AtanDown ^ 2)) = q11EdgeS000G026082F02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G026082F02AtanDown ^ 2) 0 q11EdgeS000G026082F02AtanP0 q11EdgeS000G026082F02AtanP1 q11EdgeS000G026082F02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_f7181d9eed3effe4 : q11EdgeS000G026082F02AtanP2 = N3.frac (2889137228175551254180033458687116961) (((1 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS000G026082F02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G026082F02AtanP2_exact : (q11EdgeS000G026082F02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G026082F02AtanP2 := by
  have hBridge1 : q11EdgeS000G026082F02AtanP2 = N3.frac (2889137228175551254180033458687116961) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_f7181d9eed3effe4
  have hBridge2 : q11EdgeS000G026082F02AtanP1 = N3.frac (1699746224639299281) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_040501df5ff1a4b9
  have hBridge3 : q11EdgeS000G026082F02AtanDown = N3.frac (1303743159) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1303743159 : Int) * (1303743159 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (1699746224639299281 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS000G026082F02AtanDown * q11EdgeS000G026082F02AtanDown) = N3.frac (1699746224639299281) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G026082F02AtanDown ^ 2) = (q11EdgeS000G026082F02AtanDown * q11EdgeS000G026082F02AtanDown) := pow_two q11EdgeS000G026082F02AtanDown
  have hBridge10 : (q11EdgeS000G026082F02AtanDown ^ 2) = N3.frac (1699746224639299281) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1699746224639299281 : Int) * (1699746224639299281 : Int) * (((1 * 2 ^ 148 : Nat) : Int) : Int) = (2889137228175551254180033458687116961 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G026082F02AtanP1 * (q11EdgeS000G026082F02AtanDown ^ 2)) = N3.frac (2889137228175551254180033458687116961) (((1 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2889137228175551254180033458687116961 : Int) * ((1 * 2 ^ 148 : Nat) : Int) = (2889137228175551254180033458687116961 : Int) * ((1 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G026082F02AtanP1 * (q11EdgeS000G026082F02AtanDown ^ 2)) = q11EdgeS000G026082F02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G026082F02AtanDown ^ 2) 1 q11EdgeS000G026082F02AtanP1 q11EdgeS000G026082F02AtanP2 q11EdgeS000G026082F02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_a01bd19b57f45a06 : q11EdgeS000G026082F02AtanP3 = N3.frac (4910800096056243006093938946173030686600722341130205041) (((1 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS000G026082F02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G026082F02AtanP3_exact : (q11EdgeS000G026082F02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G026082F02AtanP3 := by
  have hBridge1 : q11EdgeS000G026082F02AtanP3 = N3.frac (4910800096056243006093938946173030686600722341130205041) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_a01bd19b57f45a06
  have hBridge2 : q11EdgeS000G026082F02AtanP2 = N3.frac (2889137228175551254180033458687116961) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_f7181d9eed3effe4
  have hBridge3 : q11EdgeS000G026082F02AtanDown = N3.frac (1303743159) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1303743159 : Int) * (1303743159 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (1699746224639299281 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS000G026082F02AtanDown * q11EdgeS000G026082F02AtanDown) = N3.frac (1699746224639299281) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G026082F02AtanDown ^ 2) = (q11EdgeS000G026082F02AtanDown * q11EdgeS000G026082F02AtanDown) := pow_two q11EdgeS000G026082F02AtanDown
  have hBridge10 : (q11EdgeS000G026082F02AtanDown ^ 2) = N3.frac (1699746224639299281) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2889137228175551254180033458687116961 : Int) * (1699746224639299281 : Int) * (((1 * 2 ^ 222 : Nat) : Int) : Int) = (4910800096056243006093938946173030686600722341130205041 : Int) * ((1 * 2 ^ 148 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G026082F02AtanP2 * (q11EdgeS000G026082F02AtanDown ^ 2)) = N3.frac (4910800096056243006093938946173030686600722341130205041) (((1 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4910800096056243006093938946173030686600722341130205041 : Int) * ((1 * 2 ^ 222 : Nat) : Int) = (4910800096056243006093938946173030686600722341130205041 : Int) * ((1 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G026082F02AtanP2 * (q11EdgeS000G026082F02AtanDown ^ 2)) = q11EdgeS000G026082F02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G026082F02AtanDown ^ 2) 2 q11EdgeS000G026082F02AtanP2 q11EdgeS000G026082F02AtanP3 q11EdgeS000G026082F02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_f5d8f25d3f554a0f : q11EdgeS000G026082F02AtanP4 = N3.frac (8347113923229907311778068802401281946932021414543284037550691994093875521) (((1 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS000G026082F02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G026082F02AtanP4_exact : (q11EdgeS000G026082F02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G026082F02AtanP4 := by
  have hBridge1 : q11EdgeS000G026082F02AtanP4 = N3.frac (8347113923229907311778068802401281946932021414543284037550691994093875521) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_f5d8f25d3f554a0f
  have hBridge2 : q11EdgeS000G026082F02AtanP3 = N3.frac (4910800096056243006093938946173030686600722341130205041) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_a01bd19b57f45a06
  have hBridge3 : q11EdgeS000G026082F02AtanDown = N3.frac (1303743159) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1303743159 : Int) * (1303743159 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (1699746224639299281 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS000G026082F02AtanDown * q11EdgeS000G026082F02AtanDown) = N3.frac (1699746224639299281) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G026082F02AtanDown ^ 2) = (q11EdgeS000G026082F02AtanDown * q11EdgeS000G026082F02AtanDown) := pow_two q11EdgeS000G026082F02AtanDown
  have hBridge10 : (q11EdgeS000G026082F02AtanDown ^ 2) = N3.frac (1699746224639299281) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4910800096056243006093938946173030686600722341130205041 : Int) * (1699746224639299281 : Int) * (((1 * 2 ^ 296 : Nat) : Int) : Int) = (8347113923229907311778068802401281946932021414543284037550691994093875521 : Int) * ((1 * 2 ^ 222 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G026082F02AtanP3 * (q11EdgeS000G026082F02AtanDown ^ 2)) = N3.frac (8347113923229907311778068802401281946932021414543284037550691994093875521) (((1 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8347113923229907311778068802401281946932021414543284037550691994093875521 : Int) * ((1 * 2 ^ 296 : Nat) : Int) = (8347113923229907311778068802401281946932021414543284037550691994093875521 : Int) * ((1 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G026082F02AtanP3 * (q11EdgeS000G026082F02AtanDown ^ 2)) = q11EdgeS000G026082F02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G026082F02AtanDown ^ 2) 3 q11EdgeS000G026082F02AtanP3 q11EdgeS000G026082F02AtanP4 q11EdgeS000G026082F02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_054f2e902206861b : q11EdgeS000G026082F02AtanP5 = N3.frac (14187975377644164766610732115010143339000742406209007173580387354133029611222453571078800401) (((1 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS000G026082F02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G026082F02AtanP5_exact : (q11EdgeS000G026082F02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G026082F02AtanP5 := by
  have hBridge1 : q11EdgeS000G026082F02AtanP5 = N3.frac (14187975377644164766610732115010143339000742406209007173580387354133029611222453571078800401) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_054f2e902206861b
  have hBridge2 : q11EdgeS000G026082F02AtanP4 = N3.frac (8347113923229907311778068802401281946932021414543284037550691994093875521) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_f5d8f25d3f554a0f
  have hBridge3 : q11EdgeS000G026082F02AtanDown = N3.frac (1303743159) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1303743159 : Int) * (1303743159 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (1699746224639299281 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS000G026082F02AtanDown * q11EdgeS000G026082F02AtanDown) = N3.frac (1699746224639299281) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G026082F02AtanDown ^ 2) = (q11EdgeS000G026082F02AtanDown * q11EdgeS000G026082F02AtanDown) := pow_two q11EdgeS000G026082F02AtanDown
  have hBridge10 : (q11EdgeS000G026082F02AtanDown ^ 2) = N3.frac (1699746224639299281) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (8347113923229907311778068802401281946932021414543284037550691994093875521 : Int) * (1699746224639299281 : Int) * (((1 * 2 ^ 370 : Nat) : Int) : Int) = (14187975377644164766610732115010143339000742406209007173580387354133029611222453571078800401 : Int) * ((1 * 2 ^ 296 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G026082F02AtanP4 * (q11EdgeS000G026082F02AtanDown ^ 2)) = N3.frac (14187975377644164766610732115010143339000742406209007173580387354133029611222453571078800401) (((1 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (14187975377644164766610732115010143339000742406209007173580387354133029611222453571078800401 : Int) * ((1 * 2 ^ 370 : Nat) : Int) = (14187975377644164766610732115010143339000742406209007173580387354133029611222453571078800401 : Int) * ((1 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G026082F02AtanP4 * (q11EdgeS000G026082F02AtanDown ^ 2)) = q11EdgeS000G026082F02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G026082F02AtanDown ^ 2) 4 q11EdgeS000G026082F02AtanP4 q11EdgeS000G026082F02AtanP5 q11EdgeS000G026082F02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_b7623b435bcdbe98 : q11EdgeS000G026082F02AtanP6 = N3.frac (24115957583426005535454051199503798710174857782480547976837804187438751706554291690262730687095995314701811681) (((1 * 2 ^ 444 : Nat) : Int)) := by simp only [q11EdgeS000G026082F02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G026082F02AtanP6_exact : (q11EdgeS000G026082F02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G026082F02AtanP6 := by
  have hBridge1 : q11EdgeS000G026082F02AtanP6 = N3.frac (24115957583426005535454051199503798710174857782480547976837804187438751706554291690262730687095995314701811681) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_b7623b435bcdbe98
  have hBridge2 : q11EdgeS000G026082F02AtanP5 = N3.frac (14187975377644164766610732115010143339000742406209007173580387354133029611222453571078800401) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_054f2e902206861b
  have hBridge3 : q11EdgeS000G026082F02AtanDown = N3.frac (1303743159) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1303743159 : Int) * (1303743159 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (1699746224639299281 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS000G026082F02AtanDown * q11EdgeS000G026082F02AtanDown) = N3.frac (1699746224639299281) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G026082F02AtanDown ^ 2) = (q11EdgeS000G026082F02AtanDown * q11EdgeS000G026082F02AtanDown) := pow_two q11EdgeS000G026082F02AtanDown
  have hBridge10 : (q11EdgeS000G026082F02AtanDown ^ 2) = N3.frac (1699746224639299281) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (14187975377644164766610732115010143339000742406209007173580387354133029611222453571078800401 : Int) * (1699746224639299281 : Int) * (((1 * 2 ^ 444 : Nat) : Int) : Int) = (24115957583426005535454051199503798710174857782480547976837804187438751706554291690262730687095995314701811681 : Int) * ((1 * 2 ^ 370 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G026082F02AtanP5 * (q11EdgeS000G026082F02AtanDown ^ 2)) = N3.frac (24115957583426005535454051199503798710174857782480547976837804187438751706554291690262730687095995314701811681) (((1 * 2 ^ 444 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (24115957583426005535454051199503798710174857782480547976837804187438751706554291690262730687095995314701811681 : Int) * ((1 * 2 ^ 444 : Nat) : Int) = (24115957583426005535454051199503798710174857782480547976837804187438751706554291690262730687095995314701811681 : Int) * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G026082F02AtanP5 * (q11EdgeS000G026082F02AtanDown ^ 2)) = q11EdgeS000G026082F02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G026082F02AtanDown ^ 2) 5 q11EdgeS000G026082F02AtanP5 q11EdgeS000G026082F02AtanP6 q11EdgeS000G026082F02AtanP5_exact hBridge19
def q11EdgeS000G026082F02AtanSeries : QI := ⟨((296415679814256854503240434399221775727891822092131618183504685501011514278264866284027592929176780601903712330869178179820213462770075147794336169 : Rat) / (5005 * 2 ^ 481)), ((296415679842677384308705399915048155971649029041594354796397653028177757228995928235803928620702274926523213018214356855860801046549409307019228759 : Rat) / (5005 * 2 ^ 481))⟩
def q11EdgeS000G026082F02AtanShifted : QI := ⟨((296415679814256854503240434399221775727891822092131618183504685501011514278264866284027592929176780601903712330869178179820213462770075147794336169 : Rat) / (5005 * 2 ^ 481)), ((296415679842677384308705399915048155971649029041594354796397653028177757228995928235803928620702274926523213018214356855860801046549409307019228759 : Rat) / (5005 * 2 ^ 481))⟩
def q11EdgeS000G026082F02AtanPositive : QI := ⟨((930575031125144962407121878836260445843281570398684605562732757374472228152154898639128162442489284334913969922799833817234006652407540903005555135952058616202821 : Rat) / (95462799072265625 * 2 ^ 481)), ((930575031125687040996784592468064755524685801437743495146618146789594223106287586546938873181996096690177504872019975263015522259982113192189020402613671673903547 : Rat) / (95462799072265625 * 2 ^ 481))⟩
def q11EdgeS000G026082F02AtanValue : QI := ⟨((1716679193731 : Rat) / 1099511627776), ((1716679193733 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_de174910f0dcc015 : q11EdgeS000G026082F02AtanSeries.lo = N3.frac (296415679814256854503240434399221775727891822092131618183504685501011514278264866284027592929176780601903712330869178179820213462770075147794336169) (((5005 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS000G026082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ecf494746db290bf : q11EdgeS000G026082F02AtanSeries.hi = N3.frac (296415679842677384308705399915048155971649029041594354796397653028177757228995928235803928620702274926523213018214356855860801046549409307019228759) (((5005 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS000G026082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G026082F02AtanSeries_exact : atser q11EdgeS000G026082F02AtanRatio = q11EdgeS000G026082F02AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G026082F02AtanRatio q11EdgeS000G026082F02AtanDown q11EdgeS000G026082F02AtanUp q11EdgeS000G026082F02AtanH0 q11EdgeS000G026082F02AtanP6 q11EdgeS000G026082F02AtanSeries
    q11EdgeS000G026082F02AtanDown_exact q11EdgeS000G026082F02AtanUp_exact q11EdgeS000G026082F02AtanH0_exact q11EdgeS000G026082F02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G026082F02AtanDown = N3.frac (1303743159) (137438953472) := rfl
  have hBridge5 : q11EdgeS000G026082F02AtanUp = N3.frac (10429945273) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G026082F02AtanH0 = N3.frac (925861657644124906726632092277650004798045131814175158222044626786370817680298989642970402540196743225459560526253) (((385 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_05f2fdb97724284b
  have hBridge7 : q11EdgeS000G026082F02AtanP6 = N3.frac (24115957583426005535454051199503798710174857782480547976837804187438751706554291690262730687095995314701811681) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_b7623b435bcdbe98
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt10 : (0 : Int) * 137438953472 ≤ (1303743159 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1303743159 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G026082F02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (1303743159 : Int) * (925861657644124906726632092277650004798045131814175158222044626786370817680298989642970402540196743225459560526253 : Int) * (((385 * 2 ^ 407 : Nat) : Int) : Int) = (1207085802333927903686359673416842922351768517175984121759733285165439107987926056821634514751257726494272496667248788653227 : Int) * 137438953472 * ((385 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G026082F02AtanDown * q11EdgeS000G026082F02AtanH0) = N3.frac (1207085802333927903686359673416842922351768517175984121759733285165439107987926056821634514751257726494272496667248788653227) (((385 * 2 ^ 407 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (1303743159 : Int) * (24115957583426005535454051199503798710174857782480547976837804187438751706554291690262730687095995314701811681 : Int) * (((1 * 2 ^ 481 : Nat) : Int) : Int) = (31441014722125826499544351210188821762903494527706924475373577661954826268919733253270582045960773467838539104010040279 : Int) * 137438953472 * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G026082F02AtanDown * q11EdgeS000G026082F02AtanP6) = N3.frac (31441014722125826499544351210188821762903494527706924475373577661954826268919733253270582045960773467838539104010040279) (((1 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (31441014722125826499544351210188821762903494527706924475373577661954826268919733253270582045960773467838539104010040279 : Int) * 1 * (((13 * 2 ^ 481 : Nat) : Int) : Int) = (31441014722125826499544351210188821762903494527706924475373577661954826268919733253270582045960773467838539104010040279 : Int) * ((1 * 2 ^ 481 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G026082F02AtanDown * q11EdgeS000G026082F02AtanP6) / (13 : Rat)) = N3.frac (31441014722125826499544351210188821762903494527706924475373577661954826268919733253270582045960773467838539104010040279) (((13 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((1207085802333927903686359673416842922351768517175984121759733285165439107987926056821634514751257726494272496667248788653227 : Int) * ((13 * 2 ^ 481 : Nat) : Int) - (31441014722125826499544351210188821762903494527706924475373577661954826268919733253270582045960773467838539104010040279 : Int) * ((385 * 2 ^ 407 : Nat) : Int)) * (((5005 * 2 ^ 481 : Nat) : Int) : Int) = (296415679814256854503240434399221775727891822092131618183504685501011514278264866284027592929176780601903712330869178179820213462770075147794336169 : Int) * ((385 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G026082F02AtanDown * q11EdgeS000G026082F02AtanH0) - ((q11EdgeS000G026082F02AtanDown * q11EdgeS000G026082F02AtanP6) / (13 : Rat))) = N3.frac (296415679814256854503240434399221775727891822092131618183504685501011514278264866284027592929176780601903712330869178179820213462770075147794336169) (((5005 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((1207085802333927903686359673416842922351768517175984121759733285165439107987926056821634514751257726494272496667248788653227 : Int) * ((13 * 2 ^ 481 : Nat) : Int) + (31441014722125826499544351210188821762903494527706924475373577661954826268919733253270582045960773467838539104010040279 : Int) * ((385 * 2 ^ 407 : Nat) : Int)) * (((5005 * 2 ^ 481 : Nat) : Int) : Int) = (296415679814256854503240458608803111764778226741282050028897442936702300612596712321682392634393007670098317349217353569615783698445185235525350999 : Int) * ((385 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G026082F02AtanDown * q11EdgeS000G026082F02AtanH0) + ((q11EdgeS000G026082F02AtanDown * q11EdgeS000G026082F02AtanP6) / (13 : Rat))) = N3.frac (296415679814256854503240458608803111764778226741282050028897442936702300612596712321682392634393007670098317349217353569615783698445185235525350999) (((5005 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((10429945273 : Int) * 137438953472 - (1303743159 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge43 : (q11EdgeS000G026082F02AtanUp - q11EdgeS000G026082F02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((296415679814256854503240458608803111764778226741282050028897442936702300612596712321682392634393007670098317349217353569615783698445185235525350999 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 481 : Nat) : Int)) * (((5005 * 2 ^ 481 : Nat) : Int) : Int) = (296415679842677384308705399915048155971649029041594354796397653028177757228995928235803928620702274926523213018214356855860801046549409307019228759 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G026082F02AtanDown * q11EdgeS000G026082F02AtanH0) + ((q11EdgeS000G026082F02AtanDown * q11EdgeS000G026082F02AtanP6) / (13 : Rat))) + (q11EdgeS000G026082F02AtanUp - q11EdgeS000G026082F02AtanDown)) = N3.frac (296415679842677384308705399915048155971649029041594354796397653028177757228995928235803928620702274926523213018214356855860801046549409307019228759) (((5005 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G026082F02AtanSeries.lo = N3.frac (296415679814256854503240434399221775727891822092131618183504685501011514278264866284027592929176780601903712330869178179820213462770075147794336169) (((5005 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_de174910f0dcc015
  have hBridge52 : q11EdgeS000G026082F02AtanSeries.hi = N3.frac (296415679842677384308705399915048155971649029041594354796397653028177757228995928235803928620702274926523213018214356855860801046549409307019228759) (((5005 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_ecf494746db290bf
  have hInt53 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (296415679814256854503240434399221775727891822092131618183504685501011514278264866284027592929176780601903712330869178179820213462770075147794336169 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) = (296415679814256854503240434399221775727891822092131618183504685501011514278264866284027592929176780601903712330869178179820213462770075147794336169 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G026082F02AtanDown * q11EdgeS000G026082F02AtanH0) - ((q11EdgeS000G026082F02AtanDown * q11EdgeS000G026082F02AtanP6) / (13 : Rat))) = q11EdgeS000G026082F02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (296415679842677384308705399915048155971649029041594354796397653028177757228995928235803928620702274926523213018214356855860801046549409307019228759 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) = (296415679842677384308705399915048155971649029041594354796397653028177757228995928235803928620702274926523213018214356855860801046549409307019228759 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G026082F02AtanDown * q11EdgeS000G026082F02AtanH0) + ((q11EdgeS000G026082F02AtanDown * q11EdgeS000G026082F02AtanP6) / (13 : Rat))) + (q11EdgeS000G026082F02AtanUp - q11EdgeS000G026082F02AtanDown)) = q11EdgeS000G026082F02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_21d768ffc31d05cb : q11EdgeS000G026082F02AtanShifted.lo = N3.frac (296415679814256854503240434399221775727891822092131618183504685501011514278264866284027592929176780601903712330869178179820213462770075147794336169) (((5005 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS000G026082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b6af838cf82912f7 : q11EdgeS000G026082F02AtanShifted.hi = N3.frac (296415679842677384308705399915048155971649029041594354796397653028177757228995928235803928620702274926523213018214356855860801046549409307019228759) (((5005 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS000G026082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G026082F02AtanShifted_exact : atanS q11EdgeS000G026082F02AtanReduced = q11EdgeS000G026082F02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G026082F02AtanReduced q11EdgeS000G026082F02AtanRatio q11EdgeS000G026082F02AtanIndex q11EdgeS000G026082F02AtanSeries q11EdgeS000G026082F02AtanShifted
    q11EdgeS000G026082F02AtanIndex_exact q11EdgeS000G026082F02AtanRatio_exact q11EdgeS000G026082F02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G026082F02AtanSeries.lo = N3.frac (296415679814256854503240434399221775727891822092131618183504685501011514278264866284027592929176780601903712330869178179820213462770075147794336169) (((5005 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_de174910f0dcc015
  have hBridge5 : q11EdgeS000G026082F02AtanSeries.hi = N3.frac (296415679842677384308705399915048155971649029041594354796397653028177757228995928235803928620702274926523213018214356855860801046549409307019228759) (((5005 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_ecf494746db290bf
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) + (296415679814256854503240434399221775727891822092131618183504685501011514278264866284027592929176780601903712330869178179820213462770075147794336169 : Int) * 1) * (((5005 * 2 ^ 481 : Nat) : Int) : Int) = (296415679814256854503240434399221775727891822092131618183504685501011514278264866284027592929176780601903712330869178179820213462770075147794336169 : Int) * 1 * ((5005 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G026082F02AtanSeries.lo) = N3.frac (296415679814256854503240434399221775727891822092131618183504685501011514278264866284027592929176780601903712330869178179820213462770075147794336169) (((5005 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) + (296415679842677384308705399915048155971649029041594354796397653028177757228995928235803928620702274926523213018214356855860801046549409307019228759 : Int) * 1) * (((5005 * 2 ^ 481 : Nat) : Int) : Int) = (296415679842677384308705399915048155971649029041594354796397653028177757228995928235803928620702274926523213018214356855860801046549409307019228759 : Int) * 1 * ((5005 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G026082F02AtanSeries.hi) = N3.frac (296415679842677384308705399915048155971649029041594354796397653028177757228995928235803928620702274926523213018214356855860801046549409307019228759) (((5005 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G026082F02AtanShifted.lo = N3.frac (296415679814256854503240434399221775727891822092131618183504685501011514278264866284027592929176780601903712330869178179820213462770075147794336169) (((5005 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_21d768ffc31d05cb
  have hBridge17 : q11EdgeS000G026082F02AtanShifted.hi = N3.frac (296415679842677384308705399915048155971649029041594354796397653028177757228995928235803928620702274926523213018214356855860801046549409307019228759) (((5005 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_b6af838cf82912f7
  have hInt18 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (296415679814256854503240434399221775727891822092131618183504685501011514278264866284027592929176780601903712330869178179820213462770075147794336169 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) = (296415679814256854503240434399221775727891822092131618183504685501011514278264866284027592929176780601903712330869178179820213462770075147794336169 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G026082F02AtanSeries.lo) = q11EdgeS000G026082F02AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (296415679842677384308705399915048155971649029041594354796397653028177757228995928235803928620702274926523213018214356855860801046549409307019228759 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) = (296415679842677384308705399915048155971649029041594354796397653028177757228995928235803928620702274926523213018214356855860801046549409307019228759 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G026082F02AtanSeries.hi) = q11EdgeS000G026082F02AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G026082F02AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_b153a21aa7968e05 : q11EdgeS000G026082F02AtanPositive.lo = N3.frac (930575031125144962407121878836260445843281570398684605562732757374472228152154898639128162442489284334913969922799833817234006652407540903005555135952058616202821) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS000G026082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_bcc45977f4841b74 : q11EdgeS000G026082F02AtanPositive.hi = N3.frac (930575031125687040996784592468064755524685801437743495146618146789594223106287586546938873181996096690177504872019975263015522259982113192189020402613671673903547) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS000G026082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G026082F02AtanPositive_exact : atanP q11EdgeS000G026082F02AtanMagnitude = q11EdgeS000G026082F02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G026082F02AtanMagnitude q11EdgeS000G026082F02AtanReduced q11EdgeS000G026082F02AtanShifted q11EdgeS000G026082F02AtanPositive
    q11EdgeS000G026082F02AtanReduced_exact q11EdgeS000G026082F02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G026082F02AtanMagnitude = N3.frac (981474201295178810869) (9310244610000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (9310244610000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9310244609999999999 rfl
  have hInt7 : (1 : Int) * 9310244610000000000 < (981474201295178810869 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 972163956685178810868 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G026082F02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G026082F02AtanShifted.lo = N3.frac (296415679814256854503240434399221775727891822092131618183504685501011514278264866284027592929176780601903712330869178179820213462770075147794336169) (((5005 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_21d768ffc31d05cb
  have hBridge24 : q11EdgeS000G026082F02AtanShifted.hi = N3.frac (296415679842677384308705399915048155971649029041594354796397653028177757228995928235803928620702274926523213018214356855860801046549409307019228759) (((5005 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_b6af838cf82912f7
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) - (296415679842677384308705399915048155971649029041594354796397653028177757228995928235803928620702274926523213018214356855860801046549409307019228759 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) = (930575031125144962407121878836260445843281570398684605562732757374472228152154898639128162442489284334913969922799833817234006652407540903005555135952058616202821 : Int) * 100000000000000000000 * ((5005 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G026082F02AtanShifted.hi) = N3.frac (930575031125144962407121878836260445843281570398684605562732757374472228152154898639128162442489284334913969922799833817234006652407540903005555135952058616202821) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) - (296415679814256854503240434399221775727891822092131618183504685501011514278264866284027592929176780601903712330869178179820213462770075147794336169 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) = (930575031125687040996784592468064755524685801437743495146618146789594223106287586546938873181996096690177504872019975263015522259982113192189020402613671673903547 : Int) * 200000000000000000000 * ((5005 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G026082F02AtanShifted.lo) = N3.frac (930575031125687040996784592468064755524685801437743495146618146789594223106287586546938873181996096690177504872019975263015522259982113192189020402613671673903547) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G026082F02AtanPositive.lo = N3.frac (930575031125144962407121878836260445843281570398684605562732757374472228152154898639128162442489284334913969922799833817234006652407540903005555135952058616202821) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_b153a21aa7968e05
  have hBridge46 : q11EdgeS000G026082F02AtanPositive.hi = N3.frac (930575031125687040996784592468064755524685801437743495146618146789594223106287586546938873181996096690177504872019975263015522259982113192189020402613671673903547) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_bcc45977f4841b74
  have hInt47 : (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (930575031125144962407121878836260445843281570398684605562732757374472228152154898639128162442489284334913969922799833817234006652407540903005555135952058616202821 : Int) * ((95462799072265625 * 2 ^ 481 : Nat) : Int) = (930575031125144962407121878836260445843281570398684605562732757374472228152154898639128162442489284334913969922799833817234006652407540903005555135952058616202821 : Int) * ((95462799072265625 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G026082F02AtanShifted.hi) = q11EdgeS000G026082F02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (930575031125687040996784592468064755524685801437743495146618146789594223106287586546938873181996096690177504872019975263015522259982113192189020402613671673903547 : Int) * ((95462799072265625 * 2 ^ 481 : Nat) : Int) = (930575031125687040996784592468064755524685801437743495146618146789594223106287586546938873181996096690177504872019975263015522259982113192189020402613671673903547 : Int) * ((95462799072265625 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G026082F02AtanShifted.lo) = q11EdgeS000G026082F02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G026082F02AtanValue_exact : atanI q11EdgeS000G026082F02AtanArgument = q11EdgeS000G026082F02AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G026082F02AtanArgument q11EdgeS000G026082F02AtanMagnitude q11EdgeS000G026082F02AtanPositive q11EdgeS000G026082F02AtanValue
    q11EdgeS000G026082F02AtanMagnitude_exact q11EdgeS000G026082F02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G026082F02AtanArgument = N3.frac (981474201295178810869) (9310244610000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (9310244610000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9310244609999999999 rfl
  have hInt7 : (0 : Int) * 9310244610000000000 ≤ (981474201295178810869 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 981474201295178810869 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G026082F02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G026082F02AtanPositive.lo = N3.frac (930575031125144962407121878836260445843281570398684605562732757374472228152154898639128162442489284334913969922799833817234006652407540903005555135952058616202821) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_b153a21aa7968e05
  have hBridge10 : q11EdgeS000G026082F02AtanPositive.hi = N3.frac (930575031125687040996784592468064755524685801437743495146618146789594223106287586546938873181996096690177504872019975263015522259982113192189020402613671673903547) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_bcc45977f4841b74
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1716679193731 : Int) * ((95462799072265625 * 2 ^ 481 : Nat) : Int) ≤ (930575031125144962407121878836260445843281570398684605562732757374472228152154898639128162442489284334913969922799833817234006652407540903005555135952058616202821 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 12383385991902490056152048321446707943385353058130474711472720449764655637260347992050005259438604203781386714871707892917086580120256287673748599329765873156096 rfl
  have hInt13 : (930575031125144962407121878836260445843281570398684605562732757374472228152154898639128162442489284334913969922799833817234006652407540903005555135952058616202821 : Int) * 1099511627776 < ((1716679193731 : Int)+1) * ((95462799072265625 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 583638323234001635846592021163828459913660152619595531226106647490183828890057726375554519194021223816502647642681398323197610619695031033721451400670234126843903 rfl
  have hBridge14 : (rdn q11EdgeS000G026082F02AtanPositive.lo) = N3.frac (1716679193731) 1099511627776 := root129_rdn_cert (1716679193731 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1716679193733 : Int)-1) * ((95462799072265625 * 2 ^ 481 : Nat) : Int) < (930575031125687040996784592468064755524685801437743495146618146789594223106287586546938873181996096690177504872019975263015522259982113192189020402613671673903547 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 12383389268566996271909240528933567295563368881280283218318614148706310917088663307065444982776489656400575173514875813470002367399462217746627045711621990121471 rfl
  have hInt17 : (930575031125687040996784592468064755524685801437743495146618146789594223106287586546938873181996096690177504872019975263015522259982113192189020402613671673903547 : Int) * 1099511627776 ≤ (1716679193733 : Int) * ((95462799072265625 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 583638319957337129630834828956341600561482136796445722719260753791242173610229411060539079470683338363883459184038230402644694832415825103648572954288378009878528 rfl
  have hBridge18 : (rup q11EdgeS000G026082F02AtanPositive.hi) = N3.frac (1716679193733) 1099511627776 := root129_rup_cert (1716679193733 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G026082F02AtanValue.lo = N3.frac (1716679193731) (1099511627776) := rfl
  have hBridge20 : q11EdgeS000G026082F02AtanValue.hi = N3.frac (1716679193733) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1716679193731 : Int) * 1099511627776 = (1716679193731 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G026082F02AtanPositive.lo) = q11EdgeS000G026082F02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1716679193733 : Int) * 1099511627776 = (1716679193733 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G026082F02AtanPositive.hi) = q11EdgeS000G026082F02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G026082F02 : EV := ⟨⟨((3264032030973 : Rat) / 1099511627776), ((1632016015541 : Rat) / 549755813888)⟩, ⟨((874315267897 : Rat) / 549755813888), ((218578816977 : Rat) / 137438953472)⟩, ⟨((1716679193731 : Rat) / 1099511627776), ((1716679193733 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS000G026082F02AtU_exact : edge q11EdgeS000G026082F02U q11EdgeS000G026082Y = q11EdgeS000G026082F02 := by
  refine q11Edge082_exact q11EdgeS000G026082F02U q11EdgeS000G026082Y q11EdgeS000G026082F02LogArgument q11EdgeS000G026082F02AtanArgument q11EdgeS000G026082F02LogValue q11EdgeS000G026082F02AtanValue q11EdgeS000G026082F02
    q11EdgeS000G026082F02LogArgument_exact q11EdgeS000G026082F02AtanArgument_exact q11EdgeS000G026082F02LogValue_exact q11EdgeS000G026082F02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G026082F02U = N3.frac (981474201295178810869) (200082645882704405000) := rfl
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
  have hInt18 : (0 : Int) * 200082645882704405000 ≤ (981474201295178810869 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 981474201295178810869 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G026082F02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (40016529176540881 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40016529176540880 rfl
  have hInt22 : (0 : Int) * 40016529176540881 ≤ (1862048922000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1862048922000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G026082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G026082F02LogValue.lo = N3.frac (874315267897) (274877906944) := rfl
  have hBridge25 : q11EdgeS000G026082F02LogValue.hi = N3.frac (218578816977) (68719476736) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (874315267897 : Int) * (549755813888 : Int) = (874315267897 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G026082F02LogValue.lo) = N3.frac (874315267897) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (218578816977 : Int) * (137438953472 : Int) = (218578816977 : Int) * 2 * 68719476736 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G026082F02LogValue.hi) = N3.frac (218578816977) (137438953472) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G026082F02AtanValue.lo = N3.frac (1716679193731) (1099511627776) := rfl
  have hBridge37 : q11EdgeS000G026082F02AtanValue.hi = N3.frac (1716679193733) (1099511627776) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((874315267897 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (324559454009 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G026082F02LogValue.lo) - (1 : Rat)) = N3.frac (324559454009) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (200082645882704405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (109996597832110652353297776640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (981474201295178810869 : Int) * (324559454009 : Int) * (109996597832110652353297776640000 : Int) = (318546730896282595499668514823821 : Int) * 200082645882704405000 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS000G026082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G026082F02LogValue.lo) - (1 : Rat))) = N3.frac (318546730896282595499668514823821) (109996597832110652353297776640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (40016529176540881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (20219962836785046388473856 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (1862048922000000 : Int) * (1716679193731 : Int) * (20219962836785046388473856 : Int) = (1468998456850476887859375 : Int) * 40016529176540881 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS000G026082Y * q11EdgeS000G026082F02AtanValue.lo) = N3.frac (1468998456850476887859375) (20219962836785046388473856) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (109996597832110652353297776640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (20219962836785046388473856 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (109996597832110652353297776640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((318546730896282595499668514823821 : Int) * 20219962836785046388473856 + (1468998456850476887859375 : Int) * 109996597832110652353297776640000) * (109996597832110652353297776640000 : Int) = (326538082501549189769623514823821 : Int) * 109996597832110652353297776640000 * 20219962836785046388473856 := rfl
  have hBridge57 : ((q11EdgeS000G026082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G026082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS000G026082Y * q11EdgeS000G026082F02AtanValue.lo)) = N3.frac (326538082501549189769623514823821) (109996597832110652353297776640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((218578816977 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (81139863505 : Int) * 137438953472 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G026082F02LogValue.hi) - (1 : Rat)) = N3.frac (81139863505) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (200082645882704405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (5499829891605532617664888832000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (981474201295178810869 : Int) * (81139863505 : Int) * (5499829891605532617664888832000 : Int) = (15927336545353940585695774087169 : Int) * 200082645882704405000 * 137438953472 := rfl
  have hBridge67 : (q11EdgeS000G026082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G026082F02LogValue.hi) - (1 : Rat))) = N3.frac (15927336545353940585695774087169) (5499829891605532617664888832000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (40016529176540881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (343739368225345788604055552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (1862048922000000 : Int) * (1716679193733 : Int) * (343739368225345788604055552 : Int) = (24972973766487201608015625 : Int) * 40016529176540881 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS000G026082Y * q11EdgeS000G026082F02AtanValue.hi) = N3.frac (24972973766487201608015625) (343739368225345788604055552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (5499829891605532617664888832000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (343739368225345788604055552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (5499829891605532617664888832000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((15927336545353940585695774087169 : Int) * 343739368225345788604055552 + (24972973766487201608015625 : Int) * 5499829891605532617664888832000) * (5499829891605532617664888832000 : Int) = (16326904125617735811424024087169 : Int) * 5499829891605532617664888832000 * 343739368225345788604055552 := rfl
  have hBridge77 : ((q11EdgeS000G026082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G026082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS000G026082Y * q11EdgeS000G026082F02AtanValue.hi)) = N3.frac (16326904125617735811424024087169) (5499829891605532617664888832000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (109996597832110652353297776640000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (3264032030973 : Int) * 109996597832110652353297776640000 ≤ (326538082501549189769623514823821 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 67710209330193402121377699332096 rfl
  have hInt80 : (326538082501549189769623514823821 : Int) * 1099511627776 < ((3264032030973 : Int)+1) * 109996597832110652353297776640000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 42286388501917250231920077307903 rfl
  have hBridge81 : (rdn ((q11EdgeS000G026082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G026082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS000G026082Y * q11EdgeS000G026082F02AtanValue.lo))) = N3.frac (3264032030973) 1099511627776 := root129_rdn_cert (3264032030973 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (5499829891605532617664888832000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((3264032031082 : Int)-1) * 5499829891605532617664888832000 < (16326904125617735811424024087169 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3443981460835186902385918214143 rfl
  have hInt84 : (16326904125617735811424024087169 : Int) * 1099511627776 ≤ (3264032031082 : Int) * 5499829891605532617664888832000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2055848430770345715278970617856 rfl
  have hBridge85 : (rup ((q11EdgeS000G026082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G026082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS000G026082Y * q11EdgeS000G026082F02AtanValue.hi))) = N3.frac (3264032031082) 1099511627776 := root129_rup_cert (3264032031082 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G026082F02.g.lo = N3.frac (3264032030973) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (3264032030973 : Int) * 1099511627776 = (3264032030973 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G026082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G026082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS000G026082Y * q11EdgeS000G026082F02AtanValue.lo))) = q11EdgeS000G026082F02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G026082F02.g.hi = N3.frac (1632016015541) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3264032031082 : Int) * 549755813888 = (1632016015541 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G026082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G026082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS000G026082Y * q11EdgeS000G026082F02AtanValue.hi))) = q11EdgeS000G026082F02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G026082F02.l.lo = N3.frac (874315267897) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (874315267897 : Int) * 549755813888 = (874315267897 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G026082F02LogValue.lo) = q11EdgeS000G026082F02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G026082F02.l.hi = N3.frac (218578816977) (137438953472) := rfl
  have hInt102 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (218578816977 : Int) * 137438953472 = (218578816977 : Int) * 137438953472 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G026082F02LogValue.hi) = q11EdgeS000G026082F02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G026082F02.a.lo = N3.frac (1716679193731) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1716679193731 : Int) * 1099511627776 = (1716679193731 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS000G026082F02AtanValue.lo = q11EdgeS000G026082F02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G026082F02.a.hi = N3.frac (1716679193733) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1716679193733 : Int) * 1099511627776 = (1716679193733 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS000G026082F02AtanValue.hi = q11EdgeS000G026082F02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G026082F02_exact : edge (q11EdgeS000G026082X + frequencyEdge 2) q11EdgeS000G026082Y = q11EdgeS000G026082F02 := by
  rw [q11EdgeS000G026082F02U_exact]
  exact q11EdgeS000G026082F02AtU_exact

end Li2Lean.P0.Q11Data
end
