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
def q11EdgeS000G026082F01U : Rat := ((781391555412474405869 : Rat) / 200082645882704405000)
def q11EdgeS000G026082F01LogArgument : Rat := ((610659443524624094021593208086984541645161 : Rat) / 40033065183423689990269516606404025000000)
def q11EdgeS000G026082F01AtanArgument : Rat := ((781391555412474405869 : Rat) / 9310244610000000000)
theorem q11EdgeS000G026082F01U_exact : q11EdgeS000G026082X + frequencyEdge 1 = q11EdgeS000G026082F01U := by
  have hBridge1 : q11EdgeS000G026082X = N3.frac (481267586588417798369) (200082645882704405000) := rfl
  have hBridge2 : frequencyEdge 1 = N3.frac (3) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200082645882704405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (200082645882704405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((481267586588417798369 : Int) * 2 + (3 : Int) * 200082645882704405000) * (200082645882704405000 : Int) = (781391555412474405869 : Int) * 200082645882704405000 * 2 := rfl
  have hBridge7 : (q11EdgeS000G026082X + frequencyEdge 1) = N3.frac (781391555412474405869) (200082645882704405000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G026082F01U = N3.frac (781391555412474405869) (200082645882704405000) := rfl
  have hInt9 : (200082645882704405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (200082645882704405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (781391555412474405869 : Int) * 200082645882704405000 = (781391555412474405869 : Int) * 200082645882704405000 := rfl
  have hBridge12 : (q11EdgeS000G026082X + frequencyEdge 1) = q11EdgeS000G026082F01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G026082F01LogArgument_exact : q11EdgeS000G026082F01U ^ 2 + q11EdgeS000G026082Y ^ 2 = q11EdgeS000G026082F01LogArgument := by
  have hBridge1 : q11EdgeS000G026082F01U = N3.frac (781391555412474405869) (200082645882704405000) := rfl
  have hInt2 : (200082645882704405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (200082645882704405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (40033065183423689990269516606404025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (781391555412474405869 : Int) * (781391555412474405869 : Int) * (40033065183423689990269516606404025000000 : Int) = (610572762869926059969493208086984541645161 : Int) * 200082645882704405000 * 200082645882704405000 := rfl
  have hBridge6 : (q11EdgeS000G026082F01U * q11EdgeS000G026082F01U) = N3.frac (610572762869926059969493208086984541645161) (40033065183423689990269516606404025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G026082F01U ^ 2) = (q11EdgeS000G026082F01U * q11EdgeS000G026082F01U) := pow_two q11EdgeS000G026082F01U
  have hBridge8 : (q11EdgeS000G026082F01U ^ 2) = N3.frac (610572762869926059969493208086984541645161) (40033065183423689990269516606404025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((610572762869926059969493208086984541645161 : Int) * 1601322607336947599610780664256161 + (3467226187921362084000000000000 : Int) * 40033065183423689990269516606404025000000) * (40033065183423689990269516606404025000000 : Int) = (610659443524624094021593208086984541645161 : Int) * 40033065183423689990269516606404025000000 * 1601322607336947599610780664256161 := rfl
  have hBridge21 : ((q11EdgeS000G026082F01U ^ 2) + (q11EdgeS000G026082Y ^ 2)) = N3.frac (610659443524624094021593208086984541645161) (40033065183423689990269516606404025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G026082F01LogArgument = N3.frac (610659443524624094021593208086984541645161) (40033065183423689990269516606404025000000) := rfl
  have hInt23 : (40033065183423689990269516606404025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (40033065183423689990269516606404025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (610659443524624094021593208086984541645161 : Int) * 40033065183423689990269516606404025000000 = (610659443524624094021593208086984541645161 : Int) * 40033065183423689990269516606404025000000 := rfl
  have hBridge26 : ((q11EdgeS000G026082F01U ^ 2) + (q11EdgeS000G026082Y ^ 2)) = q11EdgeS000G026082F01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G026082F01AtanArgument_exact : q11EdgeS000G026082F01U / q11EdgeS000G026082Y = q11EdgeS000G026082F01AtanArgument := by
  have hBridge1 : q11EdgeS000G026082F01U = N3.frac (781391555412474405869) (200082645882704405000) := rfl
  have hBridge2 : q11EdgeS000G026082Y = N3.frac (1862048922000000) (40016529176540881) := rfl
  have hInt3 : (200082645882704405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (40016529176540881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (9310244610000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1862048922000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (781391555412474405869 : Int) * 40016529176540881 * (9310244610000000000 : Int) = (781391555412474405869 : Int) * 200082645882704405000 * (1862048922000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G026082F01U / q11EdgeS000G026082Y) = N3.frac (781391555412474405869) (9310244610000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G026082F01AtanArgument = N3.frac (781391555412474405869) (9310244610000000000) := rfl
  have hInt10 : (9310244610000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (9310244610000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (781391555412474405869 : Int) * 9310244610000000000 = (781391555412474405869 : Int) * 9310244610000000000 := rfl
  have hBridge13 : (q11EdgeS000G026082F01U / q11EdgeS000G026082Y) = q11EdgeS000G026082F01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G026082F01LogK : Int := 4
def q11EdgeS000G026082F01LogDown : Rat := ((1048238430673 : Rat) / 1099511627776)
def q11EdgeS000G026082F01LogUp : Rat := ((524119215337 : Rat) / 549755813888)
def q11EdgeS000G026082F01LogY : Rat := ((-51273197103 : Rat) / 2147750058449)
theorem q11EdgeS000G026082F01LogK_exact : logRed q11EdgeS000G026082F01LogArgument = q11EdgeS000G026082F01LogK := by
  have hBridge1 : q11EdgeS000G026082F01LogArgument = N3.frac (610659443524624094021593208086984541645161) (40033065183423689990269516606404025000000) := rfl
  have hInt2 : (40033065183423689990269516606404025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-10775473976330421887585180807609646555559 : Int) * 610659443524624094021593208086984541645161 + (164367752305527049778151536120892146383154 : Int) * 40033065183423689990269516606404025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G026082F01LogArgument.num = (610659443524624094021593208086984541645161 : Int) ∧ q11EdgeS000G026082F01LogArgument.den = (40033065183423689990269516606404025000000 : Nat) := N3.canonical hInt2 (-10775473976330421887585180807609646555559) (164367752305527049778151536120892146383154) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 138 ≤ 610659443524624094021593208086984541645161 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (610659443524624094021593208086984541645161 : Nat) < 2 ^ (138 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 610659443524624094021593208086984541645161 = 138 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 134 ≤ 40033065183423689990269516606404025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (40033065183423689990269516606404025000000 : Nat) < 2 ^ (134 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 40033065183423689990269516606404025000000 = 134 := N3.log2 hInt8 hInt9
  have hBridge11 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt12 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt13 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge14 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (4 : Int) = (16 : Rat) := hBridge14
  have hBridge16 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge15.trans hBridge11
  have hInt17 : (40033065183423689990269516606404025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (640529042934779039844312265702464400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (610659443524624094021593208086984541645161 : Int) * 1 * (640529042934779039844312265702464400000000 : Int) = (610659443524624094021593208086984541645161 : Int) * 40033065183423689990269516606404025000000 * (16 : Int) := rfl
  have hBridge22 : (q11EdgeS000G026082F01LogArgument / pow2z (4 : Int)) = N3.frac (610659443524624094021593208086984541645161) (640529042934779039844312265702464400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (640529042934779039844312265702464400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 640529042934779039844312265702464399999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (610659443524624094021593208086984541645161 : Int) * 3 ≤ (4 : Int) * 640529042934779039844312265702464400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 730137841165243877312469438548903975064517 rfl
  have hBridge42 : (q11EdgeS000G026082F01LogArgument / pow2z (4 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (640529042934779039844312265702464400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 640529042934779039844312265702464399999999 rfl
  have hInt45 : (2 : Int) * 640529042934779039844312265702464400000000 ≤ (610659443524624094021593208086984541645161 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 550920244704314202376155092856024824935483 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G026082F01LogArgument / pow2z (4 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (138 : Int) - 134 = 4 := rfl
  have he : (Nat.log2 q11EdgeS000G026082F01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G026082F01LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 610659443524624094021593208086984541645161 : Int) - (Nat.log2 40033065183423689990269516606404025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS000G026082F01LogArgument (4) he hBridge42 hBridge46
theorem q11EdgeS000G026082F01LogDown_exact : rdn (q11EdgeS000G026082F01LogArgument / pow2z q11EdgeS000G026082F01LogK) = q11EdgeS000G026082F01LogDown := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G026082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS000G026082F01LogK]
  have hBridge8 : pow2z q11EdgeS000G026082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G026082F01LogArgument = N3.frac (610659443524624094021593208086984541645161) (40033065183423689990269516606404025000000) := rfl
  have hInt10 : (40033065183423689990269516606404025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (640529042934779039844312265702464400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (610659443524624094021593208086984541645161 : Int) * 1 * (640529042934779039844312265702464400000000 : Int) = (610659443524624094021593208086984541645161 : Int) * 40033065183423689990269516606404025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS000G026082F01LogArgument / pow2z q11EdgeS000G026082F01LogK) = N3.frac (610659443524624094021593208086984541645161) (640529042934779039844312265702464400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (640529042934779039844312265702464400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1048238430673 : Int) * 640529042934779039844312265702464400000000 ≤ (610659443524624094021593208086984541645161 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 114361337775590671709975778969690903591936 rfl
  have hInt18 : (610659443524624094021593208086984541645161 : Int) * 1099511627776 < ((1048238430673 : Int)+1) * 640529042934779039844312265702464400000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 526167705159188368134336486732773496408063 rfl
  have hBridge19 : (rdn (q11EdgeS000G026082F01LogArgument / pow2z q11EdgeS000G026082F01LogK)) = N3.frac (1048238430673) 1099511627776 := root129_rdn_cert (1048238430673 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G026082F01LogDown = N3.frac (1048238430673) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1048238430673 : Int) * 1099511627776 = (1048238430673 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G026082F01LogArgument / pow2z q11EdgeS000G026082F01LogK)) = q11EdgeS000G026082F01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G026082F01LogUp_exact : rup (q11EdgeS000G026082F01LogArgument / pow2z q11EdgeS000G026082F01LogK) = q11EdgeS000G026082F01LogUp := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G026082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS000G026082F01LogK]
  have hBridge8 : pow2z q11EdgeS000G026082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G026082F01LogArgument = N3.frac (610659443524624094021593208086984541645161) (40033065183423689990269516606404025000000) := rfl
  have hInt10 : (40033065183423689990269516606404025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (640529042934779039844312265702464400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (610659443524624094021593208086984541645161 : Int) * 1 * (640529042934779039844312265702464400000000 : Int) = (610659443524624094021593208086984541645161 : Int) * 40033065183423689990269516606404025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS000G026082F01LogArgument / pow2z q11EdgeS000G026082F01LogK) = N3.frac (610659443524624094021593208086984541645161) (640529042934779039844312265702464400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (640529042934779039844312265702464400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1048238430674 : Int)-1) * 640529042934779039844312265702464400000000 < (610659443524624094021593208086984541645161 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 114361337775590671709975778969690903591935 rfl
  have hInt18 : (610659443524624094021593208086984541645161 : Int) * 1099511627776 ≤ (1048238430674 : Int) * 640529042934779039844312265702464400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 526167705159188368134336486732773496408064 rfl
  have hBridge19 : (rup (q11EdgeS000G026082F01LogArgument / pow2z q11EdgeS000G026082F01LogK)) = N3.frac (1048238430674) 1099511627776 := root129_rup_cert (1048238430674 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G026082F01LogUp = N3.frac (524119215337) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1048238430674 : Int) * 549755813888 = (524119215337 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G026082F01LogArgument / pow2z q11EdgeS000G026082F01LogK)) = q11EdgeS000G026082F01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G026082F01LogY_exact : logCoordinate q11EdgeS000G026082F01LogDown = q11EdgeS000G026082F01LogY := by
  have hBridge1 : q11EdgeS000G026082F01LogDown = N3.frac (1048238430673) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1048238430673 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-51273197103 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS000G026082F01LogDown - (1 : Rat)) = N3.frac (-51273197103) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1048238430673 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2147750058449 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS000G026082F01LogDown + (1 : Rat)) = N3.frac (2147750058449) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2147750058449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2147750058449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-51273197103 : Int) * 1099511627776 * (2147750058449 : Int) = (-51273197103 : Int) * 1099511627776 * (2147750058449 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G026082F01LogDown - (1 : Rat)) / (q11EdgeS000G026082F01LogDown + (1 : Rat))) = N3.frac (-51273197103) (2147750058449) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G026082F01LogDown = ((q11EdgeS000G026082F01LogDown - (1 : Rat)) / (q11EdgeS000G026082F01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G026082F01LogDown = N3.frac (-51273197103) (2147750058449) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G026082F01LogY = N3.frac (-51273197103) (2147750058449) := rfl
  have hInt23 : (2147750058449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2147750058449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-51273197103 : Int) * 2147750058449 = (-51273197103 : Int) * 2147750058449 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G026082F01LogDown = q11EdgeS000G026082F01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G026082F01LogH0 : Rat := ((804230703620061755570994854636924573930394310618174089794668104358741454286166825155851143223257391880546892852940786151245452 : Rat) / 804077898210042166612618637229087121460716597323970914430032926845373290972983846533108629548736095313254620308846009785780385)
def q11EdgeS000G026082F01LogH1 : Rat := ((174372979535459527377819927072200153006121644613653260146149478389703276167265305043093567605600717089 : Rat) / 522940045623408642757033940679719714989235033587082278717540472812600828718293957116726184512964273155)
def q11EdgeS000G026082F01LogH2 : Rat := ((7560839161013999732533251666407310113907132505800281711496546706149921069152 : Rat) / 37788805720520366953712750465308494096244393945603475777895814671590770668385)
def q11EdgeS000G026082F01LogH3 : Rat := ((234164038902191104489470156024264858815543138750455 : Rat) / 1638421669636207448157641415161433801826128194702477)
def q11EdgeS000G026082F01LogH4 : Rat := ((50764793915914979867475092 : Rat) / 456670201043200608712274499)
def q11EdgeS000G026082F01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G026082F01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G026082F01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G026082F01LogP1 : Rat := ((2628940741163087592609 : Rat) / 4612830313567682916285601)
def q11EdgeS000G026082F01LogP2 : Rat := ((6911329420547124314149418729400999151426881 : Rat) / 21278203501768927898151187209888750673066599931201)
def q11EdgeS000G026082F01LogP3 : Rat := ((18169475489275409696783875103223220131387260303664282869579522529 : Rat) / 98152742131221732347305845364437647003232192066502534488041077069066936801)
def q11EdgeS000G026082F01LogP4 : Rat := ((47766474359320249137855744895949760660970147808251877784802634510353576638338289388161 : Rat) / 452761944262691465590505576346077675315355007434703271616918158279308076812375720447381977933302401)
def q11EdgeS000G026082F01LogP5 : Rat := ((125575230504938995335460158211424132894224395818712571530683173001028253368087819812123790637763349035702049 : Rat) / 2088514021324784848344463992802823692105757395646677699818267342455515041488269731254827609217496351462999013789210415028001)
def q11EdgeS000G026082F01LogP6 : Rat := ((330129839555379888591370932137985872170160182839087873820201083950217239033279702493352737421825085083168537511764357763618555841 : Rat) / 9633960787878109696975473110523061928303353743839890919501186308715845110183057600559191815585153579789430575733977116503640915672191113073328113601)
theorem q11EdgeS000G026082F01LogH6_exact : hsum (q11EdgeS000G026082F01LogY ^ 2) 6 0 = q11EdgeS000G026082F01LogH6 := by
  have hBridge1 : q11EdgeS000G026082F01LogY = N3.frac (-51273197103) (2147750058449) := rfl
  have hInt2 : (2147750058449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2147750058449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4612830313567682916285601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-51273197103 : Int) * (-51273197103 : Int) * (4612830313567682916285601 : Int) = (2628940741163087592609 : Int) * 2147750058449 * 2147750058449 := rfl
  have hBridge6 : (q11EdgeS000G026082F01LogY * q11EdgeS000G026082F01LogY) = N3.frac (2628940741163087592609) (4612830313567682916285601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G026082F01LogY ^ 2) = (q11EdgeS000G026082F01LogY * q11EdgeS000G026082F01LogY) := pow_two q11EdgeS000G026082F01LogY
  have hBridge8 : (q11EdgeS000G026082F01LogY ^ 2) = N3.frac (2628940741163087592609) (4612830313567682916285601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G026082F01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G026082F01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G026082F01LogH5_exact : hsum (q11EdgeS000G026082F01LogY ^ 2) 5 1 = q11EdgeS000G026082F01LogH5 := by
  have hBridge1 : q11EdgeS000G026082F01LogY = N3.frac (-51273197103) (2147750058449) := rfl
  have hInt2 : (2147750058449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2147750058449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4612830313567682916285601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-51273197103 : Int) * (-51273197103 : Int) * (4612830313567682916285601 : Int) = (2628940741163087592609 : Int) * 2147750058449 * 2147750058449 := rfl
  have hBridge6 : (q11EdgeS000G026082F01LogY * q11EdgeS000G026082F01LogY) = N3.frac (2628940741163087592609) (4612830313567682916285601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G026082F01LogY ^ 2) = (q11EdgeS000G026082F01LogY * q11EdgeS000G026082F01LogY) := pow_two q11EdgeS000G026082F01LogY
  have hBridge8 : (q11EdgeS000G026082F01LogY ^ 2) = N3.frac (2628940741163087592609) (4612830313567682916285601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G026082F01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G026082F01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4612830313567682916285601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2628940741163087592609 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4612830313567682916285601 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G026082F01LogY ^ 2) * q11EdgeS000G026082F01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G026082F01LogY ^ 2) * q11EdgeS000G026082F01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G026082F01LogY ^ 2) * q11EdgeS000G026082F01LogH6)) = q11EdgeS000G026082F01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G026082F01LogY ^ 2) 5 0 q11EdgeS000G026082F01LogH6 q11EdgeS000G026082F01LogH5 q11EdgeS000G026082F01LogH6_exact hBridge32
theorem q11EdgeS000G026082F01LogH4_exact : hsum (q11EdgeS000G026082F01LogY ^ 2) 4 2 = q11EdgeS000G026082F01LogH4 := by
  have hBridge1 : q11EdgeS000G026082F01LogY = N3.frac (-51273197103) (2147750058449) := rfl
  have hInt2 : (2147750058449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2147750058449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4612830313567682916285601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-51273197103 : Int) * (-51273197103 : Int) * (4612830313567682916285601 : Int) = (2628940741163087592609 : Int) * 2147750058449 * 2147750058449 := rfl
  have hBridge6 : (q11EdgeS000G026082F01LogY * q11EdgeS000G026082F01LogY) = N3.frac (2628940741163087592609) (4612830313567682916285601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G026082F01LogY ^ 2) = (q11EdgeS000G026082F01LogY * q11EdgeS000G026082F01LogY) := pow_two q11EdgeS000G026082F01LogY
  have hBridge8 : (q11EdgeS000G026082F01LogY ^ 2) = N3.frac (2628940741163087592609) (4612830313567682916285601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G026082F01LogH4 = N3.frac (50764793915914979867475092) (456670201043200608712274499) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G026082F01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4612830313567682916285601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (50741133449244512079141611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2628940741163087592609 : Int) * (1 : Int) * (50741133449244512079141611 : Int) = (2628940741163087592609 : Int) * 4612830313567682916285601 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G026082F01LogY ^ 2) * q11EdgeS000G026082F01LogH5) = N3.frac (2628940741163087592609) (50741133449244512079141611) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (50741133449244512079141611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (456670201043200608712274499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 50741133449244512079141611 + (2628940741163087592609 : Int) * 9) * (456670201043200608712274499 : Int) = (50764793915914979867475092 : Int) * 9 * 50741133449244512079141611 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G026082F01LogY ^ 2) * q11EdgeS000G026082F01LogH5)) = N3.frac (50764793915914979867475092) (456670201043200608712274499) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (456670201043200608712274499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (456670201043200608712274499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (50764793915914979867475092 : Int) * 456670201043200608712274499 = (50764793915914979867475092 : Int) * 456670201043200608712274499 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G026082F01LogY ^ 2) * q11EdgeS000G026082F01LogH5)) = q11EdgeS000G026082F01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G026082F01LogY ^ 2) 4 1 q11EdgeS000G026082F01LogH5 q11EdgeS000G026082F01LogH4 q11EdgeS000G026082F01LogH5_exact hBridge32
theorem q11EdgeS000G026082F01LogH3_exact : hsum (q11EdgeS000G026082F01LogY ^ 2) 3 3 = q11EdgeS000G026082F01LogH3 := by
  have hBridge1 : q11EdgeS000G026082F01LogY = N3.frac (-51273197103) (2147750058449) := rfl
  have hInt2 : (2147750058449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2147750058449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4612830313567682916285601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-51273197103 : Int) * (-51273197103 : Int) * (4612830313567682916285601 : Int) = (2628940741163087592609 : Int) * 2147750058449 * 2147750058449 := rfl
  have hBridge6 : (q11EdgeS000G026082F01LogY * q11EdgeS000G026082F01LogY) = N3.frac (2628940741163087592609) (4612830313567682916285601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G026082F01LogY ^ 2) = (q11EdgeS000G026082F01LogY * q11EdgeS000G026082F01LogY) := pow_two q11EdgeS000G026082F01LogY
  have hBridge8 : (q11EdgeS000G026082F01LogY ^ 2) = N3.frac (2628940741163087592609) (4612830313567682916285601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G026082F01LogH3 = N3.frac (234164038902191104489470156024264858815543138750455) (1638421669636207448157641415161433801826128194702477) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G026082F01LogH4 = N3.frac (50764793915914979867475092) (456670201043200608712274499) := rfl
  have hInt19 : (4612830313567682916285601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (456670201043200608712274499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (234060238519458206879663059308776257403732599243211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2628940741163087592609 : Int) * (50764793915914979867475092 : Int) * (234060238519458206879663059308776257403732599243211 : Int) = (14828626104699658543870959355514487401505643892 : Int) * 4612830313567682916285601 * 456670201043200608712274499 := rfl
  have hBridge23 : ((q11EdgeS000G026082F01LogY ^ 2) * q11EdgeS000G026082F01LogH4) = N3.frac (14828626104699658543870959355514487401505643892) (234060238519458206879663059308776257403732599243211) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (234060238519458206879663059308776257403732599243211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1638421669636207448157641415161433801826128194702477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 234060238519458206879663059308776257403732599243211 + (14828626104699658543870959355514487401505643892 : Int) * 7) * (1638421669636207448157641415161433801826128194702477 : Int) = (234164038902191104489470156024264858815543138750455 : Int) * 7 * 234060238519458206879663059308776257403732599243211 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G026082F01LogY ^ 2) * q11EdgeS000G026082F01LogH4)) = N3.frac (234164038902191104489470156024264858815543138750455) (1638421669636207448157641415161433801826128194702477) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1638421669636207448157641415161433801826128194702477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1638421669636207448157641415161433801826128194702477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (234164038902191104489470156024264858815543138750455 : Int) * 1638421669636207448157641415161433801826128194702477 = (234164038902191104489470156024264858815543138750455 : Int) * 1638421669636207448157641415161433801826128194702477 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G026082F01LogY ^ 2) * q11EdgeS000G026082F01LogH4)) = q11EdgeS000G026082F01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G026082F01LogY ^ 2) 3 2 q11EdgeS000G026082F01LogH4 q11EdgeS000G026082F01LogH3 q11EdgeS000G026082F01LogH4_exact hBridge32
theorem q11EdgeS000G026082F01LogH2_exact : hsum (q11EdgeS000G026082F01LogY ^ 2) 2 4 = q11EdgeS000G026082F01LogH2 := by
  have hBridge1 : q11EdgeS000G026082F01LogY = N3.frac (-51273197103) (2147750058449) := rfl
  have hInt2 : (2147750058449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2147750058449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4612830313567682916285601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-51273197103 : Int) * (-51273197103 : Int) * (4612830313567682916285601 : Int) = (2628940741163087592609 : Int) * 2147750058449 * 2147750058449 := rfl
  have hBridge6 : (q11EdgeS000G026082F01LogY * q11EdgeS000G026082F01LogY) = N3.frac (2628940741163087592609) (4612830313567682916285601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G026082F01LogY ^ 2) = (q11EdgeS000G026082F01LogY * q11EdgeS000G026082F01LogY) := pow_two q11EdgeS000G026082F01LogY
  have hBridge8 : (q11EdgeS000G026082F01LogY ^ 2) = N3.frac (2628940741163087592609) (4612830313567682916285601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G026082F01LogH2 = N3.frac (7560839161013999732533251666407310113907132505800281711496546706149921069152) (37788805720520366953712750465308494096244393945603475777895814671590770668385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G026082F01LogH3 = N3.frac (234164038902191104489470156024264858815543138750455) (1638421669636207448157641415161433801826128194702477) := rfl
  have hInt19 : (4612830313567682916285601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1638421669636207448157641415161433801826128194702477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (7557761144104073390742550093061698819248878789120695155579162934318154133677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2628940741163087592609 : Int) * (234164038902191104489470156024264858815543138750455 : Int) * (7557761144104073390742550093061698819248878789120695155579162934318154133677 : Int) = (615603381985268358140314669122258931650743335917311183476754366353387095 : Int) * 4612830313567682916285601 * 1638421669636207448157641415161433801826128194702477 := rfl
  have hBridge23 : ((q11EdgeS000G026082F01LogY ^ 2) * q11EdgeS000G026082F01LogH3) = N3.frac (615603381985268358140314669122258931650743335917311183476754366353387095) (7557761144104073390742550093061698819248878789120695155579162934318154133677) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7557761144104073390742550093061698819248878789120695155579162934318154133677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (37788805720520366953712750465308494096244393945603475777895814671590770668385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 7557761144104073390742550093061698819248878789120695155579162934318154133677 + (615603381985268358140314669122258931650743335917311183476754366353387095 : Int) * 5) * (37788805720520366953712750465308494096244393945603475777895814671590770668385 : Int) = (7560839161013999732533251666407310113907132505800281711496546706149921069152 : Int) * 5 * 7557761144104073390742550093061698819248878789120695155579162934318154133677 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G026082F01LogY ^ 2) * q11EdgeS000G026082F01LogH3)) = N3.frac (7560839161013999732533251666407310113907132505800281711496546706149921069152) (37788805720520366953712750465308494096244393945603475777895814671590770668385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (37788805720520366953712750465308494096244393945603475777895814671590770668385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (37788805720520366953712750465308494096244393945603475777895814671590770668385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (7560839161013999732533251666407310113907132505800281711496546706149921069152 : Int) * 37788805720520366953712750465308494096244393945603475777895814671590770668385 = (7560839161013999732533251666407310113907132505800281711496546706149921069152 : Int) * 37788805720520366953712750465308494096244393945603475777895814671590770668385 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G026082F01LogY ^ 2) * q11EdgeS000G026082F01LogH3)) = q11EdgeS000G026082F01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G026082F01LogY ^ 2) 2 3 q11EdgeS000G026082F01LogH3 q11EdgeS000G026082F01LogH2 q11EdgeS000G026082F01LogH3_exact hBridge32
theorem q11EdgeS000G026082F01LogH1_exact : hsum (q11EdgeS000G026082F01LogY ^ 2) 1 5 = q11EdgeS000G026082F01LogH1 := by
  have hBridge1 : q11EdgeS000G026082F01LogY = N3.frac (-51273197103) (2147750058449) := rfl
  have hInt2 : (2147750058449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2147750058449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4612830313567682916285601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-51273197103 : Int) * (-51273197103 : Int) * (4612830313567682916285601 : Int) = (2628940741163087592609 : Int) * 2147750058449 * 2147750058449 := rfl
  have hBridge6 : (q11EdgeS000G026082F01LogY * q11EdgeS000G026082F01LogY) = N3.frac (2628940741163087592609) (4612830313567682916285601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G026082F01LogY ^ 2) = (q11EdgeS000G026082F01LogY * q11EdgeS000G026082F01LogY) := pow_two q11EdgeS000G026082F01LogY
  have hBridge8 : (q11EdgeS000G026082F01LogY ^ 2) = N3.frac (2628940741163087592609) (4612830313567682916285601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G026082F01LogH1 = N3.frac (174372979535459527377819927072200153006121644613653260146149478389703276167265305043093567605600717089) (522940045623408642757033940679719714989235033587082278717540472812600828718293957116726184512964273155) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G026082F01LogH2 = N3.frac (7560839161013999732533251666407310113907132505800281711496546706149921069152) (37788805720520366953712750465308494096244393945603475777895814671590770668385) := rfl
  have hInt19 : (4612830313567682916285601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (37788805720520366953712750465308494096244393945603475777895814671590770668385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (174313348541136214252344646893239904996411677862360759572513490937533609572764652372242061504321424385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2628940741163087592609 : Int) * (7560839161013999732533251666407310113907132505800281711496546706149921069152 : Int) * (174313348541136214252344646893239904996411677862360759572513490937533609572764652372242061504321424385 : Int) = (19876998107771041825093392986749336569988917097500191211995817389888864833550890283835367093097568 : Int) * 4612830313567682916285601 * 37788805720520366953712750465308494096244393945603475777895814671590770668385 := rfl
  have hBridge23 : ((q11EdgeS000G026082F01LogY ^ 2) * q11EdgeS000G026082F01LogH2) = N3.frac (19876998107771041825093392986749336569988917097500191211995817389888864833550890283835367093097568) (174313348541136214252344646893239904996411677862360759572513490937533609572764652372242061504321424385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (174313348541136214252344646893239904996411677862360759572513490937533609572764652372242061504321424385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (522940045623408642757033940679719714989235033587082278717540472812600828718293957116726184512964273155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 174313348541136214252344646893239904996411677862360759572513490937533609572764652372242061504321424385 + (19876998107771041825093392986749336569988917097500191211995817389888864833550890283835367093097568 : Int) * 3) * (522940045623408642757033940679719714989235033587082278717540472812600828718293957116726184512964273155 : Int) = (174372979535459527377819927072200153006121644613653260146149478389703276167265305043093567605600717089 : Int) * 3 * 174313348541136214252344646893239904996411677862360759572513490937533609572764652372242061504321424385 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G026082F01LogY ^ 2) * q11EdgeS000G026082F01LogH2)) = N3.frac (174372979535459527377819927072200153006121644613653260146149478389703276167265305043093567605600717089) (522940045623408642757033940679719714989235033587082278717540472812600828718293957116726184512964273155) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (522940045623408642757033940679719714989235033587082278717540472812600828718293957116726184512964273155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (522940045623408642757033940679719714989235033587082278717540472812600828718293957116726184512964273155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (174372979535459527377819927072200153006121644613653260146149478389703276167265305043093567605600717089 : Int) * 522940045623408642757033940679719714989235033587082278717540472812600828718293957116726184512964273155 = (174372979535459527377819927072200153006121644613653260146149478389703276167265305043093567605600717089 : Int) * 522940045623408642757033940679719714989235033587082278717540472812600828718293957116726184512964273155 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G026082F01LogY ^ 2) * q11EdgeS000G026082F01LogH2)) = q11EdgeS000G026082F01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G026082F01LogY ^ 2) 1 4 q11EdgeS000G026082F01LogH2 q11EdgeS000G026082F01LogH1 q11EdgeS000G026082F01LogH2_exact hBridge32
theorem q11EdgeS000G026082F01LogH0_exact : hsum (q11EdgeS000G026082F01LogY ^ 2) 0 6 = q11EdgeS000G026082F01LogH0 := by
  have hBridge1 : q11EdgeS000G026082F01LogY = N3.frac (-51273197103) (2147750058449) := rfl
  have hInt2 : (2147750058449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2147750058449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4612830313567682916285601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-51273197103 : Int) * (-51273197103 : Int) * (4612830313567682916285601 : Int) = (2628940741163087592609 : Int) * 2147750058449 * 2147750058449 := rfl
  have hBridge6 : (q11EdgeS000G026082F01LogY * q11EdgeS000G026082F01LogY) = N3.frac (2628940741163087592609) (4612830313567682916285601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G026082F01LogY ^ 2) = (q11EdgeS000G026082F01LogY * q11EdgeS000G026082F01LogY) := pow_two q11EdgeS000G026082F01LogY
  have hBridge8 : (q11EdgeS000G026082F01LogY ^ 2) = N3.frac (2628940741163087592609) (4612830313567682916285601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G026082F01LogH0 = N3.frac (804230703620061755570994854636924573930394310618174089794668104358741454286166825155851143223257391880546892852940786151245452) (804077898210042166612618637229087121460716597323970914430032926845373290972983846533108629548736095313254620308846009785780385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G026082F01LogH1 = N3.frac (174372979535459527377819927072200153006121644613653260146149478389703276167265305043093567605600717089) (522940045623408642757033940679719714989235033587082278717540472812600828718293957116726184512964273155) := rfl
  have hInt19 : (4612830313567682916285601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (522940045623408642757033940679719714989235033587082278717540472812600828718293957116726184512964273155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (804077898210042166612618637229087121460716597323970914430032926845373290972983846533108629548736095313254620308846009785780385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2628940741163087592609 : Int) * (174372979535459527377819927072200153006121644613653260146149478389703276167265305043093567605600717089 : Int) * (804077898210042166612618637229087121460716597323970914430032926845373290972983846533108629548736095313254620308846009785780385 : Int) = (152805410019588958376217407837452469677713294203175364635177513368163313182978622742513674521296567292272544094776365465067 : Int) * 4612830313567682916285601 * 522940045623408642757033940679719714989235033587082278717540472812600828718293957116726184512964273155 := rfl
  have hBridge23 : ((q11EdgeS000G026082F01LogY ^ 2) * q11EdgeS000G026082F01LogH1) = N3.frac (152805410019588958376217407837452469677713294203175364635177513368163313182978622742513674521296567292272544094776365465067) (804077898210042166612618637229087121460716597323970914430032926845373290972983846533108629548736095313254620308846009785780385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (804077898210042166612618637229087121460716597323970914430032926845373290972983846533108629548736095313254620308846009785780385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (804077898210042166612618637229087121460716597323970914430032926845373290972983846533108629548736095313254620308846009785780385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 804077898210042166612618637229087121460716597323970914430032926845373290972983846533108629548736095313254620308846009785780385 + (152805410019588958376217407837452469677713294203175364635177513368163313182978622742513674521296567292272544094776365465067 : Int) * 1) * (804077898210042166612618637229087121460716597323970914430032926845373290972983846533108629548736095313254620308846009785780385 : Int) = (804230703620061755570994854636924573930394310618174089794668104358741454286166825155851143223257391880546892852940786151245452 : Int) * 1 * 804077898210042166612618637229087121460716597323970914430032926845373290972983846533108629548736095313254620308846009785780385 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G026082F01LogY ^ 2) * q11EdgeS000G026082F01LogH1)) = N3.frac (804230703620061755570994854636924573930394310618174089794668104358741454286166825155851143223257391880546892852940786151245452) (804077898210042166612618637229087121460716597323970914430032926845373290972983846533108629548736095313254620308846009785780385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (804077898210042166612618637229087121460716597323970914430032926845373290972983846533108629548736095313254620308846009785780385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (804077898210042166612618637229087121460716597323970914430032926845373290972983846533108629548736095313254620308846009785780385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (804230703620061755570994854636924573930394310618174089794668104358741454286166825155851143223257391880546892852940786151245452 : Int) * 804077898210042166612618637229087121460716597323970914430032926845373290972983846533108629548736095313254620308846009785780385 = (804230703620061755570994854636924573930394310618174089794668104358741454286166825155851143223257391880546892852940786151245452 : Int) * 804077898210042166612618637229087121460716597323970914430032926845373290972983846533108629548736095313254620308846009785780385 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G026082F01LogY ^ 2) * q11EdgeS000G026082F01LogH1)) = q11EdgeS000G026082F01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G026082F01LogY ^ 2) 0 5 q11EdgeS000G026082F01LogH1 q11EdgeS000G026082F01LogH0 q11EdgeS000G026082F01LogH1_exact hBridge32
theorem q11EdgeS000G026082F01LogP0_exact : (q11EdgeS000G026082F01LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G026082F01LogP0 := by
  have hBridge1 : q11EdgeS000G026082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G026082F01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G026082F01LogP1_exact : (q11EdgeS000G026082F01LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G026082F01LogP1 := by
  have hBridge1 : q11EdgeS000G026082F01LogP1 = N3.frac (2628940741163087592609) (4612830313567682916285601) := rfl
  have hBridge2 : q11EdgeS000G026082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G026082F01LogY = N3.frac (-51273197103) (2147750058449) := rfl
  have hInt4 : (2147750058449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2147750058449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4612830313567682916285601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-51273197103 : Int) * (-51273197103 : Int) * (4612830313567682916285601 : Int) = (2628940741163087592609 : Int) * 2147750058449 * 2147750058449 := rfl
  have hBridge8 : (q11EdgeS000G026082F01LogY * q11EdgeS000G026082F01LogY) = N3.frac (2628940741163087592609) (4612830313567682916285601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G026082F01LogY ^ 2) = (q11EdgeS000G026082F01LogY * q11EdgeS000G026082F01LogY) := pow_two q11EdgeS000G026082F01LogY
  have hBridge10 : (q11EdgeS000G026082F01LogY ^ 2) = N3.frac (2628940741163087592609) (4612830313567682916285601) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4612830313567682916285601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4612830313567682916285601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (2628940741163087592609 : Int) * (4612830313567682916285601 : Int) = (2628940741163087592609 : Int) * 1 * 4612830313567682916285601 := rfl
  have hBridge15 : (q11EdgeS000G026082F01LogP0 * (q11EdgeS000G026082F01LogY ^ 2)) = N3.frac (2628940741163087592609) (4612830313567682916285601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4612830313567682916285601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4612830313567682916285601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2628940741163087592609 : Int) * 4612830313567682916285601 = (2628940741163087592609 : Int) * 4612830313567682916285601 := rfl
  have hBridge19 : (q11EdgeS000G026082F01LogP0 * (q11EdgeS000G026082F01LogY ^ 2)) = q11EdgeS000G026082F01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G026082F01LogY ^ 2) 0 q11EdgeS000G026082F01LogP0 q11EdgeS000G026082F01LogP1 q11EdgeS000G026082F01LogP0_exact hBridge19
theorem q11EdgeS000G026082F01LogP2_exact : (q11EdgeS000G026082F01LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G026082F01LogP2 := by
  have hBridge1 : q11EdgeS000G026082F01LogP2 = N3.frac (6911329420547124314149418729400999151426881) (21278203501768927898151187209888750673066599931201) := rfl
  have hBridge2 : q11EdgeS000G026082F01LogP1 = N3.frac (2628940741163087592609) (4612830313567682916285601) := rfl
  have hBridge3 : q11EdgeS000G026082F01LogY = N3.frac (-51273197103) (2147750058449) := rfl
  have hInt4 : (2147750058449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2147750058449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4612830313567682916285601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-51273197103 : Int) * (-51273197103 : Int) * (4612830313567682916285601 : Int) = (2628940741163087592609 : Int) * 2147750058449 * 2147750058449 := rfl
  have hBridge8 : (q11EdgeS000G026082F01LogY * q11EdgeS000G026082F01LogY) = N3.frac (2628940741163087592609) (4612830313567682916285601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G026082F01LogY ^ 2) = (q11EdgeS000G026082F01LogY * q11EdgeS000G026082F01LogY) := pow_two q11EdgeS000G026082F01LogY
  have hBridge10 : (q11EdgeS000G026082F01LogY ^ 2) = N3.frac (2628940741163087592609) (4612830313567682916285601) := hBridge9.trans hBridge8
  have hInt11 : (4612830313567682916285601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4612830313567682916285601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (21278203501768927898151187209888750673066599931201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2628940741163087592609 : Int) * (2628940741163087592609 : Int) * (21278203501768927898151187209888750673066599931201 : Int) = (6911329420547124314149418729400999151426881 : Int) * 4612830313567682916285601 * 4612830313567682916285601 := rfl
  have hBridge15 : (q11EdgeS000G026082F01LogP1 * (q11EdgeS000G026082F01LogY ^ 2)) = N3.frac (6911329420547124314149418729400999151426881) (21278203501768927898151187209888750673066599931201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (21278203501768927898151187209888750673066599931201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (21278203501768927898151187209888750673066599931201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6911329420547124314149418729400999151426881 : Int) * 21278203501768927898151187209888750673066599931201 = (6911329420547124314149418729400999151426881 : Int) * 21278203501768927898151187209888750673066599931201 := rfl
  have hBridge19 : (q11EdgeS000G026082F01LogP1 * (q11EdgeS000G026082F01LogY ^ 2)) = q11EdgeS000G026082F01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G026082F01LogY ^ 2) 1 q11EdgeS000G026082F01LogP1 q11EdgeS000G026082F01LogP2 q11EdgeS000G026082F01LogP1_exact hBridge19
theorem q11EdgeS000G026082F01LogP3_exact : (q11EdgeS000G026082F01LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G026082F01LogP3 := by
  have hBridge1 : q11EdgeS000G026082F01LogP3 = N3.frac (18169475489275409696783875103223220131387260303664282869579522529) (98152742131221732347305845364437647003232192066502534488041077069066936801) := rfl
  have hBridge2 : q11EdgeS000G026082F01LogP2 = N3.frac (6911329420547124314149418729400999151426881) (21278203501768927898151187209888750673066599931201) := rfl
  have hBridge3 : q11EdgeS000G026082F01LogY = N3.frac (-51273197103) (2147750058449) := rfl
  have hInt4 : (2147750058449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2147750058449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4612830313567682916285601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-51273197103 : Int) * (-51273197103 : Int) * (4612830313567682916285601 : Int) = (2628940741163087592609 : Int) * 2147750058449 * 2147750058449 := rfl
  have hBridge8 : (q11EdgeS000G026082F01LogY * q11EdgeS000G026082F01LogY) = N3.frac (2628940741163087592609) (4612830313567682916285601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G026082F01LogY ^ 2) = (q11EdgeS000G026082F01LogY * q11EdgeS000G026082F01LogY) := pow_two q11EdgeS000G026082F01LogY
  have hBridge10 : (q11EdgeS000G026082F01LogY ^ 2) = N3.frac (2628940741163087592609) (4612830313567682916285601) := hBridge9.trans hBridge8
  have hInt11 : (21278203501768927898151187209888750673066599931201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4612830313567682916285601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (98152742131221732347305845364437647003232192066502534488041077069066936801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6911329420547124314149418729400999151426881 : Int) * (2628940741163087592609 : Int) * (98152742131221732347305845364437647003232192066502534488041077069066936801 : Int) = (18169475489275409696783875103223220131387260303664282869579522529 : Int) * 21278203501768927898151187209888750673066599931201 * 4612830313567682916285601 := rfl
  have hBridge15 : (q11EdgeS000G026082F01LogP2 * (q11EdgeS000G026082F01LogY ^ 2)) = N3.frac (18169475489275409696783875103223220131387260303664282869579522529) (98152742131221732347305845364437647003232192066502534488041077069066936801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (98152742131221732347305845364437647003232192066502534488041077069066936801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (98152742131221732347305845364437647003232192066502534488041077069066936801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (18169475489275409696783875103223220131387260303664282869579522529 : Int) * 98152742131221732347305845364437647003232192066502534488041077069066936801 = (18169475489275409696783875103223220131387260303664282869579522529 : Int) * 98152742131221732347305845364437647003232192066502534488041077069066936801 := rfl
  have hBridge19 : (q11EdgeS000G026082F01LogP2 * (q11EdgeS000G026082F01LogY ^ 2)) = q11EdgeS000G026082F01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G026082F01LogY ^ 2) 2 q11EdgeS000G026082F01LogP2 q11EdgeS000G026082F01LogP3 q11EdgeS000G026082F01LogP2_exact hBridge19
theorem q11EdgeS000G026082F01LogP4_exact : (q11EdgeS000G026082F01LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G026082F01LogP4 := by
  have hBridge1 : q11EdgeS000G026082F01LogP4 = N3.frac (47766474359320249137855744895949760660970147808251877784802634510353576638338289388161) (452761944262691465590505576346077675315355007434703271616918158279308076812375720447381977933302401) := rfl
  have hBridge2 : q11EdgeS000G026082F01LogP3 = N3.frac (18169475489275409696783875103223220131387260303664282869579522529) (98152742131221732347305845364437647003232192066502534488041077069066936801) := rfl
  have hBridge3 : q11EdgeS000G026082F01LogY = N3.frac (-51273197103) (2147750058449) := rfl
  have hInt4 : (2147750058449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2147750058449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4612830313567682916285601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-51273197103 : Int) * (-51273197103 : Int) * (4612830313567682916285601 : Int) = (2628940741163087592609 : Int) * 2147750058449 * 2147750058449 := rfl
  have hBridge8 : (q11EdgeS000G026082F01LogY * q11EdgeS000G026082F01LogY) = N3.frac (2628940741163087592609) (4612830313567682916285601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G026082F01LogY ^ 2) = (q11EdgeS000G026082F01LogY * q11EdgeS000G026082F01LogY) := pow_two q11EdgeS000G026082F01LogY
  have hBridge10 : (q11EdgeS000G026082F01LogY ^ 2) = N3.frac (2628940741163087592609) (4612830313567682916285601) := hBridge9.trans hBridge8
  have hInt11 : (98152742131221732347305845364437647003232192066502534488041077069066936801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4612830313567682916285601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (452761944262691465590505576346077675315355007434703271616918158279308076812375720447381977933302401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (18169475489275409696783875103223220131387260303664282869579522529 : Int) * (2628940741163087592609 : Int) * (452761944262691465590505576346077675315355007434703271616918158279308076812375720447381977933302401 : Int) = (47766474359320249137855744895949760660970147808251877784802634510353576638338289388161 : Int) * 98152742131221732347305845364437647003232192066502534488041077069066936801 * 4612830313567682916285601 := rfl
  have hBridge15 : (q11EdgeS000G026082F01LogP3 * (q11EdgeS000G026082F01LogY ^ 2)) = N3.frac (47766474359320249137855744895949760660970147808251877784802634510353576638338289388161) (452761944262691465590505576346077675315355007434703271616918158279308076812375720447381977933302401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (452761944262691465590505576346077675315355007434703271616918158279308076812375720447381977933302401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (452761944262691465590505576346077675315355007434703271616918158279308076812375720447381977933302401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (47766474359320249137855744895949760660970147808251877784802634510353576638338289388161 : Int) * 452761944262691465590505576346077675315355007434703271616918158279308076812375720447381977933302401 = (47766474359320249137855744895949760660970147808251877784802634510353576638338289388161 : Int) * 452761944262691465590505576346077675315355007434703271616918158279308076812375720447381977933302401 := rfl
  have hBridge19 : (q11EdgeS000G026082F01LogP3 * (q11EdgeS000G026082F01LogY ^ 2)) = q11EdgeS000G026082F01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G026082F01LogY ^ 2) 3 q11EdgeS000G026082F01LogP3 q11EdgeS000G026082F01LogP4 q11EdgeS000G026082F01LogP3_exact hBridge19
theorem q11EdgeS000G026082F01LogP5_exact : (q11EdgeS000G026082F01LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G026082F01LogP5 := by
  have hBridge1 : q11EdgeS000G026082F01LogP5 = N3.frac (125575230504938995335460158211424132894224395818712571530683173001028253368087819812123790637763349035702049) (2088514021324784848344463992802823692105757395646677699818267342455515041488269731254827609217496351462999013789210415028001) := rfl
  have hBridge2 : q11EdgeS000G026082F01LogP4 = N3.frac (47766474359320249137855744895949760660970147808251877784802634510353576638338289388161) (452761944262691465590505576346077675315355007434703271616918158279308076812375720447381977933302401) := rfl
  have hBridge3 : q11EdgeS000G026082F01LogY = N3.frac (-51273197103) (2147750058449) := rfl
  have hInt4 : (2147750058449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2147750058449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4612830313567682916285601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-51273197103 : Int) * (-51273197103 : Int) * (4612830313567682916285601 : Int) = (2628940741163087592609 : Int) * 2147750058449 * 2147750058449 := rfl
  have hBridge8 : (q11EdgeS000G026082F01LogY * q11EdgeS000G026082F01LogY) = N3.frac (2628940741163087592609) (4612830313567682916285601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G026082F01LogY ^ 2) = (q11EdgeS000G026082F01LogY * q11EdgeS000G026082F01LogY) := pow_two q11EdgeS000G026082F01LogY
  have hBridge10 : (q11EdgeS000G026082F01LogY ^ 2) = N3.frac (2628940741163087592609) (4612830313567682916285601) := hBridge9.trans hBridge8
  have hInt11 : (452761944262691465590505576346077675315355007434703271616918158279308076812375720447381977933302401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4612830313567682916285601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2088514021324784848344463992802823692105757395646677699818267342455515041488269731254827609217496351462999013789210415028001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (47766474359320249137855744895949760660970147808251877784802634510353576638338289388161 : Int) * (2628940741163087592609 : Int) * (2088514021324784848344463992802823692105757395646677699818267342455515041488269731254827609217496351462999013789210415028001 : Int) = (125575230504938995335460158211424132894224395818712571530683173001028253368087819812123790637763349035702049 : Int) * 452761944262691465590505576346077675315355007434703271616918158279308076812375720447381977933302401 * 4612830313567682916285601 := rfl
  have hBridge15 : (q11EdgeS000G026082F01LogP4 * (q11EdgeS000G026082F01LogY ^ 2)) = N3.frac (125575230504938995335460158211424132894224395818712571530683173001028253368087819812123790637763349035702049) (2088514021324784848344463992802823692105757395646677699818267342455515041488269731254827609217496351462999013789210415028001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2088514021324784848344463992802823692105757395646677699818267342455515041488269731254827609217496351462999013789210415028001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2088514021324784848344463992802823692105757395646677699818267342455515041488269731254827609217496351462999013789210415028001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (125575230504938995335460158211424132894224395818712571530683173001028253368087819812123790637763349035702049 : Int) * 2088514021324784848344463992802823692105757395646677699818267342455515041488269731254827609217496351462999013789210415028001 = (125575230504938995335460158211424132894224395818712571530683173001028253368087819812123790637763349035702049 : Int) * 2088514021324784848344463992802823692105757395646677699818267342455515041488269731254827609217496351462999013789210415028001 := rfl
  have hBridge19 : (q11EdgeS000G026082F01LogP4 * (q11EdgeS000G026082F01LogY ^ 2)) = q11EdgeS000G026082F01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G026082F01LogY ^ 2) 4 q11EdgeS000G026082F01LogP4 q11EdgeS000G026082F01LogP5 q11EdgeS000G026082F01LogP4_exact hBridge19
theorem q11EdgeS000G026082F01LogP6_exact : (q11EdgeS000G026082F01LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G026082F01LogP6 := by
  have hBridge1 : q11EdgeS000G026082F01LogP6 = N3.frac (330129839555379888591370932137985872170160182839087873820201083950217239033279702493352737421825085083168537511764357763618555841) (9633960787878109696975473110523061928303353743839890919501186308715845110183057600559191815585153579789430575733977116503640915672191113073328113601) := rfl
  have hBridge2 : q11EdgeS000G026082F01LogP5 = N3.frac (125575230504938995335460158211424132894224395818712571530683173001028253368087819812123790637763349035702049) (2088514021324784848344463992802823692105757395646677699818267342455515041488269731254827609217496351462999013789210415028001) := rfl
  have hBridge3 : q11EdgeS000G026082F01LogY = N3.frac (-51273197103) (2147750058449) := rfl
  have hInt4 : (2147750058449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2147750058449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4612830313567682916285601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-51273197103 : Int) * (-51273197103 : Int) * (4612830313567682916285601 : Int) = (2628940741163087592609 : Int) * 2147750058449 * 2147750058449 := rfl
  have hBridge8 : (q11EdgeS000G026082F01LogY * q11EdgeS000G026082F01LogY) = N3.frac (2628940741163087592609) (4612830313567682916285601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G026082F01LogY ^ 2) = (q11EdgeS000G026082F01LogY * q11EdgeS000G026082F01LogY) := pow_two q11EdgeS000G026082F01LogY
  have hBridge10 : (q11EdgeS000G026082F01LogY ^ 2) = N3.frac (2628940741163087592609) (4612830313567682916285601) := hBridge9.trans hBridge8
  have hInt11 : (2088514021324784848344463992802823692105757395646677699818267342455515041488269731254827609217496351462999013789210415028001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4612830313567682916285601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (9633960787878109696975473110523061928303353743839890919501186308715845110183057600559191815585153579789430575733977116503640915672191113073328113601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (125575230504938995335460158211424132894224395818712571530683173001028253368087819812123790637763349035702049 : Int) * (2628940741163087592609 : Int) * (9633960787878109696975473110523061928303353743839890919501186308715845110183057600559191815585153579789430575733977116503640915672191113073328113601 : Int) = (330129839555379888591370932137985872170160182839087873820201083950217239033279702493352737421825085083168537511764357763618555841 : Int) * 2088514021324784848344463992802823692105757395646677699818267342455515041488269731254827609217496351462999013789210415028001 * 4612830313567682916285601 := rfl
  have hBridge15 : (q11EdgeS000G026082F01LogP5 * (q11EdgeS000G026082F01LogY ^ 2)) = N3.frac (330129839555379888591370932137985872170160182839087873820201083950217239033279702493352737421825085083168537511764357763618555841) (9633960787878109696975473110523061928303353743839890919501186308715845110183057600559191815585153579789430575733977116503640915672191113073328113601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (9633960787878109696975473110523061928303353743839890919501186308715845110183057600559191815585153579789430575733977116503640915672191113073328113601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (9633960787878109696975473110523061928303353743839890919501186308715845110183057600559191815585153579789430575733977116503640915672191113073328113601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (330129839555379888591370932137985872170160182839087873820201083950217239033279702493352737421825085083168537511764357763618555841 : Int) * 9633960787878109696975473110523061928303353743839890919501186308715845110183057600559191815585153579789430575733977116503640915672191113073328113601 = (330129839555379888591370932137985872170160182839087873820201083950217239033279702493352737421825085083168537511764357763618555841 : Int) * 9633960787878109696975473110523061928303353743839890919501186308715845110183057600559191815585153579789430575733977116503640915672191113073328113601 := rfl
  have hBridge19 : (q11EdgeS000G026082F01LogP5 * (q11EdgeS000G026082F01LogY ^ 2)) = q11EdgeS000G026082F01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G026082F01LogY ^ 2) 5 q11EdgeS000G026082F01LogP5 q11EdgeS000G026082F01LogP6 q11EdgeS000G026082F01LogP5_exact hBridge19
def q11EdgeS000G026082F01LogPositive : QI := ⟨((2995986321487 : Rat) / 1099511627776), ((2995986321489 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G026082F01LogPositive_exact : logPos q11EdgeS000G026082F01LogArgument q11EdgeS000G026082F01LogK = q11EdgeS000G026082F01LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G026082F01LogArgument q11EdgeS000G026082F01LogK q11EdgeS000G026082F01LogDown q11EdgeS000G026082F01LogUp q11EdgeS000G026082F01LogY q11EdgeS000G026082F01LogH0 q11EdgeS000G026082F01LogP6 q11EdgeS000G026082F01LogPositive
    q11EdgeS000G026082F01LogDown_exact q11EdgeS000G026082F01LogUp_exact q11EdgeS000G026082F01LogY_exact q11EdgeS000G026082F01LogH0_exact q11EdgeS000G026082F01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G026082F01LogDown = N3.frac (1048238430673) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G026082F01LogUp = N3.frac (524119215337) (549755813888) := rfl
  have hBridge6 : q11EdgeS000G026082F01LogY = N3.frac (-51273197103) (2147750058449) := rfl
  have hBridge7 : q11EdgeS000G026082F01LogH0 = N3.frac (804230703620061755570994854636924573930394310618174089794668104358741454286166825155851143223257391880546892852940786151245452) (804077898210042166612618637229087121460716597323970914430032926845373290972983846533108629548736095313254620308846009785780385) := rfl
  have hBridge8 : q11EdgeS000G026082F01LogP6 = N3.frac (330129839555379888591370932137985872170160182839087873820201083950217239033279702493352737421825085083168537511764357763618555841) (9633960787878109696975473110523061928303353743839890919501186308715845110183057600559191815585153579789430575733977116503640915672191113073328113601) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1048238430673 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1048238430672 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G026082F01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2147750058449 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2147750058448 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-51273197103 : Int) * 1 < (0 : Int) * 2147750058449 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 51273197102 rfl
  have hBridge16 : q11EdgeS000G026082F01LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G026082F01LogY) = N3.frac (51273197103) (2147750058449) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-51273197103) (2147750058449))
  have hInt18 : (2147750058449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (804077898210042166612618637229087121460716597323970914430032926845373290972983846533108629548736095313254620308846009785780385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1726958352878167135821006274449718592520167234159982928455879196153145026872449540471416905126964237203118645732743319949150247852827722865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-51273197103 : Int) * (804230703620061755570994854636924573930394310618174089794668104358741454286166825155851143223257391880546892852940786151245452 : Int) * (1726958352878167135821006274449718592520167234159982928455879196153145026872449540471416905126964237203118645732743319949150247852827722865 : Int) = (-41235479382995802018423827491597867180877402890835445880009638513253124006631495792555694360213958987592992668683054921520580829328325556 : Int) * 2147750058449 * 804077898210042166612618637229087121460716597323970914430032926845373290972983846533108629548736095313254620308846009785780385 := rfl
  have hBridge22 : (q11EdgeS000G026082F01LogY * q11EdgeS000G026082F01LogH0) = N3.frac (-41235479382995802018423827491597867180877402890835445880009638513253124006631495792555694360213958987592992668683054921520580829328325556) (1726958352878167135821006274449718592520167234159982928455879196153145026872449540471416905126964237203118645732743319949150247852827722865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1726958352878167135821006274449718592520167234159982928455879196153145026872449540471416905126964237203118645732743319949150247852827722865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1726958352878167135821006274449718592520167234159982928455879196153145026872449540471416905126964237203118645732743319949150247852827722865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-41235479382995802018423827491597867180877402890835445880009638513253124006631495792555694360213958987592992668683054921520580829328325556 : Int) * (1726958352878167135821006274449718592520167234159982928455879196153145026872449540471416905126964237203118645732743319949150247852827722865 : Int) = (-82470958765991604036847654983195734361754805781670891760019277026506248013262991585111388720427917975185985337366109843041161658656651112 : Int) * 1 * 1726958352878167135821006274449718592520167234159982928455879196153145026872449540471416905126964237203118645732743319949150247852827722865 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G026082F01LogY * q11EdgeS000G026082F01LogH0)) = N3.frac (-82470958765991604036847654983195734361754805781670891760019277026506248013262991585111388720427917975185985337366109843041161658656651112) (1726958352878167135821006274449718592520167234159982928455879196153145026872449540471416905126964237203118645732743319949150247852827722865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2147750058449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (9633960787878109696975473110523061928303353743839890919501186308715845110183057600559191815585153579789430575733977116503640915672191113073328113601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (20691339845260584192366706051645334093475974650734848696056457248469294893528092806690537917007216030129391104145077073045923259156256343227138824009502661864849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (51273197103 : Int) * (330129839555379888591370932137985872170160182839087873820201083950217239033279702493352737421825085083168537511764357763618555841 : Int) * (20691339845260584192366706051645334093475974650734848696056457248469294893528092806690537917007216030129391104145077073045923259156256343227138824009502661864849 : Int) = (16926812333104758911787542828495786817209985409791070687120363760473738336621815362470875453133841641459045571608943096904222496143804928623 : Int) * 2147750058449 * 9633960787878109696975473110523061928303353743839890919501186308715845110183057600559191815585153579789430575733977116503640915672191113073328113601 := rfl
  have hBridge32 : ((-q11EdgeS000G026082F01LogY) * q11EdgeS000G026082F01LogP6) = N3.frac (16926812333104758911787542828495786817209985409791070687120363760473738336621815362470875453133841641459045571608943096904222496143804928623) (20691339845260584192366706051645334093475974650734848696056457248469294893528092806690537917007216030129391104145077073045923259156256343227138824009502661864849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2147750058449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2147750058449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4612830313567682916285601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-51273197103 : Int) * (-51273197103 : Int) * (4612830313567682916285601 : Int) = (2628940741163087592609 : Int) * 2147750058449 * 2147750058449 := rfl
  have hBridge37 : (q11EdgeS000G026082F01LogY * q11EdgeS000G026082F01LogY) = N3.frac (2628940741163087592609) (4612830313567682916285601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G026082F01LogY ^ 2) = (q11EdgeS000G026082F01LogY * q11EdgeS000G026082F01LogY) := pow_two q11EdgeS000G026082F01LogY
  have hBridge39 : (q11EdgeS000G026082F01LogY ^ 2) = N3.frac (2628940741163087592609) (4612830313567682916285601) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4612830313567682916285601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4612830313567682916285601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4612830313567682916285601 - (2628940741163087592609 : Int) * 1) * (4612830313567682916285601 : Int) = (4610201372826519828692992 : Int) * 1 * 4612830313567682916285601 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G026082F01LogY ^ 2)) = N3.frac (4610201372826519828692992) (4612830313567682916285601) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (20691339845260584192366706051645334093475974650734848696056457248469294893528092806690537917007216030129391104145077073045923259156256343227138824009502661864849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4612830313567682916285601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (20679547452605588572436643641092152583850277679156957558547409501342261800914587183512541281537224550236233679607514866898418135588031980289706073132566900113408 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4610201372826519828692992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (16926812333104758911787542828495786817209985409791070687120363760473738336621815362470875453133841641459045571608943096904222496143804928623 : Int) * 4612830313567682916285601 * (20679547452605588572436643641092152583850277679156957558547409501342261800914587183512541281537224550236233679607514866898418135588031980289706073132566900113408 : Int) = (16926812333104758911787542828495786817209985409791070687120363760473738336621815362470875453133841641459045571608943096904222496143804928623 : Int) * 20691339845260584192366706051645334093475974650734848696056457248469294893528092806690537917007216030129391104145077073045923259156256343227138824009502661864849 * (4610201372826519828692992 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G026082F01LogY) * q11EdgeS000G026082F01LogP6) / ((1 : Rat) - (q11EdgeS000G026082F01LogY ^ 2))) = N3.frac (16926812333104758911787542828495786817209985409791070687120363760473738336621815362470875453133841641459045571608943096904222496143804928623) (20679547452605588572436643641092152583850277679156957558547409501342261800914587183512541281537224550236233679607514866898418135588031980289706073132566900113408) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (20679547452605588572436643641092152583850277679156957558547409501342261800914587183512541281537224550236233679607514866898418135588031980289706073132566900113408 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (10339773726302794286218321820546076291925138839578478779273704750671130900457293591756270640768612275118116839803757433449209067794015990144853036566283450056704 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (16926812333104758911787542828495786817209985409791070687120363760473738336621815362470875453133841641459045571608943096904222496143804928623 : Int) * (10339773726302794286218321820546076291925138839578478779273704750671130900457293591756270640768612275118116839803757433449209067794015990144853036566283450056704 : Int) = (16926812333104758911787542828495786817209985409791070687120363760473738336621815362470875453133841641459045571608943096904222496143804928623 : Int) * 1 * 20679547452605588572436643641092152583850277679156957558547409501342261800914587183512541281537224550236233679607514866898418135588031980289706073132566900113408 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G026082F01LogY) * q11EdgeS000G026082F01LogP6) / ((1 : Rat) - (q11EdgeS000G026082F01LogY ^ 2)))) = N3.frac (16926812333104758911787542828495786817209985409791070687120363760473738336621815362470875453133841641459045571608943096904222496143804928623) (10339773726302794286218321820546076291925138839578478779273704750671130900457293591756270640768612275118116839803757433449209067794015990144853036566283450056704) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge61 : (q11EdgeS000G026082F01LogK : Rat) = (4 : Rat) := by simp only [q11EdgeS000G026082F01LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS000G026082F01LogK : Rat) = N3.frac (4) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (4 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G026082F01LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((524119215337 : Int) * 1099511627776 - (1048238430673 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS000G026082F01LogUp - q11EdgeS000G026082F01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1048238430673 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1048238430673 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (1048238430673 : Int) = (1 : Int) * 1099511627776 * (1048238430673 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G026082F01LogUp - q11EdgeS000G026082F01LogDown) / q11EdgeS000G026082F01LogDown) = N3.frac (1) (1048238430673) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (1726958352878167135821006274449718592520167234159982928455879196153145026872449540471416905126964237203118645732743319949150247852827722865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (10339773726302794286218321820546076291925138839578478779273704750671130900457293591756270640768612275118116839803757433449209067794015990144853036566283450056704 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (568687554946653685742007700130034196055882636176816332860053761286912199525151147546594885242273675131496426189206658839706498728670879457966917011145589753118720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-82470958765991604036847654983195734361754805781670891760019277026506248013262991585111388720427917975185985337366109843041161658656651112 : Int) * 10339773726302794286218321820546076291925138839578478779273704750671130900457293591756270640768612275118116839803757433449209067794015990144853036566283450056704 - (16926812333104758911787542828495786817209985409791070687120363760473738336621815362470875453133841641459045571608943096904222496143804928623 : Int) * 1726958352878167135821006274449718592520167234159982928455879196153145026872449540471416905126964237203118645732743319949150247852827722865) * (568687554946653685742007700130034196055882636176816332860053761286912199525151147546594885242273675131496426189206658839706498728670879457966917011145589753118720 : Int) = (-27157694808663843042543116466438839927485954949808605978101233702709695295256540890862131779845697795429085714271842366508927046625934138676131976738054892746201 : Int) * 1726958352878167135821006274449718592520167234159982928455879196153145026872449540471416905126964237203118645732743319949150247852827722865 * 10339773726302794286218321820546076291925138839578478779273704750671130900457293591756270640768612275118116839803757433449209067794015990144853036566283450056704 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G026082F01LogY * q11EdgeS000G026082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS000G026082F01LogY) * q11EdgeS000G026082F01LogP6) / ((1 : Rat) - (q11EdgeS000G026082F01LogY ^ 2))))) = N3.frac (-27157694808663843042543116466438839927485954949808605978101233702709695295256540890862131779845697795429085714271842366508927046625934138676131976738054892746201) (568687554946653685742007700130034196055882636176816332860053761286912199525151147546594885242273675131496426189206658839706498728670879457966917011145589753118720) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (4 : Int) * (693147180559945309417 : Int) * (250000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G026082F01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (568687554946653685742007700130034196055882636176816332860053761286912199525151147546594885242273675131496426189206658839706498728670879457966917011145589753118720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (54234271521249168943596620572093410115803016297990449224477172974292011215701212649020660900332801354550974482460657009096765396945083566471759511103209472000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-27157694808663843042543116466438839927485954949808605978101233702709695295256540890862131779845697795429085714271842366508927046625934138676131976738054892746201 : Int) * 250000000000000000000 + (693147180559945309417 : Int) * 568687554946653685742007700130034196055882636176816332860053761286912199525151147546594885242273675131496426189206658839706498728670879457966917011145589753118720) * (54234271521249168943596620572093410115803016297990449224477172974292011215701212649020660900332801354550974482460657009096765396945083566471759511103209472000000000000000000000 : Int) = (147779369975523384423921300032944148712897961419973798653574886430374529307440349368512508449483827094463403928626360300095529414959539545376585690549421300956750799238054775671 : Int) * 568687554946653685742007700130034196055882636176816332860053761286912199525151147546594885242273675131496426189206658839706498728670879457966917011145589753118720 * 250000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G026082F01LogY * q11EdgeS000G026082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS000G026082F01LogY) * q11EdgeS000G026082F01LogP6) / ((1 : Rat) - (q11EdgeS000G026082F01LogY ^ 2))))) + ((q11EdgeS000G026082F01LogK : Rat) * L2.lo)) = N3.frac (147779369975523384423921300032944148712897961419973798653574886430374529307440349368512508449483827094463403928626360300095529414959539545376585690549421300956750799238054775671) (54234271521249168943596620572093410115803016297990449224477172974292011215701212649020660900332801354550974482460657009096765396945083566471759511103209472000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (1726958352878167135821006274449718592520167234159982928455879196153145026872449540471416905126964237203118645732743319949150247852827722865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (10339773726302794286218321820546076291925138839578478779273704750671130900457293591756270640768612275118116839803757433449209067794015990144853036566283450056704 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (568687554946653685742007700130034196055882636176816332860053761286912199525151147546594885242273675131496426189206658839706498728670879457966917011145589753118720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-82470958765991604036847654983195734361754805781670891760019277026506248013262991585111388720427917975185985337366109843041161658656651112 : Int) * 10339773726302794286218321820546076291925138839578478779273704750671130900457293591756270640768612275118116839803757433449209067794015990144853036566283450056704 + (16926812333104758911787542828495786817209985409791070687120363760473738336621815362470875453133841641459045571608943096904222496143804928623 : Int) * 1726958352878167135821006274449718592520167234159982928455879196153145026872449540471416905126964237203118645732743319949150247852827722865) * (568687554946653685742007700130034196055882636176816332860053761286912199525151147546594885242273675131496426189206658839706498728670879457966917011145589753118720 : Int) = (-27157694808663843040681167109797316447189325238674069428208135307632677519673300877210020562817298105557289414427119785948432033748950398016667502162236350597671 : Int) * 1726958352878167135821006274449718592520167234159982928455879196153145026872449540471416905126964237203118645732743319949150247852827722865 * 10339773726302794286218321820546076291925138839578478779273704750671130900457293591756270640768612275118116839803757433449209067794015990144853036566283450056704 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G026082F01LogY * q11EdgeS000G026082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS000G026082F01LogY) * q11EdgeS000G026082F01LogP6) / ((1 : Rat) - (q11EdgeS000G026082F01LogY ^ 2))))) = N3.frac (-27157694808663843040681167109797316447189325238674069428208135307632677519673300877210020562817298105557289414427119785948432033748950398016667502162236350597671) (568687554946653685742007700130034196055882636176816332860053761286912199525151147546594885242273675131496426189206658839706498728670879457966917011145589753118720) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (568687554946653685742007700130034196055882636176816332860053761286912199525151147546594885242273675131496426189206658839706498728670879457966917011145589753118720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1048238430673 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (81241079278093383677429671447147742293697519453830904694293394469558885646450163935227840748896239304499489455600951262815214104095839922566702430163655679016960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-27157694808663843040681167109797316447189325238674069428208135307632677519673300877210020562817298105557289414427119785948432033748950398016667502162236350597671 : Int) * 1048238430673 + (1 : Int) * 568687554946653685742007700130034196055882636176816332860053761286912199525151147546594885242273675131496426189206658839706498728670879457966917011145589753118720) * (81241079278093383677429671447147742293697519453830904694293394469558885646450163935227840748896239304499489455600951262815214104095839922566702430163655679016960 : Int) = (-3879670686874475096028965368251945521557882401919684174081203714083570458518244660585989620950546635824213891514219595555357013638450850224231828535348231134433 : Int) * 568687554946653685742007700130034196055882636176816332860053761286912199525151147546594885242273675131496426189206658839706498728670879457966917011145589753118720 * 1048238430673 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G026082F01LogY * q11EdgeS000G026082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS000G026082F01LogY) * q11EdgeS000G026082F01LogP6) / ((1 : Rat) - (q11EdgeS000G026082F01LogY ^ 2))))) + ((q11EdgeS000G026082F01LogUp - q11EdgeS000G026082F01LogDown) / q11EdgeS000G026082F01LogDown)) = N3.frac (-3879670686874475096028965368251945521557882401919684174081203714083570458518244660585989620950546635824213891514219595555357013638450850224231828535348231134433) (81241079278093383677429671447147742293697519453830904694293394469558885646450163935227840748896239304499489455600951262815214104095839922566702430163655679016960) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (4 : Int) * (693147180559945309418 : Int) * (125000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G026082F01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (125000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (81241079278093383677429671447147742293697519453830904694293394469558885646450163935227840748896239304499489455600951262815214104095839922566702430163655679016960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (7747753074464166991942374367441915730829002328284349889211024710613144459385887521288665842904685907792996354637236715585252199563583366638822787300458496000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-3879670686874475096028965368251945521557882401919684174081203714083570458518244660585989620950546635824213891514219595555357013638450850224231828535348231134433 : Int) * 125000000000000000000 + (346573590279972654709 : Int) * 81241079278093383677429671447147742293697519453830904694293394469558885646450163935227840748896239304499489455600951262815214104095839922566702430163655679016960) * (7747753074464166991942374367441915730829002328284349889211024710613144459385887521288665842904685907792996354637236715585252199563583366638822787300458496000000000000000000000 : Int) = (21111338567939303273195431847462058378319137258202626535054148801871653854477129815050963998938315401470818524950225607715022389195574981223424125977118365333520302481828520687 : Int) * 81241079278093383677429671447147742293697519453830904694293394469558885646450163935227840748896239304499489455600951262815214104095839922566702430163655679016960 * 125000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G026082F01LogY * q11EdgeS000G026082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS000G026082F01LogY) * q11EdgeS000G026082F01LogP6) / ((1 : Rat) - (q11EdgeS000G026082F01LogY ^ 2))))) + ((q11EdgeS000G026082F01LogUp - q11EdgeS000G026082F01LogDown) / q11EdgeS000G026082F01LogDown)) + ((q11EdgeS000G026082F01LogK : Rat) * L2.hi)) = N3.frac (21111338567939303273195431847462058378319137258202626535054148801871653854477129815050963998938315401470818524950225607715022389195574981223424125977118365333520302481828520687) (7747753074464166991942374367441915730829002328284349889211024710613144459385887521288665842904685907792996354637236715585252199563583366638822787300458496000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (54234271521249168943596620572093410115803016297990449224477172974292011215701212649020660900332801354550974482460657009096765396945083566471759511103209472000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (2995986321487 : Int) * 54234271521249168943596620572093410115803016297990449224477172974292011215701212649020660900332801354550974482460657009096765396945083566471759511103209472000000000000000000000 ≤ (147779369975523384423921300032944148712897961419973798653574886430374529307440349368512508449483827094463403928626360300095529414959539545376585690549421300956750799238054775671 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24996467016471580789898117214699361351925114562183120525299307853933500570757181259237531312524864487255344375277737318921989052911322594533155172869132582222586921871732637696 rfl
  have hInt115 : (147779369975523384423921300032944148712897961419973798653574886430374529307440349368512508449483827094463403928626360300095529414959539545376585690549421300956750799238054775671 : Int) * 1099511627776 < ((2995986321487 : Int)+1) * 54234271521249168943596620572093410115803016297990449224477172974292011215701212649020660900332801354550974482460657009096765396945083566471759511103209472000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29237804504777588153698503357394048763877901735807328699177865120358510644944031389783129587807936867295630107182919690174776344033760971938604338234076889777413078128267362303 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G026082F01LogY * q11EdgeS000G026082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS000G026082F01LogY) * q11EdgeS000G026082F01LogP6) / ((1 : Rat) - (q11EdgeS000G026082F01LogY ^ 2))))) + ((q11EdgeS000G026082F01LogK : Rat) * L2.lo))) = N3.frac (2995986321487) 1099511627776 := root129_rdn_cert (2995986321487 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (7747753074464166991942374367441915730829002328284349889211024710613144459385887521288665842904685907792996354637236715585252199563583366638822787300458496000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((2995986321489 : Int)-1) * 7747753074464166991942374367441915730829002328284349889211024710613144459385887521288665842904685907792996354637236715585252199563583366638822787300458496000000000000000000000 < (21111338567939303273195431847462058378319137258202626535054148801871653854477129815050963998938315401470818524950225607715022389195574981223424125977118365333520302481828520687 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3949895020849782385392759035149591316722706939139612123077863073100057905394982799398684999699519832109489121828474639450233241158195478519809150826194870139169441465459802111 rfl
  have hInt119 : (21111338567939303273195431847462058378319137258202626535054148801871653854477129815050963998938315401470818524950225607715022389195574981223424125977118365333520302481828520687 : Int) * 1099511627776 ≤ (2995986321489 : Int) * 7747753074464166991942374367441915730829002328284349889211024710613144459385887521288665842904685907792996354637236715585252199563583366638822787300458496000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3797858053614384606549615332292324414106295389144737766133161637513086553990904721889980843205166075683507232808762076135018958405387888119013636474263625860830558534540197888 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G026082F01LogY * q11EdgeS000G026082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS000G026082F01LogY) * q11EdgeS000G026082F01LogP6) / ((1 : Rat) - (q11EdgeS000G026082F01LogY ^ 2))))) + ((q11EdgeS000G026082F01LogUp - q11EdgeS000G026082F01LogDown) / q11EdgeS000G026082F01LogDown)) + ((q11EdgeS000G026082F01LogK : Rat) * L2.hi))) = N3.frac (2995986321489) 1099511627776 := root129_rup_cert (2995986321489 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G026082F01LogPositive.lo = N3.frac (2995986321487) (1099511627776) := rfl
  have hBridge122 : q11EdgeS000G026082F01LogPositive.hi = N3.frac (2995986321489) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (2995986321487 : Int) * 1099511627776 = (2995986321487 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G026082F01LogY * q11EdgeS000G026082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS000G026082F01LogY) * q11EdgeS000G026082F01LogP6) / ((1 : Rat) - (q11EdgeS000G026082F01LogY ^ 2))))) + ((q11EdgeS000G026082F01LogK : Rat) * L2.lo))) = q11EdgeS000G026082F01LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (2995986321489 : Int) * 1099511627776 = (2995986321489 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G026082F01LogY * q11EdgeS000G026082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS000G026082F01LogY) * q11EdgeS000G026082F01LogP6) / ((1 : Rat) - (q11EdgeS000G026082F01LogY ^ 2))))) + ((q11EdgeS000G026082F01LogUp - q11EdgeS000G026082F01LogDown) / q11EdgeS000G026082F01LogDown)) + ((q11EdgeS000G026082F01LogK : Rat) * L2.hi))) = q11EdgeS000G026082F01LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G026082F01LogValue : QI := ⟨((2995986321487 : Rat) / 1099511627776), ((2995986321489 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G026082F01LogValue_exact : logI q11EdgeS000G026082F01LogArgument = q11EdgeS000G026082F01LogValue := by
  refine q11LogI082_exact q11EdgeS000G026082F01LogArgument q11EdgeS000G026082F01LogK q11EdgeS000G026082F01LogPositive q11EdgeS000G026082F01LogValue q11EdgeS000G026082F01LogK_exact q11EdgeS000G026082F01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G026082F01LogArgument = N3.frac (610659443524624094021593208086984541645161) (40033065183423689990269516606404025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (40033065183423689990269516606404025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40033065183423689990269516606404024999999 rfl
  have hInt7 : (0 : Int) * 40033065183423689990269516606404025000000 < (610659443524624094021593208086984541645161 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 610659443524624094021593208086984541645160 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G026082F01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G026082F01LogPositive.lo = N3.frac (2995986321487) (1099511627776) := rfl
  have hBridge10 : q11EdgeS000G026082F01LogPositive.hi = N3.frac (2995986321489) (1099511627776) := rfl
  have hBridge11 : q11EdgeS000G026082F01LogValue.lo = N3.frac (2995986321487) (1099511627776) := rfl
  have hBridge12 : q11EdgeS000G026082F01LogValue.hi = N3.frac (2995986321489) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2995986321487 : Int) * 1099511627776 = (2995986321487 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS000G026082F01LogPositive.lo = q11EdgeS000G026082F01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2995986321489 : Int) * 1099511627776 = (2995986321489 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS000G026082F01LogPositive.hi = q11EdgeS000G026082F01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G026082F01AtanMagnitude : Rat := ((781391555412474405869 : Rat) / 9310244610000000000)
def q11EdgeS000G026082F01AtanReduced : Rat := ((9310244610000000000 : Rat) / 781391555412474405869)
def q11EdgeS000G026082F01AtanRatio : Rat := ((9310244610000000000 : Rat) / 781391555412474405869)
def q11EdgeS000G026082F01AtanDown : Rat := ((3275157677 : Rat) / 274877906944)
def q11EdgeS000G026082F01AtanUp : Rat := ((13100630709 : Rat) / 1099511627776)
def q11EdgeS000G026082F01AtanIndex : Nat := 0
theorem q11EdgeS000G026082F01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G026082F01AtanArgument = q11EdgeS000G026082F01AtanMagnitude := by
  have hBridge1 : q11EdgeS000G026082F01AtanArgument = N3.frac (781391555412474405869) (9310244610000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (9310244610000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9310244609999999999 rfl
  have hInt5 : (0 : Int) * 9310244610000000000 ≤ (781391555412474405869 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 781391555412474405869 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G026082F01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G026082F01AtanMagnitude = N3.frac (781391555412474405869) (9310244610000000000) := rfl
  have hInt8 : (9310244610000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (9310244610000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (781391555412474405869 : Int) * 9310244610000000000 = (781391555412474405869 : Int) * 9310244610000000000 := rfl
  have hBridge11 : q11EdgeS000G026082F01AtanArgument = q11EdgeS000G026082F01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G026082F01AtanReduced_exact : q11AtanPArg082 q11EdgeS000G026082F01AtanMagnitude = q11EdgeS000G026082F01AtanReduced := by
  have hBridge1 : q11EdgeS000G026082F01AtanMagnitude = N3.frac (781391555412474405869) (9310244610000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (9310244610000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9310244609999999999 rfl
  have hInt5 : (1 : Int) * 9310244610000000000 < (781391555412474405869 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 772081310802474405868 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G026082F01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (9310244610000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (781391555412474405869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (781391555412474405869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 9310244610000000000 * (781391555412474405869 : Int) = (9310244610000000000 : Int) * 1 * (781391555412474405869 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G026082F01AtanMagnitude) = N3.frac (9310244610000000000) (781391555412474405869) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G026082F01AtanReduced = N3.frac (9310244610000000000) (781391555412474405869) := rfl
  have hInt14 : (781391555412474405869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (781391555412474405869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9310244610000000000 : Int) * 781391555412474405869 = (9310244610000000000 : Int) * 781391555412474405869 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G026082F01AtanMagnitude) = q11EdgeS000G026082F01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G026082F01AtanIndex_exact : atIdx q11EdgeS000G026082F01AtanReduced = q11EdgeS000G026082F01AtanIndex := by
  have hBridge1 : q11EdgeS000G026082F01AtanReduced = N3.frac (9310244610000000000) (781391555412474405869) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (781391555412474405869 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 781391555412474405868 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (9310244610000000000 : Int) * 8 < (1 : Int) * 781391555412474405869 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 706909598532474405868 rfl
  have hBridge13 : q11EdgeS000G026082F01AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G026082F01AtanIndex]
theorem q11EdgeS000G026082F01AtanRatio_exact : (q11EdgeS000G026082F01AtanReduced - (q11EdgeS000G026082F01AtanIndex : Rat) / 4) / (1 + q11EdgeS000G026082F01AtanReduced * ((q11EdgeS000G026082F01AtanIndex : Rat) / 4)) = q11EdgeS000G026082F01AtanRatio := by
  have hBridge1 : q11EdgeS000G026082F01AtanReduced = N3.frac (9310244610000000000) (781391555412474405869) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G026082F01AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G026082F01AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G026082F01AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G026082F01AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (781391555412474405869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (781391555412474405869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((9310244610000000000 : Int) * 1 - (0 : Int) * 781391555412474405869) * (781391555412474405869 : Int) = (9310244610000000000 : Int) * 781391555412474405869 * 1 := rfl
  have hBridge16 : (q11EdgeS000G026082F01AtanReduced - ((q11EdgeS000G026082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (9310244610000000000) (781391555412474405869) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (781391555412474405869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9310244610000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 781391555412474405869 * 1 := rfl
  have hBridge22 : (q11EdgeS000G026082F01AtanReduced * ((q11EdgeS000G026082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G026082F01AtanReduced * ((q11EdgeS000G026082F01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (781391555412474405869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (781391555412474405869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (9310244610000000000 : Int) * 1 * (781391555412474405869 : Int) = (9310244610000000000 : Int) * 781391555412474405869 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G026082F01AtanReduced - ((q11EdgeS000G026082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G026082F01AtanReduced * ((q11EdgeS000G026082F01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (9310244610000000000) (781391555412474405869) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G026082F01AtanRatio = N3.frac (9310244610000000000) (781391555412474405869) := rfl
  have hInt35 : (781391555412474405869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (781391555412474405869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (9310244610000000000 : Int) * 781391555412474405869 = (9310244610000000000 : Int) * 781391555412474405869 := rfl
  have hBridge38 : ((q11EdgeS000G026082F01AtanReduced - ((q11EdgeS000G026082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G026082F01AtanReduced * ((q11EdgeS000G026082F01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G026082F01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G026082F01AtanDown_exact : rdn q11EdgeS000G026082F01AtanRatio = q11EdgeS000G026082F01AtanDown := by
  have hBridge1 : q11EdgeS000G026082F01AtanRatio = N3.frac (9310244610000000000) (781391555412474405869) := rfl
  have hInt2 : 0 < (781391555412474405869 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (13100630708 : Int) * 781391555412474405869 ≤ (9310244610000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 325284479568523174748 rfl
  have hInt4 : (9310244610000000000 : Int) * 1099511627776 < ((13100630708 : Int)+1) * 781391555412474405869 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 456107075843951231120 rfl
  have hBridge5 : (rdn q11EdgeS000G026082F01AtanRatio) = N3.frac (13100630708) 1099511627776 := root129_rdn_cert (13100630708 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G026082F01AtanDown = N3.frac (3275157677) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (13100630708 : Int) * 274877906944 = (3275157677 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G026082F01AtanRatio) = q11EdgeS000G026082F01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G026082F01AtanUp_exact : rup q11EdgeS000G026082F01AtanRatio = q11EdgeS000G026082F01AtanUp := by
  have hBridge1 : q11EdgeS000G026082F01AtanRatio = N3.frac (9310244610000000000) (781391555412474405869) := rfl
  have hInt2 : 0 < (781391555412474405869 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((13100630709 : Int)-1) * 781391555412474405869 < (9310244610000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 325284479568523174747 rfl
  have hInt4 : (9310244610000000000 : Int) * 1099511627776 ≤ (13100630709 : Int) * 781391555412474405869 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 456107075843951231121 rfl
  have hBridge5 : (rup q11EdgeS000G026082F01AtanRatio) = N3.frac (13100630709) 1099511627776 := root129_rup_cert (13100630709 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G026082F01AtanUp = N3.frac (13100630709) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (13100630709 : Int) * 1099511627776 = (13100630709 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G026082F01AtanRatio) = q11EdgeS000G026082F01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G026082F01AtanH0 : Rat := ((775690291130448934230796894575763040509223403945247294263177856811496145848684831463607012827913573024283100641746663 : Rat) / (315 * 2 ^ 380))
def q11EdgeS000G026082F01AtanH1 : Rat := ((3421928966154986970427102130382136811774624065892261445951261943998291124286171155801353358513 : Rat) / (315 * 2 ^ 304))
def q11EdgeS000G026082F01AtanH2 : Rat := ((27172870817165159380368858286265619463455233770057996638901729445954423 : Rat) / (315 * 2 ^ 228))
def q11EdgeS000G026082F01AtanH3 : Rat := ((51375244212958477616165193753547729627261532909 : Rat) / (63 * 2 ^ 152))
def q11EdgeS000G026082F01AtanH4 : Rat := ((75549087369524968116685 : Rat) / (9 * 2 ^ 76))
def q11EdgeS000G026082F01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G026082F01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G026082F01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G026082F01AtanP1 : Rat := ((10726657809212036329 : Rat) / (1 * 2 ^ 76))
def q11EdgeS000G026082F01AtanP2 : Rat := ((115061187755929562769564045726815796241 : Rat) / (1 * 2 ^ 152))
def q11EdgeS000G026082F01AtanP3 : Rat := ((1234221988179354182398246891093415174639377654263153639289 : Rat) / (1 * 2 ^ 228))
def q11EdgeS000G026082F01AtanP4 : Rat := ((13239076927805275132743597016683675118347689623705386662500711355438829730081 : Rat) / (1 * 2 ^ 304))
def q11EdgeS000G026082F01AtanP5 : Rat := ((142011047914401349005158045099740987000716202305550742012119584494315110341690584492551436112649 : Rat) / (1 * 2 ^ 380))
def q11EdgeS000G026082F01AtanP6 : Rat := ((1523303916105397895143525694024012356036365457788128254757737229317256404658571863774883171701575933883045124425521 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS000G026082F01AtanH6_exact : hsum (-q11EdgeS000G026082F01AtanDown ^ 2) 6 0 = q11EdgeS000G026082F01AtanH6 := by
  have hBridge1 : q11EdgeS000G026082F01AtanDown = N3.frac (3275157677) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3275157677 : Int) * (3275157677 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (10726657809212036329 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G026082F01AtanDown * q11EdgeS000G026082F01AtanDown) = N3.frac (10726657809212036329) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G026082F01AtanDown ^ 2) = (q11EdgeS000G026082F01AtanDown * q11EdgeS000G026082F01AtanDown) := pow_two q11EdgeS000G026082F01AtanDown
  have hBridge8 : (q11EdgeS000G026082F01AtanDown ^ 2) = N3.frac (10726657809212036329) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G026082F01AtanDown ^ 2)) = N3.frac (-10726657809212036329) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10726657809212036329) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G026082F01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G026082F01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G026082F01AtanH5_exact : hsum (-q11EdgeS000G026082F01AtanDown ^ 2) 5 1 = q11EdgeS000G026082F01AtanH5 := by
  have hBridge1 : q11EdgeS000G026082F01AtanDown = N3.frac (3275157677) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3275157677 : Int) * (3275157677 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (10726657809212036329 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G026082F01AtanDown * q11EdgeS000G026082F01AtanDown) = N3.frac (10726657809212036329) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G026082F01AtanDown ^ 2) = (q11EdgeS000G026082F01AtanDown * q11EdgeS000G026082F01AtanDown) := pow_two q11EdgeS000G026082F01AtanDown
  have hBridge8 : (q11EdgeS000G026082F01AtanDown ^ 2) = N3.frac (10726657809212036329) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G026082F01AtanDown ^ 2)) = N3.frac (-10726657809212036329) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10726657809212036329) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G026082F01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G026082F01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-10726657809212036329 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G026082F01AtanDown ^ 2)) * q11EdgeS000G026082F01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G026082F01AtanDown ^ 2)) * q11EdgeS000G026082F01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G026082F01AtanDown ^ 2)) * q11EdgeS000G026082F01AtanH6)) = q11EdgeS000G026082F01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G026082F01AtanDown ^ 2) 5 0 q11EdgeS000G026082F01AtanH6 q11EdgeS000G026082F01AtanH5 q11EdgeS000G026082F01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_23918842bd3d936c : q11EdgeS000G026082F01AtanH4 = N3.frac (75549087369524968116685) (((9 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS000G026082F01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G026082F01AtanH4_exact : hsum (-q11EdgeS000G026082F01AtanDown ^ 2) 4 2 = q11EdgeS000G026082F01AtanH4 := by
  have hBridge1 : q11EdgeS000G026082F01AtanDown = N3.frac (3275157677) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3275157677 : Int) * (3275157677 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (10726657809212036329 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G026082F01AtanDown * q11EdgeS000G026082F01AtanDown) = N3.frac (10726657809212036329) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G026082F01AtanDown ^ 2) = (q11EdgeS000G026082F01AtanDown * q11EdgeS000G026082F01AtanDown) := pow_two q11EdgeS000G026082F01AtanDown
  have hBridge8 : (q11EdgeS000G026082F01AtanDown ^ 2) = N3.frac (10726657809212036329) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G026082F01AtanDown ^ 2)) = N3.frac (-10726657809212036329) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10726657809212036329) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G026082F01AtanH4 = N3.frac (75549087369524968116685) (((9 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_23918842bd3d936c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G026082F01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-10726657809212036329 : Int) * (1 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (-975150709928366939 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G026082F01AtanDown ^ 2)) * q11EdgeS000G026082F01AtanH5) = N3.frac (-975150709928366939) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((9 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 76 : Nat) : Int) + (-975150709928366939 : Int) * 9) * (((9 * 2 ^ 76 : Nat) : Int) : Int) = (75549087369524968116685 : Int) * 9 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G026082F01AtanDown ^ 2)) * q11EdgeS000G026082F01AtanH5)) = N3.frac (75549087369524968116685) (((9 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (75549087369524968116685 : Int) * ((9 * 2 ^ 76 : Nat) : Int) = (75549087369524968116685 : Int) * ((9 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G026082F01AtanDown ^ 2)) * q11EdgeS000G026082F01AtanH5)) = q11EdgeS000G026082F01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G026082F01AtanDown ^ 2) 4 1 q11EdgeS000G026082F01AtanH5 q11EdgeS000G026082F01AtanH4 q11EdgeS000G026082F01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_247179c3de4dc7e5 : q11EdgeS000G026082F01AtanH3 = N3.frac (51375244212958477616165193753547729627261532909) (((63 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS000G026082F01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G026082F01AtanH3_exact : hsum (-q11EdgeS000G026082F01AtanDown ^ 2) 3 3 = q11EdgeS000G026082F01AtanH3 := by
  have hBridge1 : q11EdgeS000G026082F01AtanDown = N3.frac (3275157677) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3275157677 : Int) * (3275157677 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (10726657809212036329 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G026082F01AtanDown * q11EdgeS000G026082F01AtanDown) = N3.frac (10726657809212036329) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G026082F01AtanDown ^ 2) = (q11EdgeS000G026082F01AtanDown * q11EdgeS000G026082F01AtanDown) := pow_two q11EdgeS000G026082F01AtanDown
  have hBridge8 : (q11EdgeS000G026082F01AtanDown ^ 2) = N3.frac (10726657809212036329) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G026082F01AtanDown ^ 2)) = N3.frac (-10726657809212036329) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10726657809212036329) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G026082F01AtanH3 = N3.frac (51375244212958477616165193753547729627261532909) (((63 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_247179c3de4dc7e5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G026082F01AtanH4 = N3.frac (75549087369524968116685) (((9 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_23918842bd3d936c
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((9 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt22 : (((9 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt23 : (-10726657809212036329 : Int) * (75549087369524968116685 : Int) * (((9 * 2 ^ 152 : Nat) : Int) : Int) = (-810389208011157419014449519156468931049365 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((9 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G026082F01AtanDown ^ 2)) * q11EdgeS000G026082F01AtanH4) = N3.frac (-810389208011157419014449519156468931049365) (((9 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((9 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt27 : (((63 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt28 : ((1 : Int) * ((9 * 2 ^ 152 : Nat) : Int) + (-810389208011157419014449519156468931049365 : Int) * 7) * (((63 * 2 ^ 152 : Nat) : Int) : Int) = (51375244212958477616165193753547729627261532909 : Int) * 7 * ((9 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G026082F01AtanDown ^ 2)) * q11EdgeS000G026082F01AtanH4)) = N3.frac (51375244212958477616165193753547729627261532909) (((63 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((63 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt31 : (((63 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt32 : (51375244212958477616165193753547729627261532909 : Int) * ((63 * 2 ^ 152 : Nat) : Int) = (51375244212958477616165193753547729627261532909 : Int) * ((63 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G026082F01AtanDown ^ 2)) * q11EdgeS000G026082F01AtanH4)) = q11EdgeS000G026082F01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G026082F01AtanDown ^ 2) 3 2 q11EdgeS000G026082F01AtanH4 q11EdgeS000G026082F01AtanH3 q11EdgeS000G026082F01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_02c621da3755ac97 : q11EdgeS000G026082F01AtanH2 = N3.frac (27172870817165159380368858286265619463455233770057996638901729445954423) (((315 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS000G026082F01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G026082F01AtanH2_exact : hsum (-q11EdgeS000G026082F01AtanDown ^ 2) 2 4 = q11EdgeS000G026082F01AtanH2 := by
  have hBridge1 : q11EdgeS000G026082F01AtanDown = N3.frac (3275157677) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3275157677 : Int) * (3275157677 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (10726657809212036329 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G026082F01AtanDown * q11EdgeS000G026082F01AtanDown) = N3.frac (10726657809212036329) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G026082F01AtanDown ^ 2) = (q11EdgeS000G026082F01AtanDown * q11EdgeS000G026082F01AtanDown) := pow_two q11EdgeS000G026082F01AtanDown
  have hBridge8 : (q11EdgeS000G026082F01AtanDown ^ 2) = N3.frac (10726657809212036329) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G026082F01AtanDown ^ 2)) = N3.frac (-10726657809212036329) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10726657809212036329) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G026082F01AtanH2 = N3.frac (27172870817165159380368858286265619463455233770057996638901729445954423) (((315 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_02c621da3755ac97
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G026082F01AtanH3 = N3.frac (51375244212958477616165193753547729627261532909) (((63 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_247179c3de4dc7e5
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((63 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt22 : (((63 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt23 : (-10726657809212036329 : Int) * (51375244212958477616165193753547729627261532909 : Int) * (((63 * 2 ^ 228 : Nat) : Int) : Int) = (-551084664537106531098584290033651114201561572580084410141937051061 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((63 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G026082F01AtanDown ^ 2)) * q11EdgeS000G026082F01AtanH3) = N3.frac (-551084664537106531098584290033651114201561572580084410141937051061) (((63 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((63 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt27 : (((315 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((63 * 2 ^ 228 : Nat) : Int) + (-551084664537106531098584290033651114201561572580084410141937051061 : Int) * 5) * (((315 * 2 ^ 228 : Nat) : Int) : Int) = (27172870817165159380368858286265619463455233770057996638901729445954423 : Int) * 5 * ((63 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G026082F01AtanDown ^ 2)) * q11EdgeS000G026082F01AtanH3)) = N3.frac (27172870817165159380368858286265619463455233770057996638901729445954423) (((315 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (27172870817165159380368858286265619463455233770057996638901729445954423 : Int) * ((315 * 2 ^ 228 : Nat) : Int) = (27172870817165159380368858286265619463455233770057996638901729445954423 : Int) * ((315 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G026082F01AtanDown ^ 2)) * q11EdgeS000G026082F01AtanH3)) = q11EdgeS000G026082F01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G026082F01AtanDown ^ 2) 2 3 q11EdgeS000G026082F01AtanH3 q11EdgeS000G026082F01AtanH2 q11EdgeS000G026082F01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_810c26c0f3025689 : q11EdgeS000G026082F01AtanH1 = N3.frac (3421928966154986970427102130382136811774624065892261445951261943998291124286171155801353358513) (((315 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS000G026082F01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G026082F01AtanH1_exact : hsum (-q11EdgeS000G026082F01AtanDown ^ 2) 1 5 = q11EdgeS000G026082F01AtanH1 := by
  have hBridge1 : q11EdgeS000G026082F01AtanDown = N3.frac (3275157677) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3275157677 : Int) * (3275157677 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (10726657809212036329 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G026082F01AtanDown * q11EdgeS000G026082F01AtanDown) = N3.frac (10726657809212036329) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G026082F01AtanDown ^ 2) = (q11EdgeS000G026082F01AtanDown * q11EdgeS000G026082F01AtanDown) := pow_two q11EdgeS000G026082F01AtanDown
  have hBridge8 : (q11EdgeS000G026082F01AtanDown ^ 2) = N3.frac (10726657809212036329) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G026082F01AtanDown ^ 2)) = N3.frac (-10726657809212036329) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10726657809212036329) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G026082F01AtanH1 = N3.frac (3421928966154986970427102130382136811774624065892261445951261943998291124286171155801353358513) (((315 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_810c26c0f3025689
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G026082F01AtanH2 = N3.frac (27172870817165159380368858286265619463455233770057996638901729445954423) (((315 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_02c621da3755ac97
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((315 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt22 : (((315 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt23 : (-10726657809212036329 : Int) * (27172870817165159380368858286265619463455233770057996638901729445954423 : Int) * (((315 * 2 ^ 304 : Nat) : Int) : Int) = (-291474086949654503886626145618498791842835466511455117454010917069459316234510586754233167 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((315 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G026082F01AtanDown ^ 2)) * q11EdgeS000G026082F01AtanH2) = N3.frac (-291474086949654503886626145618498791842835466511455117454010917069459316234510586754233167) (((315 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((315 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt27 : (((315 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((315 * 2 ^ 304 : Nat) : Int) + (-291474086949654503886626145618498791842835466511455117454010917069459316234510586754233167 : Int) * 3) * (((315 * 2 ^ 304 : Nat) : Int) : Int) = (3421928966154986970427102130382136811774624065892261445951261943998291124286171155801353358513 : Int) * 3 * ((315 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G026082F01AtanDown ^ 2)) * q11EdgeS000G026082F01AtanH2)) = N3.frac (3421928966154986970427102130382136811774624065892261445951261943998291124286171155801353358513) (((315 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (3421928966154986970427102130382136811774624065892261445951261943998291124286171155801353358513 : Int) * ((315 * 2 ^ 304 : Nat) : Int) = (3421928966154986970427102130382136811774624065892261445951261943998291124286171155801353358513 : Int) * ((315 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G026082F01AtanDown ^ 2)) * q11EdgeS000G026082F01AtanH2)) = q11EdgeS000G026082F01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G026082F01AtanDown ^ 2) 1 4 q11EdgeS000G026082F01AtanH2 q11EdgeS000G026082F01AtanH1 q11EdgeS000G026082F01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_61e5ee6e73ee3e05 : q11EdgeS000G026082F01AtanH0 = N3.frac (775690291130448934230796894575763040509223403945247294263177856811496145848684831463607012827913573024283100641746663) (((315 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS000G026082F01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G026082F01AtanH0_exact : hsum (-q11EdgeS000G026082F01AtanDown ^ 2) 0 6 = q11EdgeS000G026082F01AtanH0 := by
  have hBridge1 : q11EdgeS000G026082F01AtanDown = N3.frac (3275157677) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3275157677 : Int) * (3275157677 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (10726657809212036329 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G026082F01AtanDown * q11EdgeS000G026082F01AtanDown) = N3.frac (10726657809212036329) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G026082F01AtanDown ^ 2) = (q11EdgeS000G026082F01AtanDown * q11EdgeS000G026082F01AtanDown) := pow_two q11EdgeS000G026082F01AtanDown
  have hBridge8 : (q11EdgeS000G026082F01AtanDown ^ 2) = N3.frac (10726657809212036329) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G026082F01AtanDown ^ 2)) = N3.frac (-10726657809212036329) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10726657809212036329) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G026082F01AtanH0 = N3.frac (775690291130448934230796894575763040509223403945247294263177856811496145848684831463607012827913573024283100641746663) (((315 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_61e5ee6e73ee3e05
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G026082F01AtanH1 = N3.frac (3421928966154986970427102130382136811774624065892261445951261943998291124286171155801353358513) (((315 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_810c26c0f3025689
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((315 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt22 : (((315 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt23 : (-10726657809212036329 : Int) * (3421928966154986970427102130382136811774624065892261445951261943998291124286171155801353358513 : Int) * (((315 * 2 ^ 380 : Nat) : Int) : Int) = (-36705861067375260946707395814356278283962942041187012054169584591501527666502448611354065133203654097387917418777 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((315 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G026082F01AtanDown ^ 2)) * q11EdgeS000G026082F01AtanH1) = N3.frac (-36705861067375260946707395814356278283962942041187012054169584591501527666502448611354065133203654097387917418777) (((315 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((315 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt27 : (((315 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((315 * 2 ^ 380 : Nat) : Int) + (-36705861067375260946707395814356278283962942041187012054169584591501527666502448611354065133203654097387917418777 : Int) * 1) * (((315 * 2 ^ 380 : Nat) : Int) : Int) = (775690291130448934230796894575763040509223403945247294263177856811496145848684831463607012827913573024283100641746663 : Int) * 1 * ((315 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G026082F01AtanDown ^ 2)) * q11EdgeS000G026082F01AtanH1)) = N3.frac (775690291130448934230796894575763040509223403945247294263177856811496145848684831463607012827913573024283100641746663) (((315 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (775690291130448934230796894575763040509223403945247294263177856811496145848684831463607012827913573024283100641746663 : Int) * ((315 * 2 ^ 380 : Nat) : Int) = (775690291130448934230796894575763040509223403945247294263177856811496145848684831463607012827913573024283100641746663 : Int) * ((315 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G026082F01AtanDown ^ 2)) * q11EdgeS000G026082F01AtanH1)) = q11EdgeS000G026082F01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G026082F01AtanDown ^ 2) 0 5 q11EdgeS000G026082F01AtanH1 q11EdgeS000G026082F01AtanH0 q11EdgeS000G026082F01AtanH1_exact hBridge33
theorem q11EdgeS000G026082F01AtanP0_exact : (q11EdgeS000G026082F01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G026082F01AtanP0 := by
  have hBridge1 : q11EdgeS000G026082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G026082F01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_467b9888b193e28b : q11EdgeS000G026082F01AtanP1 = N3.frac (10726657809212036329) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS000G026082F01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G026082F01AtanP1_exact : (q11EdgeS000G026082F01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G026082F01AtanP1 := by
  have hBridge1 : q11EdgeS000G026082F01AtanP1 = N3.frac (10726657809212036329) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_467b9888b193e28b
  have hBridge2 : q11EdgeS000G026082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G026082F01AtanDown = N3.frac (3275157677) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3275157677 : Int) * (3275157677 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (10726657809212036329 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G026082F01AtanDown * q11EdgeS000G026082F01AtanDown) = N3.frac (10726657809212036329) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G026082F01AtanDown ^ 2) = (q11EdgeS000G026082F01AtanDown * q11EdgeS000G026082F01AtanDown) := pow_two q11EdgeS000G026082F01AtanDown
  have hBridge10 : (q11EdgeS000G026082F01AtanDown ^ 2) = N3.frac (10726657809212036329) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (10726657809212036329 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (10726657809212036329 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G026082F01AtanP0 * (q11EdgeS000G026082F01AtanDown ^ 2)) = N3.frac (10726657809212036329) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10726657809212036329 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (10726657809212036329 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G026082F01AtanP0 * (q11EdgeS000G026082F01AtanDown ^ 2)) = q11EdgeS000G026082F01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G026082F01AtanDown ^ 2) 0 q11EdgeS000G026082F01AtanP0 q11EdgeS000G026082F01AtanP1 q11EdgeS000G026082F01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_7d954be9c7d69d96 : q11EdgeS000G026082F01AtanP2 = N3.frac (115061187755929562769564045726815796241) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS000G026082F01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G026082F01AtanP2_exact : (q11EdgeS000G026082F01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G026082F01AtanP2 := by
  have hBridge1 : q11EdgeS000G026082F01AtanP2 = N3.frac (115061187755929562769564045726815796241) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_7d954be9c7d69d96
  have hBridge2 : q11EdgeS000G026082F01AtanP1 = N3.frac (10726657809212036329) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_467b9888b193e28b
  have hBridge3 : q11EdgeS000G026082F01AtanDown = N3.frac (3275157677) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3275157677 : Int) * (3275157677 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (10726657809212036329 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G026082F01AtanDown * q11EdgeS000G026082F01AtanDown) = N3.frac (10726657809212036329) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G026082F01AtanDown ^ 2) = (q11EdgeS000G026082F01AtanDown * q11EdgeS000G026082F01AtanDown) := pow_two q11EdgeS000G026082F01AtanDown
  have hBridge10 : (q11EdgeS000G026082F01AtanDown ^ 2) = N3.frac (10726657809212036329) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (10726657809212036329 : Int) * (10726657809212036329 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (115061187755929562769564045726815796241 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G026082F01AtanP1 * (q11EdgeS000G026082F01AtanDown ^ 2)) = N3.frac (115061187755929562769564045726815796241) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (115061187755929562769564045726815796241 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (115061187755929562769564045726815796241 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G026082F01AtanP1 * (q11EdgeS000G026082F01AtanDown ^ 2)) = q11EdgeS000G026082F01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G026082F01AtanDown ^ 2) 1 q11EdgeS000G026082F01AtanP1 q11EdgeS000G026082F01AtanP2 q11EdgeS000G026082F01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_8a2085e57cefced2 : q11EdgeS000G026082F01AtanP3 = N3.frac (1234221988179354182398246891093415174639377654263153639289) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS000G026082F01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G026082F01AtanP3_exact : (q11EdgeS000G026082F01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G026082F01AtanP3 := by
  have hBridge1 : q11EdgeS000G026082F01AtanP3 = N3.frac (1234221988179354182398246891093415174639377654263153639289) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_8a2085e57cefced2
  have hBridge2 : q11EdgeS000G026082F01AtanP2 = N3.frac (115061187755929562769564045726815796241) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_7d954be9c7d69d96
  have hBridge3 : q11EdgeS000G026082F01AtanDown = N3.frac (3275157677) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3275157677 : Int) * (3275157677 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (10726657809212036329 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G026082F01AtanDown * q11EdgeS000G026082F01AtanDown) = N3.frac (10726657809212036329) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G026082F01AtanDown ^ 2) = (q11EdgeS000G026082F01AtanDown * q11EdgeS000G026082F01AtanDown) := pow_two q11EdgeS000G026082F01AtanDown
  have hBridge10 : (q11EdgeS000G026082F01AtanDown ^ 2) = N3.frac (10726657809212036329) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (115061187755929562769564045726815796241 : Int) * (10726657809212036329 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (1234221988179354182398246891093415174639377654263153639289 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G026082F01AtanP2 * (q11EdgeS000G026082F01AtanDown ^ 2)) = N3.frac (1234221988179354182398246891093415174639377654263153639289) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1234221988179354182398246891093415174639377654263153639289 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (1234221988179354182398246891093415174639377654263153639289 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G026082F01AtanP2 * (q11EdgeS000G026082F01AtanDown ^ 2)) = q11EdgeS000G026082F01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G026082F01AtanDown ^ 2) 2 q11EdgeS000G026082F01AtanP2 q11EdgeS000G026082F01AtanP3 q11EdgeS000G026082F01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_780d413a91aaf3c5 : q11EdgeS000G026082F01AtanP4 = N3.frac (13239076927805275132743597016683675118347689623705386662500711355438829730081) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS000G026082F01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G026082F01AtanP4_exact : (q11EdgeS000G026082F01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G026082F01AtanP4 := by
  have hBridge1 : q11EdgeS000G026082F01AtanP4 = N3.frac (13239076927805275132743597016683675118347689623705386662500711355438829730081) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_780d413a91aaf3c5
  have hBridge2 : q11EdgeS000G026082F01AtanP3 = N3.frac (1234221988179354182398246891093415174639377654263153639289) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_8a2085e57cefced2
  have hBridge3 : q11EdgeS000G026082F01AtanDown = N3.frac (3275157677) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3275157677 : Int) * (3275157677 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (10726657809212036329 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G026082F01AtanDown * q11EdgeS000G026082F01AtanDown) = N3.frac (10726657809212036329) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G026082F01AtanDown ^ 2) = (q11EdgeS000G026082F01AtanDown * q11EdgeS000G026082F01AtanDown) := pow_two q11EdgeS000G026082F01AtanDown
  have hBridge10 : (q11EdgeS000G026082F01AtanDown ^ 2) = N3.frac (10726657809212036329) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1234221988179354182398246891093415174639377654263153639289 : Int) * (10726657809212036329 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (13239076927805275132743597016683675118347689623705386662500711355438829730081 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G026082F01AtanP3 * (q11EdgeS000G026082F01AtanDown ^ 2)) = N3.frac (13239076927805275132743597016683675118347689623705386662500711355438829730081) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (13239076927805275132743597016683675118347689623705386662500711355438829730081 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (13239076927805275132743597016683675118347689623705386662500711355438829730081 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G026082F01AtanP3 * (q11EdgeS000G026082F01AtanDown ^ 2)) = q11EdgeS000G026082F01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G026082F01AtanDown ^ 2) 3 q11EdgeS000G026082F01AtanP3 q11EdgeS000G026082F01AtanP4 q11EdgeS000G026082F01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_15e5e8beeae6f040 : q11EdgeS000G026082F01AtanP5 = N3.frac (142011047914401349005158045099740987000716202305550742012119584494315110341690584492551436112649) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS000G026082F01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G026082F01AtanP5_exact : (q11EdgeS000G026082F01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G026082F01AtanP5 := by
  have hBridge1 : q11EdgeS000G026082F01AtanP5 = N3.frac (142011047914401349005158045099740987000716202305550742012119584494315110341690584492551436112649) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_15e5e8beeae6f040
  have hBridge2 : q11EdgeS000G026082F01AtanP4 = N3.frac (13239076927805275132743597016683675118347689623705386662500711355438829730081) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_780d413a91aaf3c5
  have hBridge3 : q11EdgeS000G026082F01AtanDown = N3.frac (3275157677) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3275157677 : Int) * (3275157677 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (10726657809212036329 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G026082F01AtanDown * q11EdgeS000G026082F01AtanDown) = N3.frac (10726657809212036329) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G026082F01AtanDown ^ 2) = (q11EdgeS000G026082F01AtanDown * q11EdgeS000G026082F01AtanDown) := pow_two q11EdgeS000G026082F01AtanDown
  have hBridge10 : (q11EdgeS000G026082F01AtanDown ^ 2) = N3.frac (10726657809212036329) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (13239076927805275132743597016683675118347689623705386662500711355438829730081 : Int) * (10726657809212036329 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (142011047914401349005158045099740987000716202305550742012119584494315110341690584492551436112649 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G026082F01AtanP4 * (q11EdgeS000G026082F01AtanDown ^ 2)) = N3.frac (142011047914401349005158045099740987000716202305550742012119584494315110341690584492551436112649) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (142011047914401349005158045099740987000716202305550742012119584494315110341690584492551436112649 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (142011047914401349005158045099740987000716202305550742012119584494315110341690584492551436112649 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G026082F01AtanP4 * (q11EdgeS000G026082F01AtanDown ^ 2)) = q11EdgeS000G026082F01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G026082F01AtanDown ^ 2) 4 q11EdgeS000G026082F01AtanP4 q11EdgeS000G026082F01AtanP5 q11EdgeS000G026082F01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_dd2689a7a7db29f7 : q11EdgeS000G026082F01AtanP6 = N3.frac (1523303916105397895143525694024012356036365457788128254757737229317256404658571863774883171701575933883045124425521) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS000G026082F01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G026082F01AtanP6_exact : (q11EdgeS000G026082F01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G026082F01AtanP6 := by
  have hBridge1 : q11EdgeS000G026082F01AtanP6 = N3.frac (1523303916105397895143525694024012356036365457788128254757737229317256404658571863774883171701575933883045124425521) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_dd2689a7a7db29f7
  have hBridge2 : q11EdgeS000G026082F01AtanP5 = N3.frac (142011047914401349005158045099740987000716202305550742012119584494315110341690584492551436112649) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_15e5e8beeae6f040
  have hBridge3 : q11EdgeS000G026082F01AtanDown = N3.frac (3275157677) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3275157677 : Int) * (3275157677 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (10726657809212036329 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G026082F01AtanDown * q11EdgeS000G026082F01AtanDown) = N3.frac (10726657809212036329) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G026082F01AtanDown ^ 2) = (q11EdgeS000G026082F01AtanDown * q11EdgeS000G026082F01AtanDown) := pow_two q11EdgeS000G026082F01AtanDown
  have hBridge10 : (q11EdgeS000G026082F01AtanDown ^ 2) = N3.frac (10726657809212036329) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (142011047914401349005158045099740987000716202305550742012119584494315110341690584492551436112649 : Int) * (10726657809212036329 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (1523303916105397895143525694024012356036365457788128254757737229317256404658571863774883171701575933883045124425521 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G026082F01AtanP5 * (q11EdgeS000G026082F01AtanDown ^ 2)) = N3.frac (1523303916105397895143525694024012356036365457788128254757737229317256404658571863774883171701575933883045124425521) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1523303916105397895143525694024012356036365457788128254757737229317256404658571863774883171701575933883045124425521 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (1523303916105397895143525694024012356036365457788128254757737229317256404658571863774883171701575933883045124425521 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G026082F01AtanP5 * (q11EdgeS000G026082F01AtanDown ^ 2)) = q11EdgeS000G026082F01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G026082F01AtanDown ^ 2) 5 q11EdgeS000G026082F01AtanP5 q11EdgeS000G026082F01AtanP6 q11EdgeS000G026082F01AtanP5_exact hBridge19
def q11EdgeS000G026082F01AtanSeries : QI := ⟨((2495419656119546384523210429628556915846711739498604410681531966750776406638192107936529372909262235402350099533331974616368023288829536919483573573713 : Rat) / (4095 * 2 ^ 494)), ((2495419656310036277386606226611848298575450141806298725073631119665910117056300661726651601341313231785741458854792949490049162166435707103461163689903 : Rat) / (4095 * 2 ^ 494))⟩
def q11EdgeS000G026082F01AtanShifted : QI := ⟨((2495419656119546384523210429628556915846711739498604410681531966750776406638192107936529372909262235402350099533331974616368023288829536919483573573713 : Rat) / (4095 * 2 ^ 494)), ((2495419656310036277386606226611848298575450141806298725073631119665910117056300661726651601341313231785741458854792949490049162166435707103461163689903 : Rat) / (4095 * 2 ^ 494))⟩
def q11EdgeS000G026082F01AtanPositive : QI := ⟨((6227519142263659123953080055256302881433129615119577301535443472821099401046996248316507359787946099576343359539312576913326912154721948674326621959113471330156358733 : Rat) / (78105926513671875 * 2 ^ 494)), ((6227519142267292430340230343988236759283650022316527477524931267363203498959137731803498336747722076496403279533472034003698758635591774557741453447011452563385668531 : Rat) / (78105926513671875 * 2 ^ 494))⟩
def q11EdgeS000G026082F01AtanValue : QI := ⟨((1714008815365 : Rat) / 1099511627776), ((1714008815367 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_ccea0dd8ab015bea : q11EdgeS000G026082F01AtanSeries.lo = N3.frac (2495419656119546384523210429628556915846711739498604410681531966750776406638192107936529372909262235402350099533331974616368023288829536919483573573713) (((4095 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G026082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a497d3a923d5ce9f : q11EdgeS000G026082F01AtanSeries.hi = N3.frac (2495419656310036277386606226611848298575450141806298725073631119665910117056300661726651601341313231785741458854792949490049162166435707103461163689903) (((4095 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G026082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G026082F01AtanSeries_exact : atser q11EdgeS000G026082F01AtanRatio = q11EdgeS000G026082F01AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G026082F01AtanRatio q11EdgeS000G026082F01AtanDown q11EdgeS000G026082F01AtanUp q11EdgeS000G026082F01AtanH0 q11EdgeS000G026082F01AtanP6 q11EdgeS000G026082F01AtanSeries
    q11EdgeS000G026082F01AtanDown_exact q11EdgeS000G026082F01AtanUp_exact q11EdgeS000G026082F01AtanH0_exact q11EdgeS000G026082F01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G026082F01AtanDown = N3.frac (3275157677) (274877906944) := rfl
  have hBridge5 : q11EdgeS000G026082F01AtanUp = N3.frac (13100630709) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G026082F01AtanH0 = N3.frac (775690291130448934230796894575763040509223403945247294263177856811496145848684831463607012827913573024283100641746663) (((315 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_61e5ee6e73ee3e05
  have hBridge7 : q11EdgeS000G026082F01AtanP6 = N3.frac (1523303916105397895143525694024012356036365457788128254757737229317256404658571863774883171701575933883045124425521) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_dd2689a7a7db29f7
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt10 : (0 : Int) * 274877906944 ≤ (3275157677 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3275157677 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G026082F01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((315 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt14 : (((315 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt15 : (3275157677 : Int) * (775690291130448934230796894575763040509223403945247294263177856811496145848684831463607012827913573024283100641746663 : Int) * (((315 * 2 ^ 418 : Nat) : Int) : Int) = (2540508011970254835402462539097569980256645020739348763469525016152578343932231806121483654174378618582980904488180210013581851 : Int) * 274877906944 * ((315 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G026082F01AtanDown * q11EdgeS000G026082F01AtanH0) = N3.frac (2540508011970254835402462539097569980256645020739348763469525016152578343932231806121483654174378618582980904488180210013581851) (((315 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (3275157677 : Int) * (1523303916105397895143525694024012356036365457788128254757737229317256404658571863774883171701575933883045124425521 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (4989060515236757857418959193629497090215359620252407693030414861747121782294940203498506819576525572855499659399665317874717 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G026082F01AtanDown * q11EdgeS000G026082F01AtanP6) = N3.frac (4989060515236757857418959193629497090215359620252407693030414861747121782294940203498506819576525572855499659399665317874717) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (4989060515236757857418959193629497090215359620252407693030414861747121782294940203498506819576525572855499659399665317874717 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (4989060515236757857418959193629497090215359620252407693030414861747121782294940203498506819576525572855499659399665317874717 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G026082F01AtanDown * q11EdgeS000G026082F01AtanP6) / (13 : Rat)) = N3.frac (4989060515236757857418959193629497090215359620252407693030414861747121782294940203498506819576525572855499659399665317874717) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((315 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt30 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((4095 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt32 : ((2540508011970254835402462539097569980256645020739348763469525016152578343932231806121483654174378618582980904488180210013581851 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (4989060515236757857418959193629497090215359620252407693030414861747121782294940203498506819576525572855499659399665317874717 : Int) * ((315 * 2 ^ 418 : Nat) : Int)) * (((4095 * 2 ^ 494 : Nat) : Int) : Int) = (2495419656119546384523210429628556915846711739498604410681531966750776406638192107936529372909262235402350099533331974616368023288829536919483573573713 : Int) * ((315 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G026082F01AtanDown * q11EdgeS000G026082F01AtanH0) - ((q11EdgeS000G026082F01AtanDown * q11EdgeS000G026082F01AtanP6) / (13 : Rat))) = N3.frac (2495419656119546384523210429628556915846711739498604410681531966750776406638192107936529372909262235402350099533331974616368023288829536919483573573713) (((4095 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((315 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt35 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((4095 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt37 : ((2540508011970254835402462539097569980256645020739348763469525016152578343932231806121483654174378618582980904488180210013581851 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (4989060515236757857418959193629497090215359620252407693030414861747121782294940203498506819576525572855499659399665317874717 : Int) * ((315 * 2 ^ 418 : Nat) : Int)) * (((4095 * 2 ^ 494 : Nat) : Int) : Int) = (2495419656119546384523213572736681515004161913442896397264698802427337165655038717097892273595985081214678303592628307827478922253614958708633834645423 : Int) * ((315 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G026082F01AtanDown * q11EdgeS000G026082F01AtanH0) + ((q11EdgeS000G026082F01AtanDown * q11EdgeS000G026082F01AtanP6) / (13 : Rat))) = N3.frac (2495419656119546384523213572736681515004161913442896397264698802427337165655038717097892273595985081214678303592628307827478922253614958708633834645423) (((4095 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((13100630709 : Int) * 274877906944 - (3275157677 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge43 : (q11EdgeS000G026082F01AtanUp - q11EdgeS000G026082F01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((4095 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((4095 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt47 : ((2495419656119546384523213572736681515004161913442896397264698802427337165655038717097892273595985081214678303592628307827478922253614958708633834645423 : Int) * 1099511627776 + (1 : Int) * ((4095 * 2 ^ 494 : Nat) : Int)) * (((4095 * 2 ^ 494 : Nat) : Int) : Int) = (2495419656310036277386606226611848298575450141806298725073631119665910117056300661726651601341313231785741458854792949490049162166435707103461163689903 : Int) * ((4095 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G026082F01AtanDown * q11EdgeS000G026082F01AtanH0) + ((q11EdgeS000G026082F01AtanDown * q11EdgeS000G026082F01AtanP6) / (13 : Rat))) + (q11EdgeS000G026082F01AtanUp - q11EdgeS000G026082F01AtanDown)) = N3.frac (2495419656310036277386606226611848298575450141806298725073631119665910117056300661726651601341313231785741458854792949490049162166435707103461163689903) (((4095 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G026082F01AtanSeries.lo = N3.frac (2495419656119546384523210429628556915846711739498604410681531966750776406638192107936529372909262235402350099533331974616368023288829536919483573573713) (((4095 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_ccea0dd8ab015bea
  have hBridge52 : q11EdgeS000G026082F01AtanSeries.hi = N3.frac (2495419656310036277386606226611848298575450141806298725073631119665910117056300661726651601341313231785741458854792949490049162166435707103461163689903) (((4095 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_a497d3a923d5ce9f
  have hInt53 : (((4095 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt54 : (((4095 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt55 : (2495419656119546384523210429628556915846711739498604410681531966750776406638192107936529372909262235402350099533331974616368023288829536919483573573713 : Int) * ((4095 * 2 ^ 494 : Nat) : Int) = (2495419656119546384523210429628556915846711739498604410681531966750776406638192107936529372909262235402350099533331974616368023288829536919483573573713 : Int) * ((4095 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G026082F01AtanDown * q11EdgeS000G026082F01AtanH0) - ((q11EdgeS000G026082F01AtanDown * q11EdgeS000G026082F01AtanP6) / (13 : Rat))) = q11EdgeS000G026082F01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((4095 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt58 : (((4095 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt59 : (2495419656310036277386606226611848298575450141806298725073631119665910117056300661726651601341313231785741458854792949490049162166435707103461163689903 : Int) * ((4095 * 2 ^ 494 : Nat) : Int) = (2495419656310036277386606226611848298575450141806298725073631119665910117056300661726651601341313231785741458854792949490049162166435707103461163689903 : Int) * ((4095 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G026082F01AtanDown * q11EdgeS000G026082F01AtanH0) + ((q11EdgeS000G026082F01AtanDown * q11EdgeS000G026082F01AtanP6) / (13 : Rat))) + (q11EdgeS000G026082F01AtanUp - q11EdgeS000G026082F01AtanDown)) = q11EdgeS000G026082F01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_ff46d5ccf14cd0dd : q11EdgeS000G026082F01AtanShifted.lo = N3.frac (2495419656119546384523210429628556915846711739498604410681531966750776406638192107936529372909262235402350099533331974616368023288829536919483573573713) (((4095 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G026082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_5cc07a38dbfa9e03 : q11EdgeS000G026082F01AtanShifted.hi = N3.frac (2495419656310036277386606226611848298575450141806298725073631119665910117056300661726651601341313231785741458854792949490049162166435707103461163689903) (((4095 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G026082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G026082F01AtanShifted_exact : atanS q11EdgeS000G026082F01AtanReduced = q11EdgeS000G026082F01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G026082F01AtanReduced q11EdgeS000G026082F01AtanRatio q11EdgeS000G026082F01AtanIndex q11EdgeS000G026082F01AtanSeries q11EdgeS000G026082F01AtanShifted
    q11EdgeS000G026082F01AtanIndex_exact q11EdgeS000G026082F01AtanRatio_exact q11EdgeS000G026082F01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G026082F01AtanSeries.lo = N3.frac (2495419656119546384523210429628556915846711739498604410681531966750776406638192107936529372909262235402350099533331974616368023288829536919483573573713) (((4095 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_ccea0dd8ab015bea
  have hBridge5 : q11EdgeS000G026082F01AtanSeries.hi = N3.frac (2495419656310036277386606226611848298575450141806298725073631119665910117056300661726651601341313231785741458854792949490049162166435707103461163689903) (((4095 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_a497d3a923d5ce9f
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((4095 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt8 : (((4095 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt9 : ((0 : Int) * ((4095 * 2 ^ 494 : Nat) : Int) + (2495419656119546384523210429628556915846711739498604410681531966750776406638192107936529372909262235402350099533331974616368023288829536919483573573713 : Int) * 1) * (((4095 * 2 ^ 494 : Nat) : Int) : Int) = (2495419656119546384523210429628556915846711739498604410681531966750776406638192107936529372909262235402350099533331974616368023288829536919483573573713 : Int) * 1 * ((4095 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G026082F01AtanSeries.lo) = N3.frac (2495419656119546384523210429628556915846711739498604410681531966750776406638192107936529372909262235402350099533331974616368023288829536919483573573713) (((4095 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((4095 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt13 : (((4095 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt14 : ((0 : Int) * ((4095 * 2 ^ 494 : Nat) : Int) + (2495419656310036277386606226611848298575450141806298725073631119665910117056300661726651601341313231785741458854792949490049162166435707103461163689903 : Int) * 1) * (((4095 * 2 ^ 494 : Nat) : Int) : Int) = (2495419656310036277386606226611848298575450141806298725073631119665910117056300661726651601341313231785741458854792949490049162166435707103461163689903 : Int) * 1 * ((4095 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G026082F01AtanSeries.hi) = N3.frac (2495419656310036277386606226611848298575450141806298725073631119665910117056300661726651601341313231785741458854792949490049162166435707103461163689903) (((4095 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G026082F01AtanShifted.lo = N3.frac (2495419656119546384523210429628556915846711739498604410681531966750776406638192107936529372909262235402350099533331974616368023288829536919483573573713) (((4095 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_ff46d5ccf14cd0dd
  have hBridge17 : q11EdgeS000G026082F01AtanShifted.hi = N3.frac (2495419656310036277386606226611848298575450141806298725073631119665910117056300661726651601341313231785741458854792949490049162166435707103461163689903) (((4095 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_5cc07a38dbfa9e03
  have hInt18 : (((4095 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt19 : (((4095 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt20 : (2495419656119546384523210429628556915846711739498604410681531966750776406638192107936529372909262235402350099533331974616368023288829536919483573573713 : Int) * ((4095 * 2 ^ 494 : Nat) : Int) = (2495419656119546384523210429628556915846711739498604410681531966750776406638192107936529372909262235402350099533331974616368023288829536919483573573713 : Int) * ((4095 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G026082F01AtanSeries.lo) = q11EdgeS000G026082F01AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((4095 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt23 : (((4095 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt24 : (2495419656310036277386606226611848298575450141806298725073631119665910117056300661726651601341313231785741458854792949490049162166435707103461163689903 : Int) * ((4095 * 2 ^ 494 : Nat) : Int) = (2495419656310036277386606226611848298575450141806298725073631119665910117056300661726651601341313231785741458854792949490049162166435707103461163689903 : Int) * ((4095 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G026082F01AtanSeries.hi) = q11EdgeS000G026082F01AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G026082F01AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_4c9126843bb704fc : q11EdgeS000G026082F01AtanPositive.lo = N3.frac (6227519142263659123953080055256302881433129615119577301535443472821099401046996248316507359787946099576343359539312576913326912154721948674326621959113471330156358733) (((78105926513671875 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G026082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7d863c52625c1bf5 : q11EdgeS000G026082F01AtanPositive.hi = N3.frac (6227519142267292430340230343988236759283650022316527477524931267363203498959137731803498336747722076496403279533472034003698758635591774557741453447011452563385668531) (((78105926513671875 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G026082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G026082F01AtanPositive_exact : atanP q11EdgeS000G026082F01AtanMagnitude = q11EdgeS000G026082F01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G026082F01AtanMagnitude q11EdgeS000G026082F01AtanReduced q11EdgeS000G026082F01AtanShifted q11EdgeS000G026082F01AtanPositive
    q11EdgeS000G026082F01AtanReduced_exact q11EdgeS000G026082F01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G026082F01AtanMagnitude = N3.frac (781391555412474405869) (9310244610000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (9310244610000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9310244609999999999 rfl
  have hInt7 : (1 : Int) * 9310244610000000000 < (781391555412474405869 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 772081310802474405868 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G026082F01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G026082F01AtanShifted.lo = N3.frac (2495419656119546384523210429628556915846711739498604410681531966750776406638192107936529372909262235402350099533331974616368023288829536919483573573713) (((4095 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_ff46d5ccf14cd0dd
  have hBridge24 : q11EdgeS000G026082F01AtanShifted.hi = N3.frac (2495419656310036277386606226611848298575450141806298725073631119665910117056300661726651601341313231785741458854792949490049162166435707103461163689903) (((4095 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_5cc07a38dbfa9e03
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4095 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt32 : (((78105926513671875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt33 : ((157079632679489661923 : Int) * ((4095 * 2 ^ 494 : Nat) : Int) - (2495419656310036277386606226611848298575450141806298725073631119665910117056300661726651601341313231785741458854792949490049162166435707103461163689903 : Int) * 100000000000000000000) * (((78105926513671875 * 2 ^ 494 : Nat) : Int) : Int) = (6227519142263659123953080055256302881433129615119577301535443472821099401046996248316507359787946099576343359539312576913326912154721948674326621959113471330156358733 : Int) * 100000000000000000000 * ((4095 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G026082F01AtanShifted.hi) = N3.frac (6227519142263659123953080055256302881433129615119577301535443472821099401046996248316507359787946099576343359539312576913326912154721948674326621959113471330156358733) (((78105926513671875 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4095 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt42 : (((78105926513671875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt43 : ((314159265358979323847 : Int) * ((4095 * 2 ^ 494 : Nat) : Int) - (2495419656119546384523210429628556915846711739498604410681531966750776406638192107936529372909262235402350099533331974616368023288829536919483573573713 : Int) * 200000000000000000000) * (((78105926513671875 * 2 ^ 494 : Nat) : Int) : Int) = (6227519142267292430340230343988236759283650022316527477524931267363203498959137731803498336747722076496403279533472034003698758635591774557741453447011452563385668531 : Int) * 200000000000000000000 * ((4095 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G026082F01AtanShifted.lo) = N3.frac (6227519142267292430340230343988236759283650022316527477524931267363203498959137731803498336747722076496403279533472034003698758635591774557741453447011452563385668531) (((78105926513671875 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G026082F01AtanPositive.lo = N3.frac (6227519142263659123953080055256302881433129615119577301535443472821099401046996248316507359787946099576343359539312576913326912154721948674326621959113471330156358733) (((78105926513671875 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_4c9126843bb704fc
  have hBridge46 : q11EdgeS000G026082F01AtanPositive.hi = N3.frac (6227519142267292430340230343988236759283650022316527477524931267363203498959137731803498336747722076496403279533472034003698758635591774557741453447011452563385668531) (((78105926513671875 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_7d863c52625c1bf5
  have hInt47 : (((78105926513671875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt48 : (((78105926513671875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt49 : (6227519142263659123953080055256302881433129615119577301535443472821099401046996248316507359787946099576343359539312576913326912154721948674326621959113471330156358733 : Int) * ((78105926513671875 * 2 ^ 494 : Nat) : Int) = (6227519142263659123953080055256302881433129615119577301535443472821099401046996248316507359787946099576343359539312576913326912154721948674326621959113471330156358733 : Int) * ((78105926513671875 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G026082F01AtanShifted.hi) = q11EdgeS000G026082F01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((78105926513671875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt52 : (((78105926513671875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt53 : (6227519142267292430340230343988236759283650022316527477524931267363203498959137731803498336747722076496403279533472034003698758635591774557741453447011452563385668531 : Int) * ((78105926513671875 * 2 ^ 494 : Nat) : Int) = (6227519142267292430340230343988236759283650022316527477524931267363203498959137731803498336747722076496403279533472034003698758635591774557741453447011452563385668531 : Int) * ((78105926513671875 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G026082F01AtanShifted.lo) = q11EdgeS000G026082F01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G026082F01AtanValue_exact : atanI q11EdgeS000G026082F01AtanArgument = q11EdgeS000G026082F01AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G026082F01AtanArgument q11EdgeS000G026082F01AtanMagnitude q11EdgeS000G026082F01AtanPositive q11EdgeS000G026082F01AtanValue
    q11EdgeS000G026082F01AtanMagnitude_exact q11EdgeS000G026082F01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G026082F01AtanArgument = N3.frac (781391555412474405869) (9310244610000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (9310244610000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9310244609999999999 rfl
  have hInt7 : (0 : Int) * 9310244610000000000 ≤ (781391555412474405869 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 781391555412474405869 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G026082F01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G026082F01AtanPositive.lo = N3.frac (6227519142263659123953080055256302881433129615119577301535443472821099401046996248316507359787946099576343359539312576913326912154721948674326621959113471330156358733) (((78105926513671875 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_4c9126843bb704fc
  have hBridge10 : q11EdgeS000G026082F01AtanPositive.hi = N3.frac (6227519142267292430340230343988236759283650022316527477524931267363203498959137731803498336747722076496403279533472034003698758635591774557741453447011452563385668531) (((78105926513671875 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_7d863c52625c1bf5
  have hInt11 : 0 < ((78105926513671875 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 78105926513671875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt12 : (1714008815365 : Int) * ((78105926513671875 * 2 ^ 494 : Nat) : Int) ≤ (6227519142263659123953080055256302881433129615119577301535443472821099401046996248316507359787946099576343359539312576913326912154721948674326621959113471330156358733 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2590423845293749440622303609229396809032763518550880727789025066572984515775877168097373002741732175259270033350636185411031996045740577857593476110125907117822967808 rfl
  have hInt13 : (6227519142263659123953080055256302881433129615119577301535443472821099401046996248316507359787946099576343359539312576913326912154721948674326621959113471330156358733 : Int) * 1099511627776 < ((1714008815365 : Int)+1) * ((78105926513671875 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1404438752688746867973834095771545697854895667140699541826052355197608381245041648900331213522330206584320992568788852325486585331348649745299733489874092882177032191 rfl
  have hBridge14 : (rdn q11EdgeS000G026082F01AtanPositive.lo) = N3.frac (1714008815365) 1099511627776 := root129_rdn_cert (1714008815365 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((78105926513671875 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 78105926513671875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt16 : ((1714008815367 : Int)-1) * ((78105926513671875 * 2 ^ 494 : Nat) : Int) < (6227519142267292430340230343988236759283650022316527477524931267363203498959137731803498336747722076496403279533472034003698758635591774557741453447011452563385668531 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2590423867255804745623174852054099227970137757830696899647072908221157161551831948367464846153359453650272085770384808978472916103789920974149656882384224189788717055 rfl
  have hInt17 : (6227519142267292430340230343988236759283650022316527477524931267363203498959137731803498336747722076496403279533472034003698758635591774557741453447011452563385668531 : Int) * 1099511627776 ≤ (1714008815367 : Int) * ((78105926513671875 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1404438730726691562972962852946843278917521427860883369968004513549435735469086868630239370110702928193318940149040228758045665273299306628743552717615775810211282944 rfl
  have hBridge18 : (rup q11EdgeS000G026082F01AtanPositive.hi) = N3.frac (1714008815367) 1099511627776 := root129_rup_cert (1714008815367 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G026082F01AtanValue.lo = N3.frac (1714008815365) (1099511627776) := rfl
  have hBridge20 : q11EdgeS000G026082F01AtanValue.hi = N3.frac (1714008815367) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1714008815365 : Int) * 1099511627776 = (1714008815365 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G026082F01AtanPositive.lo) = q11EdgeS000G026082F01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1714008815367 : Int) * 1099511627776 = (1714008815367 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G026082F01AtanPositive.hi) = q11EdgeS000G026082F01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G026082F01 : EV := ⟨⟨((1635963702595 : Rat) / 1099511627776), ((204495462825 : Rat) / 137438953472)⟩, ⟨((2995986321487 : Rat) / 2199023255552), ((2995986321489 : Rat) / 2199023255552)⟩, ⟨((1714008815365 : Rat) / 1099511627776), ((1714008815367 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS000G026082F01AtU_exact : edge q11EdgeS000G026082F01U q11EdgeS000G026082Y = q11EdgeS000G026082F01 := by
  refine q11Edge082_exact q11EdgeS000G026082F01U q11EdgeS000G026082Y q11EdgeS000G026082F01LogArgument q11EdgeS000G026082F01AtanArgument q11EdgeS000G026082F01LogValue q11EdgeS000G026082F01AtanValue q11EdgeS000G026082F01
    q11EdgeS000G026082F01LogArgument_exact q11EdgeS000G026082F01AtanArgument_exact q11EdgeS000G026082F01LogValue_exact q11EdgeS000G026082F01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G026082F01U = N3.frac (781391555412474405869) (200082645882704405000) := rfl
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
  have hInt18 : (0 : Int) * 200082645882704405000 ≤ (781391555412474405869 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 781391555412474405869 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G026082F01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (40016529176540881 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40016529176540880 rfl
  have hInt22 : (0 : Int) * 40016529176540881 ≤ (1862048922000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1862048922000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G026082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G026082F01LogValue.lo = N3.frac (2995986321487) (1099511627776) := rfl
  have hBridge25 : q11EdgeS000G026082F01LogValue.hi = N3.frac (2995986321489) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (2995986321487 : Int) * (2199023255552 : Int) = (2995986321487 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G026082F01LogValue.lo) = N3.frac (2995986321487) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (2995986321489 : Int) * (2199023255552 : Int) = (2995986321489 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G026082F01LogValue.hi) = N3.frac (2995986321489) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G026082F01AtanValue.lo = N3.frac (1714008815365) (1099511627776) := rfl
  have hBridge37 : q11EdgeS000G026082F01AtanValue.hi = N3.frac (1714008815367) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((2995986321487 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (796963065935 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G026082F01LogValue.lo) - (1 : Rat)) = N3.frac (796963065935) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (200082645882704405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (87997278265688521882638221312000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (781391555412474405869 : Int) * (796963065935 : Int) * (87997278265688521882638221312000 : Int) = (124548041939448809209215159594503 : Int) * 200082645882704405000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS000G026082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G026082F01LogValue.lo) - (1 : Rat))) = N3.frac (124548041939448809209215159594503) (87997278265688521882638221312000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (40016529176540881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (343739368225345788604055552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (1862048922000000 : Int) * (1714008815365 : Int) * (343739368225345788604055552 : Int) = (24934127085538244426015625 : Int) * 40016529176540881 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS000G026082Y * q11EdgeS000G026082F01AtanValue.lo) = N3.frac (24934127085538244426015625) (343739368225345788604055552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (87997278265688521882638221312000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (343739368225345788604055552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (87997278265688521882638221312000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((124548041939448809209215159594503 : Int) * 343739368225345788604055552 + (24934127085538244426015625 : Int) * 87997278265688521882638221312000) * (87997278265688521882638221312000 : Int) = (130931178473346599782275159594503 : Int) * 87997278265688521882638221312000 * 343739368225345788604055552 := rfl
  have hBridge57 : ((q11EdgeS000G026082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G026082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS000G026082Y * q11EdgeS000G026082F01AtanValue.lo)) = N3.frac (130931178473346599782275159594503) (87997278265688521882638221312000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((2995986321489 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (796963065937 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G026082F01LogValue.hi) - (1 : Rat)) = N3.frac (796963065937) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (200082645882704405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (439986391328442609413191106560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (781391555412474405869 : Int) * (796963065937 : Int) * (439986391328442609413191106560000 : Int) = (622740209698806829156900746784253 : Int) * 200082645882704405000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS000G026082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G026082F01LogValue.hi) - (1 : Rat))) = N3.frac (622740209698806829156900746784253) (439986391328442609413191106560000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (40016529176540881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (343739368225345788604055552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (1862048922000000 : Int) * (1714008815367 : Int) * (343739368225345788604055552 : Int) = (24934127085567338940421875 : Int) * 40016529176540881 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS000G026082Y * q11EdgeS000G026082F01AtanValue.hi) = N3.frac (24934127085567338940421875) (343739368225345788604055552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (439986391328442609413191106560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (343739368225345788604055552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (439986391328442609413191106560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((622740209698806829156900746784253 : Int) * 343739368225345788604055552 + (24934127085567338940421875 : Int) * 439986391328442609413191106560000) * (439986391328442609413191106560000 : Int) = (654655892368333023000640746784253 : Int) * 439986391328442609413191106560000 * 343739368225345788604055552 := rfl
  have hBridge77 : ((q11EdgeS000G026082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G026082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS000G026082Y * q11EdgeS000G026082F01AtanValue.hi)) = N3.frac (654655892368333023000640746784253) (439986391328442609413191106560000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (87997278265688521882638221312000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (1635963702595 : Int) * 87997278265688521882638221312000 ≤ (130931178473346599782275159594503 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 40976150730663334037618927075328 rfl
  have hInt80 : (130931178473346599782275159594503 : Int) * 1099511627776 < ((1635963702595 : Int)+1) * 87997278265688521882638221312000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 47021127535025187845019294236671 rfl
  have hBridge81 : (rdn ((q11EdgeS000G026082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G026082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS000G026082Y * q11EdgeS000G026082F01AtanValue.lo))) = N3.frac (1635963702595) 1099511627776 := root129_rdn_cert (1635963702595 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (439986391328442609413191106560000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((1635963702600 : Int)-1) * 439986391328442609413191106560000 < (654655892368333023000640746784253 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 204180279208062027870695564771327 rfl
  have hInt84 : (654655892368333023000640746784253 : Int) * 1099511627776 ≤ (1635963702600 : Int) * 439986391328442609413191106560000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 235806112120380581542495541788672 rfl
  have hBridge85 : (rup ((q11EdgeS000G026082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G026082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS000G026082Y * q11EdgeS000G026082F01AtanValue.hi))) = N3.frac (1635963702600) 1099511627776 := root129_rup_cert (1635963702600 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G026082F01.g.lo = N3.frac (1635963702595) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1635963702595 : Int) * 1099511627776 = (1635963702595 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G026082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G026082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS000G026082Y * q11EdgeS000G026082F01AtanValue.lo))) = q11EdgeS000G026082F01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G026082F01.g.hi = N3.frac (204495462825) (137438953472) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1635963702600 : Int) * 137438953472 = (204495462825 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G026082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G026082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS000G026082Y * q11EdgeS000G026082F01AtanValue.hi))) = q11EdgeS000G026082F01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G026082F01.l.lo = N3.frac (2995986321487) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (2995986321487 : Int) * 2199023255552 = (2995986321487 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G026082F01LogValue.lo) = q11EdgeS000G026082F01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G026082F01.l.hi = N3.frac (2995986321489) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (2995986321489 : Int) * 2199023255552 = (2995986321489 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G026082F01LogValue.hi) = q11EdgeS000G026082F01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G026082F01.a.lo = N3.frac (1714008815365) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1714008815365 : Int) * 1099511627776 = (1714008815365 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS000G026082F01AtanValue.lo = q11EdgeS000G026082F01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G026082F01.a.hi = N3.frac (1714008815367) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1714008815367 : Int) * 1099511627776 = (1714008815367 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS000G026082F01AtanValue.hi = q11EdgeS000G026082F01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G026082F01_exact : edge (q11EdgeS000G026082X + frequencyEdge 1) q11EdgeS000G026082Y = q11EdgeS000G026082F01 := by
  rw [q11EdgeS000G026082F01U_exact]
  exact q11EdgeS000G026082F01AtU_exact

end Li2Lean.P0.Q11Data
end
