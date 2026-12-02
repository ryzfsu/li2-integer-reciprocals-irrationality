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
def q11EdgeS000G026082F00U : Rat := ((581308909529770000869 : Rat) / 200082645882704405000)
def q11EdgeS000G026082F00LogArgument : Rat := ((338006728953388357784931137662740260755161 : Rat) / 40033065183423689990269516606404025000000)
def q11EdgeS000G026082F00AtanArgument : Rat := ((193769636509923333623 : Rat) / 3103414870000000000)
theorem q11EdgeS000G026082F00U_exact : q11EdgeS000G026082X + frequencyEdge 0 = q11EdgeS000G026082F00U := by
  have hBridge1 : q11EdgeS000G026082X = N3.frac (481267586588417798369) (200082645882704405000) := rfl
  have hBridge2 : frequencyEdge 0 = N3.frac (1) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, Nat.cast_one, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200082645882704405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (200082645882704405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((481267586588417798369 : Int) * 2 + (1 : Int) * 200082645882704405000) * (200082645882704405000 : Int) = (581308909529770000869 : Int) * 200082645882704405000 * 2 := rfl
  have hBridge7 : (q11EdgeS000G026082X + frequencyEdge 0) = N3.frac (581308909529770000869) (200082645882704405000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G026082F00U = N3.frac (581308909529770000869) (200082645882704405000) := rfl
  have hInt9 : (200082645882704405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (200082645882704405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (581308909529770000869 : Int) * 200082645882704405000 = (581308909529770000869 : Int) * 200082645882704405000 := rfl
  have hBridge12 : (q11EdgeS000G026082X + frequencyEdge 0) = q11EdgeS000G026082F00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G026082F00LogArgument_exact : q11EdgeS000G026082F00U ^ 2 + q11EdgeS000G026082Y ^ 2 = q11EdgeS000G026082F00LogArgument := by
  have hBridge1 : q11EdgeS000G026082F00U = N3.frac (581308909529770000869) (200082645882704405000) := rfl
  have hInt2 : (200082645882704405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (200082645882704405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (40033065183423689990269516606404025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (581308909529770000869 : Int) * (581308909529770000869 : Int) * (40033065183423689990269516606404025000000 : Int) = (337920048298690323732831137662740260755161 : Int) * 200082645882704405000 * 200082645882704405000 := rfl
  have hBridge6 : (q11EdgeS000G026082F00U * q11EdgeS000G026082F00U) = N3.frac (337920048298690323732831137662740260755161) (40033065183423689990269516606404025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G026082F00U ^ 2) = (q11EdgeS000G026082F00U * q11EdgeS000G026082F00U) := pow_two q11EdgeS000G026082F00U
  have hBridge8 : (q11EdgeS000G026082F00U ^ 2) = N3.frac (337920048298690323732831137662740260755161) (40033065183423689990269516606404025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((337920048298690323732831137662740260755161 : Int) * 1601322607336947599610780664256161 + (3467226187921362084000000000000 : Int) * 40033065183423689990269516606404025000000) * (40033065183423689990269516606404025000000 : Int) = (338006728953388357784931137662740260755161 : Int) * 40033065183423689990269516606404025000000 * 1601322607336947599610780664256161 := rfl
  have hBridge21 : ((q11EdgeS000G026082F00U ^ 2) + (q11EdgeS000G026082Y ^ 2)) = N3.frac (338006728953388357784931137662740260755161) (40033065183423689990269516606404025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G026082F00LogArgument = N3.frac (338006728953388357784931137662740260755161) (40033065183423689990269516606404025000000) := rfl
  have hInt23 : (40033065183423689990269516606404025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (40033065183423689990269516606404025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (338006728953388357784931137662740260755161 : Int) * 40033065183423689990269516606404025000000 = (338006728953388357784931137662740260755161 : Int) * 40033065183423689990269516606404025000000 := rfl
  have hBridge26 : ((q11EdgeS000G026082F00U ^ 2) + (q11EdgeS000G026082Y ^ 2)) = q11EdgeS000G026082F00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G026082F00AtanArgument_exact : q11EdgeS000G026082F00U / q11EdgeS000G026082Y = q11EdgeS000G026082F00AtanArgument := by
  have hBridge1 : q11EdgeS000G026082F00U = N3.frac (581308909529770000869) (200082645882704405000) := rfl
  have hBridge2 : q11EdgeS000G026082Y = N3.frac (1862048922000000) (40016529176540881) := rfl
  have hInt3 : (200082645882704405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (40016529176540881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3103414870000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1862048922000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (581308909529770000869 : Int) * 40016529176540881 * (3103414870000000000 : Int) = (193769636509923333623 : Int) * 200082645882704405000 * (1862048922000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G026082F00U / q11EdgeS000G026082Y) = N3.frac (193769636509923333623) (3103414870000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G026082F00AtanArgument = N3.frac (193769636509923333623) (3103414870000000000) := rfl
  have hInt10 : (3103414870000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (3103414870000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (193769636509923333623 : Int) * 3103414870000000000 = (193769636509923333623 : Int) * 3103414870000000000 := rfl
  have hBridge13 : (q11EdgeS000G026082F00U / q11EdgeS000G026082Y) = q11EdgeS000G026082F00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G026082F00LogK : Int := 3
def q11EdgeS000G026082F00LogDown : Rat := ((1160423037331 : Rat) / 1099511627776)
def q11EdgeS000G026082F00LogUp : Rat := ((290105759333 : Rat) / 274877906944)
def q11EdgeS000G026082F00LogY : Rat := ((60911409555 : Rat) / 2259934665107)
theorem q11EdgeS000G026082F00LogK_exact : logRed q11EdgeS000G026082F00LogArgument = q11EdgeS000G026082F00LogK := by
  have hBridge1 : q11EdgeS000G026082F00LogArgument = N3.frac (338006728953388357784931137662740260755161) (40033065183423689990269516606404025000000) := rfl
  have hInt2 : (40033065183423689990269516606404025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (5969926469091127919540023929320091534441 : Int) * 338006728953388357784931137662740260755161 + (-50405216504512778833211627324340121132556 : Int) * 40033065183423689990269516606404025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G026082F00LogArgument.num = (338006728953388357784931137662740260755161 : Int) ∧ q11EdgeS000G026082F00LogArgument.den = (40033065183423689990269516606404025000000 : Nat) := N3.canonical hInt2 (5969926469091127919540023929320091534441) (-50405216504512778833211627324340121132556) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 137 ≤ 338006728953388357784931137662740260755161 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (338006728953388357784931137662740260755161 : Nat) < 2 ^ (137 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 338006728953388357784931137662740260755161 = 137 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 134 ≤ 40033065183423689990269516606404025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (40033065183423689990269516606404025000000 : Nat) < 2 ^ (134 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 40033065183423689990269516606404025000000 = 134 := N3.log2 hInt8 hInt9
  have hBridge11 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt12 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt13 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge14 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (3 : Int) = (8 : Rat) := hBridge14
  have hBridge16 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge15.trans hBridge11
  have hInt17 : (40033065183423689990269516606404025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (320264521467389519922156132851232200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (338006728953388357784931137662740260755161 : Int) * 1 * (320264521467389519922156132851232200000000 : Int) = (338006728953388357784931137662740260755161 : Int) * 40033065183423689990269516606404025000000 * (8 : Int) := rfl
  have hBridge22 : (q11EdgeS000G026082F00LogArgument / pow2z (3 : Int)) = N3.frac (338006728953388357784931137662740260755161) (320264521467389519922156132851232200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (320264521467389519922156132851232200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 320264521467389519922156132851232199999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (338006728953388357784931137662740260755161 : Int) * 3 ≤ (4 : Int) * 320264521467389519922156132851232200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 267037899009393006333831118416708017734517 rfl
  have hBridge42 : (q11EdgeS000G026082F00LogArgument / pow2z (3 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (320264521467389519922156132851232200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 320264521467389519922156132851232199999999 rfl
  have hInt45 : (2 : Int) * 320264521467389519922156132851232200000000 ≤ (338006728953388357784931137662740260755161 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 373491143925386033510481147285756382265483 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G026082F00LogArgument / pow2z (3 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (137 : Int) - 134 = 3 := rfl
  have he : (Nat.log2 q11EdgeS000G026082F00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G026082F00LogArgument.den : Int) = 3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 338006728953388357784931137662740260755161 : Int) - (Nat.log2 40033065183423689990269516606404025000000 : Int)) = 3
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS000G026082F00LogArgument (3) he hBridge42 hBridge46
theorem q11EdgeS000G026082F00LogDown_exact : rdn (q11EdgeS000G026082F00LogArgument / pow2z q11EdgeS000G026082F00LogK) = q11EdgeS000G026082F00LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G026082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS000G026082F00LogK]
  have hBridge8 : pow2z q11EdgeS000G026082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G026082F00LogArgument = N3.frac (338006728953388357784931137662740260755161) (40033065183423689990269516606404025000000) := rfl
  have hInt10 : (40033065183423689990269516606404025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (320264521467389519922156132851232200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (338006728953388357784931137662740260755161 : Int) * 1 * (320264521467389519922156132851232200000000 : Int) = (338006728953388357784931137662740260755161 : Int) * 40033065183423689990269516606404025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS000G026082F00LogArgument / pow2z q11EdgeS000G026082F00LogK) = N3.frac (338006728953388357784931137662740260755161) (320264521467389519922156132851232200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (320264521467389519922156132851232200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1160423037331 : Int) * 320264521467389519922156132851232200000000 ≤ (338006728953388357784931137662740260755161 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 233862323050762529991065517648503902951936 rfl
  have hInt18 : (338006728953388357784931137662740260755161 : Int) * 1099511627776 < ((1160423037331 : Int)+1) * 320264521467389519922156132851232200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 86402198416626989931090615202728297048063 rfl
  have hBridge19 : (rdn (q11EdgeS000G026082F00LogArgument / pow2z q11EdgeS000G026082F00LogK)) = N3.frac (1160423037331) 1099511627776 := root129_rdn_cert (1160423037331 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G026082F00LogDown = N3.frac (1160423037331) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1160423037331 : Int) * 1099511627776 = (1160423037331 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G026082F00LogArgument / pow2z q11EdgeS000G026082F00LogK)) = q11EdgeS000G026082F00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G026082F00LogUp_exact : rup (q11EdgeS000G026082F00LogArgument / pow2z q11EdgeS000G026082F00LogK) = q11EdgeS000G026082F00LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G026082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS000G026082F00LogK]
  have hBridge8 : pow2z q11EdgeS000G026082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G026082F00LogArgument = N3.frac (338006728953388357784931137662740260755161) (40033065183423689990269516606404025000000) := rfl
  have hInt10 : (40033065183423689990269516606404025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (320264521467389519922156132851232200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (338006728953388357784931137662740260755161 : Int) * 1 * (320264521467389519922156132851232200000000 : Int) = (338006728953388357784931137662740260755161 : Int) * 40033065183423689990269516606404025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS000G026082F00LogArgument / pow2z q11EdgeS000G026082F00LogK) = N3.frac (338006728953388357784931137662740260755161) (320264521467389519922156132851232200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (320264521467389519922156132851232200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1160423037332 : Int)-1) * 320264521467389519922156132851232200000000 < (338006728953388357784931137662740260755161 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 233862323050762529991065517648503902951935 rfl
  have hInt18 : (338006728953388357784931137662740260755161 : Int) * 1099511627776 ≤ (1160423037332 : Int) * 320264521467389519922156132851232200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 86402198416626989931090615202728297048064 rfl
  have hBridge19 : (rup (q11EdgeS000G026082F00LogArgument / pow2z q11EdgeS000G026082F00LogK)) = N3.frac (1160423037332) 1099511627776 := root129_rup_cert (1160423037332 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G026082F00LogUp = N3.frac (290105759333) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1160423037332 : Int) * 274877906944 = (290105759333 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G026082F00LogArgument / pow2z q11EdgeS000G026082F00LogK)) = q11EdgeS000G026082F00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G026082F00LogY_exact : logCoordinate q11EdgeS000G026082F00LogDown = q11EdgeS000G026082F00LogY := by
  have hBridge1 : q11EdgeS000G026082F00LogDown = N3.frac (1160423037331) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1160423037331 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (60911409555 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS000G026082F00LogDown - (1 : Rat)) = N3.frac (60911409555) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1160423037331 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2259934665107 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS000G026082F00LogDown + (1 : Rat)) = N3.frac (2259934665107) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2259934665107 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2259934665107 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (60911409555 : Int) * 1099511627776 * (2259934665107 : Int) = (60911409555 : Int) * 1099511627776 * (2259934665107 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G026082F00LogDown - (1 : Rat)) / (q11EdgeS000G026082F00LogDown + (1 : Rat))) = N3.frac (60911409555) (2259934665107) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G026082F00LogDown = ((q11EdgeS000G026082F00LogDown - (1 : Rat)) / (q11EdgeS000G026082F00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G026082F00LogDown = N3.frac (60911409555) (2259934665107) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G026082F00LogY = N3.frac (60911409555) (2259934665107) := rfl
  have hInt23 : (2259934665107 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2259934665107 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (60911409555 : Int) * 2259934665107 = (60911409555 : Int) * 2259934665107 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G026082F00LogDown = q11EdgeS000G026082F00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G026082F00LogH0 : Rat := ((38234614963568470621720139671167823736490703784646813047467927818429543946291034628273865698726128214993306242802628976352164 : Rat) / 38225354661503409650268266984068092492013146799465250969442836555828171280743255154218894087296723368073933911847501263904739)
def q11EdgeS000G026082F00LogH1 : Rat := ((7487711602627863566350606345145730013860335538817855358340744745456234704006284792353598970513351371 : Rat) / 22453342992565715047000008819767657850043473936751674661874345602763602371668926814075441517329613633)
def q11EdgeS000G026082F00LogH2 : Rat := ((1466200655373546281622261600444477769339562109453331792158991972622393154464 : Rat) / 7327199097827103104252283145506767483876748782366647052074261000552355501695)
def q11EdgeS000G026082F00LogH3 : Rat := ((41013198548469794470905211017476142671962571282273 : Rat) / 286930173223511452481000193757329832615466978055611)
def q11EdgeS000G026082F00LogH4 : Rat := ((56213743394400963184218164 : Rat) / 505623164364676536088823451)
def q11EdgeS000G026082F00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G026082F00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G026082F00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G026082F00LogP1 : Rat := ((3710199813976945298025 : Rat) / 5107304690552288243321449)
def q11EdgeS000G026082F00LogP2 : Rat := ((13765582659634559494041590653983156068900625 : Rat) / 26084561202137404771000017614302712055951543459601)
def q11EdgeS000G026082F00LogP3 : Rat := ((51073062223060406537034941121126908345185543049645333524733765625 : Rat) / 133221801778674601895496057191032136070486341497575400946804745464588281849)
def q11EdgeS000G026082F00LogP4 : Rat := ((189491265959231672615968134013972324444993196370231716088347075827532380492296125390625 : Rat) / 680404333108051971121212388477807813637681028386414383693161987962533405202088691335619439919079201)
def q11EdgeS000G026082F00LogP5 : Rat := ((703050459712197218659118315536425277601172417978121862744667784326644879577927827325305361389421910166015625 : Rat) / 3475032241954855422751660634915281135637558799951386451767530595984379207340295923110808553390611215279448537440681933082249)
def q11EdgeS000G026082F00LogP6 : Rat := ((2608457684840599995378326652558628493299811974332406318217524211284699776166045849697443179473191776182773086939681036992431640625 : Rat) / 17748048469156467321286132691885876294887953830827682037318665150135782033226752384507999364719246396212845835346075404921633867903418641405862858801)
theorem q11EdgeS000G026082F00LogH6_exact : hsum (q11EdgeS000G026082F00LogY ^ 2) 6 0 = q11EdgeS000G026082F00LogH6 := by
  have hBridge1 : q11EdgeS000G026082F00LogY = N3.frac (60911409555) (2259934665107) := rfl
  have hInt2 : (2259934665107 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2259934665107 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5107304690552288243321449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (60911409555 : Int) * (60911409555 : Int) * (5107304690552288243321449 : Int) = (3710199813976945298025 : Int) * 2259934665107 * 2259934665107 := rfl
  have hBridge6 : (q11EdgeS000G026082F00LogY * q11EdgeS000G026082F00LogY) = N3.frac (3710199813976945298025) (5107304690552288243321449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G026082F00LogY ^ 2) = (q11EdgeS000G026082F00LogY * q11EdgeS000G026082F00LogY) := pow_two q11EdgeS000G026082F00LogY
  have hBridge8 : (q11EdgeS000G026082F00LogY ^ 2) = N3.frac (3710199813976945298025) (5107304690552288243321449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G026082F00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G026082F00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G026082F00LogH5_exact : hsum (q11EdgeS000G026082F00LogY ^ 2) 5 1 = q11EdgeS000G026082F00LogH5 := by
  have hBridge1 : q11EdgeS000G026082F00LogY = N3.frac (60911409555) (2259934665107) := rfl
  have hInt2 : (2259934665107 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2259934665107 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5107304690552288243321449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (60911409555 : Int) * (60911409555 : Int) * (5107304690552288243321449 : Int) = (3710199813976945298025 : Int) * 2259934665107 * 2259934665107 := rfl
  have hBridge6 : (q11EdgeS000G026082F00LogY * q11EdgeS000G026082F00LogY) = N3.frac (3710199813976945298025) (5107304690552288243321449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G026082F00LogY ^ 2) = (q11EdgeS000G026082F00LogY * q11EdgeS000G026082F00LogY) := pow_two q11EdgeS000G026082F00LogY
  have hBridge8 : (q11EdgeS000G026082F00LogY ^ 2) = N3.frac (3710199813976945298025) (5107304690552288243321449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G026082F00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G026082F00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5107304690552288243321449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3710199813976945298025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5107304690552288243321449 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G026082F00LogY ^ 2) * q11EdgeS000G026082F00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G026082F00LogY ^ 2) * q11EdgeS000G026082F00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G026082F00LogY ^ 2) * q11EdgeS000G026082F00LogH6)) = q11EdgeS000G026082F00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G026082F00LogY ^ 2) 5 0 q11EdgeS000G026082F00LogH6 q11EdgeS000G026082F00LogH5 q11EdgeS000G026082F00LogH6_exact hBridge32
theorem q11EdgeS000G026082F00LogH4_exact : hsum (q11EdgeS000G026082F00LogY ^ 2) 4 2 = q11EdgeS000G026082F00LogH4 := by
  have hBridge1 : q11EdgeS000G026082F00LogY = N3.frac (60911409555) (2259934665107) := rfl
  have hInt2 : (2259934665107 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2259934665107 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5107304690552288243321449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (60911409555 : Int) * (60911409555 : Int) * (5107304690552288243321449 : Int) = (3710199813976945298025 : Int) * 2259934665107 * 2259934665107 := rfl
  have hBridge6 : (q11EdgeS000G026082F00LogY * q11EdgeS000G026082F00LogY) = N3.frac (3710199813976945298025) (5107304690552288243321449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G026082F00LogY ^ 2) = (q11EdgeS000G026082F00LogY * q11EdgeS000G026082F00LogY) := pow_two q11EdgeS000G026082F00LogY
  have hBridge8 : (q11EdgeS000G026082F00LogY ^ 2) = N3.frac (3710199813976945298025) (5107304690552288243321449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G026082F00LogH4 = N3.frac (56213743394400963184218164) (505623164364676536088823451) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G026082F00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5107304690552288243321449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (56180351596075170676535939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3710199813976945298025 : Int) * (1 : Int) * (56180351596075170676535939 : Int) = (3710199813976945298025 : Int) * 5107304690552288243321449 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G026082F00LogY ^ 2) * q11EdgeS000G026082F00LogH5) = N3.frac (3710199813976945298025) (56180351596075170676535939) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (56180351596075170676535939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (505623164364676536088823451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 56180351596075170676535939 + (3710199813976945298025 : Int) * 9) * (505623164364676536088823451 : Int) = (56213743394400963184218164 : Int) * 9 * 56180351596075170676535939 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G026082F00LogY ^ 2) * q11EdgeS000G026082F00LogH5)) = N3.frac (56213743394400963184218164) (505623164364676536088823451) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (505623164364676536088823451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (505623164364676536088823451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (56213743394400963184218164 : Int) * 505623164364676536088823451 = (56213743394400963184218164 : Int) * 505623164364676536088823451 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G026082F00LogY ^ 2) * q11EdgeS000G026082F00LogH5)) = q11EdgeS000G026082F00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G026082F00LogY ^ 2) 4 1 q11EdgeS000G026082F00LogH5 q11EdgeS000G026082F00LogH4 q11EdgeS000G026082F00LogH5_exact hBridge32
theorem q11EdgeS000G026082F00LogH3_exact : hsum (q11EdgeS000G026082F00LogY ^ 2) 3 3 = q11EdgeS000G026082F00LogH3 := by
  have hBridge1 : q11EdgeS000G026082F00LogY = N3.frac (60911409555) (2259934665107) := rfl
  have hInt2 : (2259934665107 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2259934665107 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5107304690552288243321449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (60911409555 : Int) * (60911409555 : Int) * (5107304690552288243321449 : Int) = (3710199813976945298025 : Int) * 2259934665107 * 2259934665107 := rfl
  have hBridge6 : (q11EdgeS000G026082F00LogY * q11EdgeS000G026082F00LogY) = N3.frac (3710199813976945298025) (5107304690552288243321449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G026082F00LogY ^ 2) = (q11EdgeS000G026082F00LogY * q11EdgeS000G026082F00LogY) := pow_two q11EdgeS000G026082F00LogY
  have hBridge8 : (q11EdgeS000G026082F00LogY ^ 2) = N3.frac (3710199813976945298025) (5107304690552288243321449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G026082F00LogH3 = N3.frac (41013198548469794470905211017476142671962571282273) (286930173223511452481000193757329832615466978055611) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G026082F00LogH4 = N3.frac (56213743394400963184218164) (505623164364676536088823451) := rfl
  have hInt19 : (5107304690552288243321449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (505623164364676536088823451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (286930173223511452481000193757329832615466978055611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3710199813976945298025 : Int) * (56213743394400963184218164 : Int) * (286930173223511452481000193757329832615466978055611 : Int) = (23173802253872687905183337857595155467288702900 : Int) * 5107304690552288243321449 * 505623164364676536088823451 := rfl
  have hBridge23 : ((q11EdgeS000G026082F00LogY ^ 2) * q11EdgeS000G026082F00LogH4) = N3.frac (23173802253872687905183337857595155467288702900) (286930173223511452481000193757329832615466978055611) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (286930173223511452481000193757329832615466978055611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (286930173223511452481000193757329832615466978055611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 286930173223511452481000193757329832615466978055611 + (23173802253872687905183337857595155467288702900 : Int) * 7) * (286930173223511452481000193757329832615466978055611 : Int) = (41013198548469794470905211017476142671962571282273 : Int) * 7 * 286930173223511452481000193757329832615466978055611 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G026082F00LogY ^ 2) * q11EdgeS000G026082F00LogH4)) = N3.frac (41013198548469794470905211017476142671962571282273) (286930173223511452481000193757329832615466978055611) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (286930173223511452481000193757329832615466978055611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (286930173223511452481000193757329832615466978055611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (41013198548469794470905211017476142671962571282273 : Int) * 286930173223511452481000193757329832615466978055611 = (41013198548469794470905211017476142671962571282273 : Int) * 286930173223511452481000193757329832615466978055611 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G026082F00LogY ^ 2) * q11EdgeS000G026082F00LogH4)) = q11EdgeS000G026082F00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G026082F00LogY ^ 2) 3 2 q11EdgeS000G026082F00LogH4 q11EdgeS000G026082F00LogH3 q11EdgeS000G026082F00LogH4_exact hBridge32
theorem q11EdgeS000G026082F00LogH2_exact : hsum (q11EdgeS000G026082F00LogY ^ 2) 2 4 = q11EdgeS000G026082F00LogH2 := by
  have hBridge1 : q11EdgeS000G026082F00LogY = N3.frac (60911409555) (2259934665107) := rfl
  have hInt2 : (2259934665107 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2259934665107 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5107304690552288243321449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (60911409555 : Int) * (60911409555 : Int) * (5107304690552288243321449 : Int) = (3710199813976945298025 : Int) * 2259934665107 * 2259934665107 := rfl
  have hBridge6 : (q11EdgeS000G026082F00LogY * q11EdgeS000G026082F00LogY) = N3.frac (3710199813976945298025) (5107304690552288243321449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G026082F00LogY ^ 2) = (q11EdgeS000G026082F00LogY * q11EdgeS000G026082F00LogY) := pow_two q11EdgeS000G026082F00LogY
  have hBridge8 : (q11EdgeS000G026082F00LogY ^ 2) = N3.frac (3710199813976945298025) (5107304690552288243321449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G026082F00LogH2 = N3.frac (1466200655373546281622261600444477769339562109453331792158991972622393154464) (7327199097827103104252283145506767483876748782366647052074261000552355501695) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G026082F00LogH3 = N3.frac (41013198548469794470905211017476142671962571282273) (286930173223511452481000193757329832615466978055611) := rfl
  have hInt19 : (5107304690552288243321449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (286930173223511452481000193757329832615466978055611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1465439819565420620850456629101353496775349756473329410414852200110471100339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3710199813976945298025 : Int) * (41013198548469794470905211017476142671962571282273 : Int) * (1465439819565420620850456629101353496775349756473329410414852200110471100339 : Int) = (152167161625132154360994268624854512842470596000476348827954502384410825 : Int) * 5107304690552288243321449 * 286930173223511452481000193757329832615466978055611 := rfl
  have hBridge23 : ((q11EdgeS000G026082F00LogY ^ 2) * q11EdgeS000G026082F00LogH3) = N3.frac (152167161625132154360994268624854512842470596000476348827954502384410825) (1465439819565420620850456629101353496775349756473329410414852200110471100339) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1465439819565420620850456629101353496775349756473329410414852200110471100339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (7327199097827103104252283145506767483876748782366647052074261000552355501695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1465439819565420620850456629101353496775349756473329410414852200110471100339 + (152167161625132154360994268624854512842470596000476348827954502384410825 : Int) * 5) * (7327199097827103104252283145506767483876748782366647052074261000552355501695 : Int) = (1466200655373546281622261600444477769339562109453331792158991972622393154464 : Int) * 5 * 1465439819565420620850456629101353496775349756473329410414852200110471100339 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G026082F00LogY ^ 2) * q11EdgeS000G026082F00LogH3)) = N3.frac (1466200655373546281622261600444477769339562109453331792158991972622393154464) (7327199097827103104252283145506767483876748782366647052074261000552355501695) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (7327199097827103104252283145506767483876748782366647052074261000552355501695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7327199097827103104252283145506767483876748782366647052074261000552355501695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1466200655373546281622261600444477769339562109453331792158991972622393154464 : Int) * 7327199097827103104252283145506767483876748782366647052074261000552355501695 = (1466200655373546281622261600444477769339562109453331792158991972622393154464 : Int) * 7327199097827103104252283145506767483876748782366647052074261000552355501695 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G026082F00LogY ^ 2) * q11EdgeS000G026082F00LogH3)) = q11EdgeS000G026082F00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G026082F00LogY ^ 2) 2 3 q11EdgeS000G026082F00LogH3 q11EdgeS000G026082F00LogH2 q11EdgeS000G026082F00LogH3_exact hBridge32
theorem q11EdgeS000G026082F00LogH1_exact : hsum (q11EdgeS000G026082F00LogY ^ 2) 1 5 = q11EdgeS000G026082F00LogH1 := by
  have hBridge1 : q11EdgeS000G026082F00LogY = N3.frac (60911409555) (2259934665107) := rfl
  have hInt2 : (2259934665107 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2259934665107 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5107304690552288243321449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (60911409555 : Int) * (60911409555 : Int) * (5107304690552288243321449 : Int) = (3710199813976945298025 : Int) * 2259934665107 * 2259934665107 := rfl
  have hBridge6 : (q11EdgeS000G026082F00LogY * q11EdgeS000G026082F00LogY) = N3.frac (3710199813976945298025) (5107304690552288243321449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G026082F00LogY ^ 2) = (q11EdgeS000G026082F00LogY * q11EdgeS000G026082F00LogY) := pow_two q11EdgeS000G026082F00LogY
  have hBridge8 : (q11EdgeS000G026082F00LogY ^ 2) = N3.frac (3710199813976945298025) (5107304690552288243321449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G026082F00LogH1 = N3.frac (7487711602627863566350606345145730013860335538817855358340744745456234704006284792353598970513351371) (22453342992565715047000008819767657850043473936751674661874345602763602371668926814075441517329613633) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G026082F00LogH2 = N3.frac (1466200655373546281622261600444477769339562109453331792158991972622393154464) (7327199097827103104252283145506767483876748782366647052074261000552355501695) := rfl
  have hInt19 : (5107304690552288243321449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (7327199097827103104252283145506767483876748782366647052074261000552355501695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (7484447664188571682333336273255885950014491312250558220624781867587867457222975604691813839109871211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3710199813976945298025 : Int) * (1466200655373546281622261600444477769339562109453331792158991972622393154464 : Int) * (7484447664188571682333336273255885950014491312250558220624781867587867457222975604691813839109871211 : Int) = (1087979479763961339090023963281354615281408855765712571987625956122415594436395887261710467826720 : Int) * 5107304690552288243321449 * 7327199097827103104252283145506767483876748782366647052074261000552355501695 := rfl
  have hBridge23 : ((q11EdgeS000G026082F00LogY ^ 2) * q11EdgeS000G026082F00LogH2) = N3.frac (1087979479763961339090023963281354615281408855765712571987625956122415594436395887261710467826720) (7484447664188571682333336273255885950014491312250558220624781867587867457222975604691813839109871211) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7484447664188571682333336273255885950014491312250558220624781867587867457222975604691813839109871211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (22453342992565715047000008819767657850043473936751674661874345602763602371668926814075441517329613633 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 7484447664188571682333336273255885950014491312250558220624781867587867457222975604691813839109871211 + (1087979479763961339090023963281354615281408855765712571987625956122415594436395887261710467826720 : Int) * 3) * (22453342992565715047000008819767657850043473936751674661874345602763602371668926814075441517329613633 : Int) = (7487711602627863566350606345145730013860335538817855358340744745456234704006284792353598970513351371 : Int) * 3 * 7484447664188571682333336273255885950014491312250558220624781867587867457222975604691813839109871211 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G026082F00LogY ^ 2) * q11EdgeS000G026082F00LogH2)) = N3.frac (7487711602627863566350606345145730013860335538817855358340744745456234704006284792353598970513351371) (22453342992565715047000008819767657850043473936751674661874345602763602371668926814075441517329613633) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (22453342992565715047000008819767657850043473936751674661874345602763602371668926814075441517329613633 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (22453342992565715047000008819767657850043473936751674661874345602763602371668926814075441517329613633 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (7487711602627863566350606345145730013860335538817855358340744745456234704006284792353598970513351371 : Int) * 22453342992565715047000008819767657850043473936751674661874345602763602371668926814075441517329613633 = (7487711602627863566350606345145730013860335538817855358340744745456234704006284792353598970513351371 : Int) * 22453342992565715047000008819767657850043473936751674661874345602763602371668926814075441517329613633 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G026082F00LogY ^ 2) * q11EdgeS000G026082F00LogH2)) = q11EdgeS000G026082F00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G026082F00LogY ^ 2) 1 4 q11EdgeS000G026082F00LogH2 q11EdgeS000G026082F00LogH1 q11EdgeS000G026082F00LogH2_exact hBridge32
theorem q11EdgeS000G026082F00LogH0_exact : hsum (q11EdgeS000G026082F00LogY ^ 2) 0 6 = q11EdgeS000G026082F00LogH0 := by
  have hBridge1 : q11EdgeS000G026082F00LogY = N3.frac (60911409555) (2259934665107) := rfl
  have hInt2 : (2259934665107 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2259934665107 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5107304690552288243321449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (60911409555 : Int) * (60911409555 : Int) * (5107304690552288243321449 : Int) = (3710199813976945298025 : Int) * 2259934665107 * 2259934665107 := rfl
  have hBridge6 : (q11EdgeS000G026082F00LogY * q11EdgeS000G026082F00LogY) = N3.frac (3710199813976945298025) (5107304690552288243321449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G026082F00LogY ^ 2) = (q11EdgeS000G026082F00LogY * q11EdgeS000G026082F00LogY) := pow_two q11EdgeS000G026082F00LogY
  have hBridge8 : (q11EdgeS000G026082F00LogY ^ 2) = N3.frac (3710199813976945298025) (5107304690552288243321449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G026082F00LogH0 = N3.frac (38234614963568470621720139671167823736490703784646813047467927818429543946291034628273865698726128214993306242802628976352164) (38225354661503409650268266984068092492013146799465250969442836555828171280743255154218894087296723368073933911847501263904739) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G026082F00LogH1 = N3.frac (7487711602627863566350606345145730013860335538817855358340744745456234704006284792353598970513351371) (22453342992565715047000008819767657850043473936751674661874345602763602371668926814075441517329613633) := rfl
  have hInt19 : (5107304690552288243321449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (22453342992565715047000008819767657850043473936751674661874345602763602371668926814075441517329613633 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (38225354661503409650268266984068092492013146799465250969442836555828171280743255154218894087296723368073933911847501263904739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3710199813976945298025 : Int) * (7487711602627863566350606345145730013860335538817855358340744745456234704006284792353598970513351371 : Int) * (38225354661503409650268266984068092492013146799465250969442836555828171280743255154218894087296723368073933911847501263904739 : Int) = (9260302065060971451872687099731244477556985181562078025091262601372665547779474054971611429404846919372330955127712447425 : Int) * 5107304690552288243321449 * 22453342992565715047000008819767657850043473936751674661874345602763602371668926814075441517329613633 := rfl
  have hBridge23 : ((q11EdgeS000G026082F00LogY ^ 2) * q11EdgeS000G026082F00LogH1) = N3.frac (9260302065060971451872687099731244477556985181562078025091262601372665547779474054971611429404846919372330955127712447425) (38225354661503409650268266984068092492013146799465250969442836555828171280743255154218894087296723368073933911847501263904739) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (38225354661503409650268266984068092492013146799465250969442836555828171280743255154218894087296723368073933911847501263904739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (38225354661503409650268266984068092492013146799465250969442836555828171280743255154218894087296723368073933911847501263904739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 38225354661503409650268266984068092492013146799465250969442836555828171280743255154218894087296723368073933911847501263904739 + (9260302065060971451872687099731244477556985181562078025091262601372665547779474054971611429404846919372330955127712447425 : Int) * 1) * (38225354661503409650268266984068092492013146799465250969442836555828171280743255154218894087296723368073933911847501263904739 : Int) = (38234614963568470621720139671167823736490703784646813047467927818429543946291034628273865698726128214993306242802628976352164 : Int) * 1 * 38225354661503409650268266984068092492013146799465250969442836555828171280743255154218894087296723368073933911847501263904739 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G026082F00LogY ^ 2) * q11EdgeS000G026082F00LogH1)) = N3.frac (38234614963568470621720139671167823736490703784646813047467927818429543946291034628273865698726128214993306242802628976352164) (38225354661503409650268266984068092492013146799465250969442836555828171280743255154218894087296723368073933911847501263904739) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (38225354661503409650268266984068092492013146799465250969442836555828171280743255154218894087296723368073933911847501263904739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (38225354661503409650268266984068092492013146799465250969442836555828171280743255154218894087296723368073933911847501263904739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (38234614963568470621720139671167823736490703784646813047467927818429543946291034628273865698726128214993306242802628976352164 : Int) * 38225354661503409650268266984068092492013146799465250969442836555828171280743255154218894087296723368073933911847501263904739 = (38234614963568470621720139671167823736490703784646813047467927818429543946291034628273865698726128214993306242802628976352164 : Int) * 38225354661503409650268266984068092492013146799465250969442836555828171280743255154218894087296723368073933911847501263904739 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G026082F00LogY ^ 2) * q11EdgeS000G026082F00LogH1)) = q11EdgeS000G026082F00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G026082F00LogY ^ 2) 0 5 q11EdgeS000G026082F00LogH1 q11EdgeS000G026082F00LogH0 q11EdgeS000G026082F00LogH1_exact hBridge32
theorem q11EdgeS000G026082F00LogP0_exact : (q11EdgeS000G026082F00LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G026082F00LogP0 := by
  have hBridge1 : q11EdgeS000G026082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G026082F00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G026082F00LogP1_exact : (q11EdgeS000G026082F00LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G026082F00LogP1 := by
  have hBridge1 : q11EdgeS000G026082F00LogP1 = N3.frac (3710199813976945298025) (5107304690552288243321449) := rfl
  have hBridge2 : q11EdgeS000G026082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G026082F00LogY = N3.frac (60911409555) (2259934665107) := rfl
  have hInt4 : (2259934665107 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2259934665107 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5107304690552288243321449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (60911409555 : Int) * (60911409555 : Int) * (5107304690552288243321449 : Int) = (3710199813976945298025 : Int) * 2259934665107 * 2259934665107 := rfl
  have hBridge8 : (q11EdgeS000G026082F00LogY * q11EdgeS000G026082F00LogY) = N3.frac (3710199813976945298025) (5107304690552288243321449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G026082F00LogY ^ 2) = (q11EdgeS000G026082F00LogY * q11EdgeS000G026082F00LogY) := pow_two q11EdgeS000G026082F00LogY
  have hBridge10 : (q11EdgeS000G026082F00LogY ^ 2) = N3.frac (3710199813976945298025) (5107304690552288243321449) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5107304690552288243321449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5107304690552288243321449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (3710199813976945298025 : Int) * (5107304690552288243321449 : Int) = (3710199813976945298025 : Int) * 1 * 5107304690552288243321449 := rfl
  have hBridge15 : (q11EdgeS000G026082F00LogP0 * (q11EdgeS000G026082F00LogY ^ 2)) = N3.frac (3710199813976945298025) (5107304690552288243321449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5107304690552288243321449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5107304690552288243321449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3710199813976945298025 : Int) * 5107304690552288243321449 = (3710199813976945298025 : Int) * 5107304690552288243321449 := rfl
  have hBridge19 : (q11EdgeS000G026082F00LogP0 * (q11EdgeS000G026082F00LogY ^ 2)) = q11EdgeS000G026082F00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G026082F00LogY ^ 2) 0 q11EdgeS000G026082F00LogP0 q11EdgeS000G026082F00LogP1 q11EdgeS000G026082F00LogP0_exact hBridge19
theorem q11EdgeS000G026082F00LogP2_exact : (q11EdgeS000G026082F00LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G026082F00LogP2 := by
  have hBridge1 : q11EdgeS000G026082F00LogP2 = N3.frac (13765582659634559494041590653983156068900625) (26084561202137404771000017614302712055951543459601) := rfl
  have hBridge2 : q11EdgeS000G026082F00LogP1 = N3.frac (3710199813976945298025) (5107304690552288243321449) := rfl
  have hBridge3 : q11EdgeS000G026082F00LogY = N3.frac (60911409555) (2259934665107) := rfl
  have hInt4 : (2259934665107 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2259934665107 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5107304690552288243321449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (60911409555 : Int) * (60911409555 : Int) * (5107304690552288243321449 : Int) = (3710199813976945298025 : Int) * 2259934665107 * 2259934665107 := rfl
  have hBridge8 : (q11EdgeS000G026082F00LogY * q11EdgeS000G026082F00LogY) = N3.frac (3710199813976945298025) (5107304690552288243321449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G026082F00LogY ^ 2) = (q11EdgeS000G026082F00LogY * q11EdgeS000G026082F00LogY) := pow_two q11EdgeS000G026082F00LogY
  have hBridge10 : (q11EdgeS000G026082F00LogY ^ 2) = N3.frac (3710199813976945298025) (5107304690552288243321449) := hBridge9.trans hBridge8
  have hInt11 : (5107304690552288243321449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5107304690552288243321449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (26084561202137404771000017614302712055951543459601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3710199813976945298025 : Int) * (3710199813976945298025 : Int) * (26084561202137404771000017614302712055951543459601 : Int) = (13765582659634559494041590653983156068900625 : Int) * 5107304690552288243321449 * 5107304690552288243321449 := rfl
  have hBridge15 : (q11EdgeS000G026082F00LogP1 * (q11EdgeS000G026082F00LogY ^ 2)) = N3.frac (13765582659634559494041590653983156068900625) (26084561202137404771000017614302712055951543459601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (26084561202137404771000017614302712055951543459601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (26084561202137404771000017614302712055951543459601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (13765582659634559494041590653983156068900625 : Int) * 26084561202137404771000017614302712055951543459601 = (13765582659634559494041590653983156068900625 : Int) * 26084561202137404771000017614302712055951543459601 := rfl
  have hBridge19 : (q11EdgeS000G026082F00LogP1 * (q11EdgeS000G026082F00LogY ^ 2)) = q11EdgeS000G026082F00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G026082F00LogY ^ 2) 1 q11EdgeS000G026082F00LogP1 q11EdgeS000G026082F00LogP2 q11EdgeS000G026082F00LogP1_exact hBridge19
theorem q11EdgeS000G026082F00LogP3_exact : (q11EdgeS000G026082F00LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G026082F00LogP3 := by
  have hBridge1 : q11EdgeS000G026082F00LogP3 = N3.frac (51073062223060406537034941121126908345185543049645333524733765625) (133221801778674601895496057191032136070486341497575400946804745464588281849) := rfl
  have hBridge2 : q11EdgeS000G026082F00LogP2 = N3.frac (13765582659634559494041590653983156068900625) (26084561202137404771000017614302712055951543459601) := rfl
  have hBridge3 : q11EdgeS000G026082F00LogY = N3.frac (60911409555) (2259934665107) := rfl
  have hInt4 : (2259934665107 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2259934665107 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5107304690552288243321449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (60911409555 : Int) * (60911409555 : Int) * (5107304690552288243321449 : Int) = (3710199813976945298025 : Int) * 2259934665107 * 2259934665107 := rfl
  have hBridge8 : (q11EdgeS000G026082F00LogY * q11EdgeS000G026082F00LogY) = N3.frac (3710199813976945298025) (5107304690552288243321449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G026082F00LogY ^ 2) = (q11EdgeS000G026082F00LogY * q11EdgeS000G026082F00LogY) := pow_two q11EdgeS000G026082F00LogY
  have hBridge10 : (q11EdgeS000G026082F00LogY ^ 2) = N3.frac (3710199813976945298025) (5107304690552288243321449) := hBridge9.trans hBridge8
  have hInt11 : (26084561202137404771000017614302712055951543459601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5107304690552288243321449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (133221801778674601895496057191032136070486341497575400946804745464588281849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (13765582659634559494041590653983156068900625 : Int) * (3710199813976945298025 : Int) * (133221801778674601895496057191032136070486341497575400946804745464588281849 : Int) = (51073062223060406537034941121126908345185543049645333524733765625 : Int) * 26084561202137404771000017614302712055951543459601 * 5107304690552288243321449 := rfl
  have hBridge15 : (q11EdgeS000G026082F00LogP2 * (q11EdgeS000G026082F00LogY ^ 2)) = N3.frac (51073062223060406537034941121126908345185543049645333524733765625) (133221801778674601895496057191032136070486341497575400946804745464588281849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (133221801778674601895496057191032136070486341497575400946804745464588281849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (133221801778674601895496057191032136070486341497575400946804745464588281849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (51073062223060406537034941121126908345185543049645333524733765625 : Int) * 133221801778674601895496057191032136070486341497575400946804745464588281849 = (51073062223060406537034941121126908345185543049645333524733765625 : Int) * 133221801778674601895496057191032136070486341497575400946804745464588281849 := rfl
  have hBridge19 : (q11EdgeS000G026082F00LogP2 * (q11EdgeS000G026082F00LogY ^ 2)) = q11EdgeS000G026082F00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G026082F00LogY ^ 2) 2 q11EdgeS000G026082F00LogP2 q11EdgeS000G026082F00LogP3 q11EdgeS000G026082F00LogP2_exact hBridge19
theorem q11EdgeS000G026082F00LogP4_exact : (q11EdgeS000G026082F00LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G026082F00LogP4 := by
  have hBridge1 : q11EdgeS000G026082F00LogP4 = N3.frac (189491265959231672615968134013972324444993196370231716088347075827532380492296125390625) (680404333108051971121212388477807813637681028386414383693161987962533405202088691335619439919079201) := rfl
  have hBridge2 : q11EdgeS000G026082F00LogP3 = N3.frac (51073062223060406537034941121126908345185543049645333524733765625) (133221801778674601895496057191032136070486341497575400946804745464588281849) := rfl
  have hBridge3 : q11EdgeS000G026082F00LogY = N3.frac (60911409555) (2259934665107) := rfl
  have hInt4 : (2259934665107 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2259934665107 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5107304690552288243321449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (60911409555 : Int) * (60911409555 : Int) * (5107304690552288243321449 : Int) = (3710199813976945298025 : Int) * 2259934665107 * 2259934665107 := rfl
  have hBridge8 : (q11EdgeS000G026082F00LogY * q11EdgeS000G026082F00LogY) = N3.frac (3710199813976945298025) (5107304690552288243321449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G026082F00LogY ^ 2) = (q11EdgeS000G026082F00LogY * q11EdgeS000G026082F00LogY) := pow_two q11EdgeS000G026082F00LogY
  have hBridge10 : (q11EdgeS000G026082F00LogY ^ 2) = N3.frac (3710199813976945298025) (5107304690552288243321449) := hBridge9.trans hBridge8
  have hInt11 : (133221801778674601895496057191032136070486341497575400946804745464588281849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5107304690552288243321449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (680404333108051971121212388477807813637681028386414383693161987962533405202088691335619439919079201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (51073062223060406537034941121126908345185543049645333524733765625 : Int) * (3710199813976945298025 : Int) * (680404333108051971121212388477807813637681028386414383693161987962533405202088691335619439919079201 : Int) = (189491265959231672615968134013972324444993196370231716088347075827532380492296125390625 : Int) * 133221801778674601895496057191032136070486341497575400946804745464588281849 * 5107304690552288243321449 := rfl
  have hBridge15 : (q11EdgeS000G026082F00LogP3 * (q11EdgeS000G026082F00LogY ^ 2)) = N3.frac (189491265959231672615968134013972324444993196370231716088347075827532380492296125390625) (680404333108051971121212388477807813637681028386414383693161987962533405202088691335619439919079201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (680404333108051971121212388477807813637681028386414383693161987962533405202088691335619439919079201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (680404333108051971121212388477807813637681028386414383693161987962533405202088691335619439919079201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (189491265959231672615968134013972324444993196370231716088347075827532380492296125390625 : Int) * 680404333108051971121212388477807813637681028386414383693161987962533405202088691335619439919079201 = (189491265959231672615968134013972324444993196370231716088347075827532380492296125390625 : Int) * 680404333108051971121212388477807813637681028386414383693161987962533405202088691335619439919079201 := rfl
  have hBridge19 : (q11EdgeS000G026082F00LogP3 * (q11EdgeS000G026082F00LogY ^ 2)) = q11EdgeS000G026082F00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G026082F00LogY ^ 2) 3 q11EdgeS000G026082F00LogP3 q11EdgeS000G026082F00LogP4 q11EdgeS000G026082F00LogP3_exact hBridge19
theorem q11EdgeS000G026082F00LogP5_exact : (q11EdgeS000G026082F00LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G026082F00LogP5 := by
  have hBridge1 : q11EdgeS000G026082F00LogP5 = N3.frac (703050459712197218659118315536425277601172417978121862744667784326644879577927827325305361389421910166015625) (3475032241954855422751660634915281135637558799951386451767530595984379207340295923110808553390611215279448537440681933082249) := rfl
  have hBridge2 : q11EdgeS000G026082F00LogP4 = N3.frac (189491265959231672615968134013972324444993196370231716088347075827532380492296125390625) (680404333108051971121212388477807813637681028386414383693161987962533405202088691335619439919079201) := rfl
  have hBridge3 : q11EdgeS000G026082F00LogY = N3.frac (60911409555) (2259934665107) := rfl
  have hInt4 : (2259934665107 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2259934665107 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5107304690552288243321449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (60911409555 : Int) * (60911409555 : Int) * (5107304690552288243321449 : Int) = (3710199813976945298025 : Int) * 2259934665107 * 2259934665107 := rfl
  have hBridge8 : (q11EdgeS000G026082F00LogY * q11EdgeS000G026082F00LogY) = N3.frac (3710199813976945298025) (5107304690552288243321449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G026082F00LogY ^ 2) = (q11EdgeS000G026082F00LogY * q11EdgeS000G026082F00LogY) := pow_two q11EdgeS000G026082F00LogY
  have hBridge10 : (q11EdgeS000G026082F00LogY ^ 2) = N3.frac (3710199813976945298025) (5107304690552288243321449) := hBridge9.trans hBridge8
  have hInt11 : (680404333108051971121212388477807813637681028386414383693161987962533405202088691335619439919079201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5107304690552288243321449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3475032241954855422751660634915281135637558799951386451767530595984379207340295923110808553390611215279448537440681933082249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (189491265959231672615968134013972324444993196370231716088347075827532380492296125390625 : Int) * (3710199813976945298025 : Int) * (3475032241954855422751660634915281135637558799951386451767530595984379207340295923110808553390611215279448537440681933082249 : Int) = (703050459712197218659118315536425277601172417978121862744667784326644879577927827325305361389421910166015625 : Int) * 680404333108051971121212388477807813637681028386414383693161987962533405202088691335619439919079201 * 5107304690552288243321449 := rfl
  have hBridge15 : (q11EdgeS000G026082F00LogP4 * (q11EdgeS000G026082F00LogY ^ 2)) = N3.frac (703050459712197218659118315536425277601172417978121862744667784326644879577927827325305361389421910166015625) (3475032241954855422751660634915281135637558799951386451767530595984379207340295923110808553390611215279448537440681933082249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3475032241954855422751660634915281135637558799951386451767530595984379207340295923110808553390611215279448537440681933082249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3475032241954855422751660634915281135637558799951386451767530595984379207340295923110808553390611215279448537440681933082249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (703050459712197218659118315536425277601172417978121862744667784326644879577927827325305361389421910166015625 : Int) * 3475032241954855422751660634915281135637558799951386451767530595984379207340295923110808553390611215279448537440681933082249 = (703050459712197218659118315536425277601172417978121862744667784326644879577927827325305361389421910166015625 : Int) * 3475032241954855422751660634915281135637558799951386451767530595984379207340295923110808553390611215279448537440681933082249 := rfl
  have hBridge19 : (q11EdgeS000G026082F00LogP4 * (q11EdgeS000G026082F00LogY ^ 2)) = q11EdgeS000G026082F00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G026082F00LogY ^ 2) 4 q11EdgeS000G026082F00LogP4 q11EdgeS000G026082F00LogP5 q11EdgeS000G026082F00LogP4_exact hBridge19
theorem q11EdgeS000G026082F00LogP6_exact : (q11EdgeS000G026082F00LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G026082F00LogP6 := by
  have hBridge1 : q11EdgeS000G026082F00LogP6 = N3.frac (2608457684840599995378326652558628493299811974332406318217524211284699776166045849697443179473191776182773086939681036992431640625) (17748048469156467321286132691885876294887953830827682037318665150135782033226752384507999364719246396212845835346075404921633867903418641405862858801) := rfl
  have hBridge2 : q11EdgeS000G026082F00LogP5 = N3.frac (703050459712197218659118315536425277601172417978121862744667784326644879577927827325305361389421910166015625) (3475032241954855422751660634915281135637558799951386451767530595984379207340295923110808553390611215279448537440681933082249) := rfl
  have hBridge3 : q11EdgeS000G026082F00LogY = N3.frac (60911409555) (2259934665107) := rfl
  have hInt4 : (2259934665107 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2259934665107 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5107304690552288243321449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (60911409555 : Int) * (60911409555 : Int) * (5107304690552288243321449 : Int) = (3710199813976945298025 : Int) * 2259934665107 * 2259934665107 := rfl
  have hBridge8 : (q11EdgeS000G026082F00LogY * q11EdgeS000G026082F00LogY) = N3.frac (3710199813976945298025) (5107304690552288243321449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G026082F00LogY ^ 2) = (q11EdgeS000G026082F00LogY * q11EdgeS000G026082F00LogY) := pow_two q11EdgeS000G026082F00LogY
  have hBridge10 : (q11EdgeS000G026082F00LogY ^ 2) = N3.frac (3710199813976945298025) (5107304690552288243321449) := hBridge9.trans hBridge8
  have hInt11 : (3475032241954855422751660634915281135637558799951386451767530595984379207340295923110808553390611215279448537440681933082249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5107304690552288243321449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (17748048469156467321286132691885876294887953830827682037318665150135782033226752384507999364719246396212845835346075404921633867903418641405862858801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (703050459712197218659118315536425277601172417978121862744667784326644879577927827325305361389421910166015625 : Int) * (3710199813976945298025 : Int) * (17748048469156467321286132691885876294887953830827682037318665150135782033226752384507999364719246396212845835346075404921633867903418641405862858801 : Int) = (2608457684840599995378326652558628493299811974332406318217524211284699776166045849697443179473191776182773086939681036992431640625 : Int) * 3475032241954855422751660634915281135637558799951386451767530595984379207340295923110808553390611215279448537440681933082249 * 5107304690552288243321449 := rfl
  have hBridge15 : (q11EdgeS000G026082F00LogP5 * (q11EdgeS000G026082F00LogY ^ 2)) = N3.frac (2608457684840599995378326652558628493299811974332406318217524211284699776166045849697443179473191776182773086939681036992431640625) (17748048469156467321286132691885876294887953830827682037318665150135782033226752384507999364719246396212845835346075404921633867903418641405862858801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (17748048469156467321286132691885876294887953830827682037318665150135782033226752384507999364719246396212845835346075404921633867903418641405862858801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (17748048469156467321286132691885876294887953830827682037318665150135782033226752384507999364719246396212845835346075404921633867903418641405862858801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2608457684840599995378326652558628493299811974332406318217524211284699776166045849697443179473191776182773086939681036992431640625 : Int) * 17748048469156467321286132691885876294887953830827682037318665150135782033226752384507999364719246396212845835346075404921633867903418641405862858801 = (2608457684840599995378326652558628493299811974332406318217524211284699776166045849697443179473191776182773086939681036992431640625 : Int) * 17748048469156467321286132691885876294887953830827682037318665150135782033226752384507999364719246396212845835346075404921633867903418641405862858801 := rfl
  have hBridge19 : (q11EdgeS000G026082F00LogP5 * (q11EdgeS000G026082F00LogY ^ 2)) = q11EdgeS000G026082F00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G026082F00LogY ^ 2) 5 q11EdgeS000G026082F00LogP5 q11EdgeS000G026082F00LogP6 q11EdgeS000G026082F00LogP5_exact hBridge19
def q11EdgeS000G026082F00LogPositive : QI := ⟨((2345654193523 : Rat) / 1099511627776), ((2345654193525 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G026082F00LogPositive_exact : logPos q11EdgeS000G026082F00LogArgument q11EdgeS000G026082F00LogK = q11EdgeS000G026082F00LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G026082F00LogArgument q11EdgeS000G026082F00LogK q11EdgeS000G026082F00LogDown q11EdgeS000G026082F00LogUp q11EdgeS000G026082F00LogY q11EdgeS000G026082F00LogH0 q11EdgeS000G026082F00LogP6 q11EdgeS000G026082F00LogPositive
    q11EdgeS000G026082F00LogDown_exact q11EdgeS000G026082F00LogUp_exact q11EdgeS000G026082F00LogY_exact q11EdgeS000G026082F00LogH0_exact q11EdgeS000G026082F00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G026082F00LogDown = N3.frac (1160423037331) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G026082F00LogUp = N3.frac (290105759333) (274877906944) := rfl
  have hBridge6 : q11EdgeS000G026082F00LogY = N3.frac (60911409555) (2259934665107) := rfl
  have hBridge7 : q11EdgeS000G026082F00LogH0 = N3.frac (38234614963568470621720139671167823736490703784646813047467927818429543946291034628273865698726128214993306242802628976352164) (38225354661503409650268266984068092492013146799465250969442836555828171280743255154218894087296723368073933911847501263904739) := rfl
  have hBridge8 : q11EdgeS000G026082F00LogP6 = N3.frac (2608457684840599995378326652558628493299811974332406318217524211284699776166045849697443179473191776182773086939681036992431640625) (17748048469156467321286132691885876294887953830827682037318665150135782033226752384507999364719246396212845835346075404921633867903418641405862858801) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1160423037331 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1160423037330 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G026082F00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2259934665107 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2259934665106 rfl
  have hInt15 : (0 : Int) * 2259934665107 ≤ (60911409555 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 60911409555 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS000G026082F00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2259934665107 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (38225354661503409650268266984068092492013146799465250969442836555828171280743255154218894087296723368073933911847501263904739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (86386804085541009433117647939349189510422031984490730836311503922175675572382743614998728047346822947766586930687133228497315559115242073 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (60911409555 : Int) * (38234614963568470621720139671167823736490703784646813047467927818429543946291034628273865698726128214993306242802628976352164 : Int) * (86386804085541009433117647939349189510422031984490730836311503922175675572382743614998728047346822947766586930687133228497315559115242073 : Int) = (2328924291223650518324580906102306336751435656676810550559836607075539628224404133467476616278173437482898368138889204609297071314527020 : Int) * 2259934665107 * 38225354661503409650268266984068092492013146799465250969442836555828171280743255154218894087296723368073933911847501263904739 := rfl
  have hBridge21 : (q11EdgeS000G026082F00LogY * q11EdgeS000G026082F00LogH0) = N3.frac (2328924291223650518324580906102306336751435656676810550559836607075539628224404133467476616278173437482898368138889204609297071314527020) (86386804085541009433117647939349189510422031984490730836311503922175675572382743614998728047346822947766586930687133228497315559115242073) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (86386804085541009433117647939349189510422031984490730836311503922175675572382743614998728047346822947766586930687133228497315559115242073 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (86386804085541009433117647939349189510422031984490730836311503922175675572382743614998728047346822947766586930687133228497315559115242073 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (2328924291223650518324580906102306336751435656676810550559836607075539628224404133467476616278173437482898368138889204609297071314527020 : Int) * (86386804085541009433117647939349189510422031984490730836311503922175675572382743614998728047346822947766586930687133228497315559115242073 : Int) = (4657848582447301036649161812204612673502871313353621101119673214151079256448808266934953232556346874965796736277778409218594142629054040 : Int) * 1 * 86386804085541009433117647939349189510422031984490730836311503922175675572382743614998728047346822947766586930687133228497315559115242073 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS000G026082F00LogY * q11EdgeS000G026082F00LogH0)) = N3.frac (4657848582447301036649161812204612673502871313353621101119673214151079256448808266934953232556346874965796736277778409218594142629054040) (86386804085541009433117647939349189510422031984490730836311503922175675572382743614998728047346822947766586930687133228497315559115242073) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2259934665107 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (17748048469156467321286132691885876294887953830827682037318665150135782033226752384507999364719246396212845835346075404921633867903418641405862858801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (40109429973445924994513965657560272260750837916760035337632837002312380444837848196676299239269358855502694385994252583668342054839581483585979603470807562556707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (60911409555 : Int) * (2608457684840599995378326652558628493299811974332406318217524211284699776166045849697443179473191776182773086939681036992431640625 : Int) * (40109429973445924994513965657560272260750837916760035337632837002312380444837848196676299239269358855502694385994252583668342054839581483585979603470807562556707 : Int) = (158884834348212901210420361904570808804477420573054348957617274811690700771266846435828934341232953422126786034214533225313109097449951171875 : Int) * 2259934665107 * 17748048469156467321286132691885876294887953830827682037318665150135782033226752384507999364719246396212845835346075404921633867903418641405862858801 := rfl
  have hBridge31 : (q11EdgeS000G026082F00LogY * q11EdgeS000G026082F00LogP6) = N3.frac (158884834348212901210420361904570808804477420573054348957617274811690700771266846435828934341232953422126786034214533225313109097449951171875) (40109429973445924994513965657560272260750837916760035337632837002312380444837848196676299239269358855502694385994252583668342054839581483585979603470807562556707) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2259934665107 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2259934665107 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5107304690552288243321449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (60911409555 : Int) * (60911409555 : Int) * (5107304690552288243321449 : Int) = (3710199813976945298025 : Int) * 2259934665107 * 2259934665107 := rfl
  have hBridge36 : (q11EdgeS000G026082F00LogY * q11EdgeS000G026082F00LogY) = N3.frac (3710199813976945298025) (5107304690552288243321449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS000G026082F00LogY ^ 2) = (q11EdgeS000G026082F00LogY * q11EdgeS000G026082F00LogY) := pow_two q11EdgeS000G026082F00LogY
  have hBridge38 : (q11EdgeS000G026082F00LogY ^ 2) = N3.frac (3710199813976945298025) (5107304690552288243321449) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5107304690552288243321449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5107304690552288243321449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5107304690552288243321449 - (3710199813976945298025 : Int) * 1) * (5107304690552288243321449 : Int) = (5103594490738311298023424 : Int) * 1 * 5107304690552288243321449 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS000G026082F00LogY ^ 2)) = N3.frac (5103594490738311298023424) (5107304690552288243321449) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (40109429973445924994513965657560272260750837916760035337632837002312380444837848196676299239269358855502694385994252583668342054839581483585979603470807562556707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5107304690552288243321449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (40080292491223357988035296522792493201193177561697240884511952397341786321405776469848729930476920115877316307098513821582613505944274342499024454196141471301632 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5103594490738311298023424 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (158884834348212901210420361904570808804477420573054348957617274811690700771266846435828934341232953422126786034214533225313109097449951171875 : Int) * 5107304690552288243321449 * (40080292491223357988035296522792493201193177561697240884511952397341786321405776469848729930476920115877316307098513821582613505944274342499024454196141471301632 : Int) = (158884834348212901210420361904570808804477420573054348957617274811690700771266846435828934341232953422126786034214533225313109097449951171875 : Int) * 40109429973445924994513965657560272260750837916760035337632837002312380444837848196676299239269358855502694385994252583668342054839581483585979603470807562556707 * (5103594490738311298023424 : Int) := rfl
  have hBridge49 : ((q11EdgeS000G026082F00LogY * q11EdgeS000G026082F00LogP6) / ((1 : Rat) - (q11EdgeS000G026082F00LogY ^ 2))) = N3.frac (158884834348212901210420361904570808804477420573054348957617274811690700771266846435828934341232953422126786034214533225313109097449951171875) (40080292491223357988035296522792493201193177561697240884511952397341786321405776469848729930476920115877316307098513821582613505944274342499024454196141471301632) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (40080292491223357988035296522792493201193177561697240884511952397341786321405776469848729930476920115877316307098513821582613505944274342499024454196141471301632 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (20040146245611678994017648261396246600596588780848620442255976198670893160702888234924364965238460057938658153549256910791306752972137171249512227098070735650816 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (158884834348212901210420361904570808804477420573054348957617274811690700771266846435828934341232953422126786034214533225313109097449951171875 : Int) * (20040146245611678994017648261396246600596588780848620442255976198670893160702888234924364965238460057938658153549256910791306752972137171249512227098070735650816 : Int) = (158884834348212901210420361904570808804477420573054348957617274811690700771266846435828934341232953422126786034214533225313109097449951171875 : Int) * 1 * 40080292491223357988035296522792493201193177561697240884511952397341786321405776469848729930476920115877316307098513821582613505944274342499024454196141471301632 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS000G026082F00LogY * q11EdgeS000G026082F00LogP6) / ((1 : Rat) - (q11EdgeS000G026082F00LogY ^ 2)))) = N3.frac (158884834348212901210420361904570808804477420573054348957617274811690700771266846435828934341232953422126786034214533225313109097449951171875) (20040146245611678994017648261396246600596588780848620442255976198670893160702888234924364965238460057938658153549256910791306752972137171249512227098070735650816) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge60 : (q11EdgeS000G026082F00LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS000G026082F00LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS000G026082F00LogK : Rat) = N3.frac (3) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (3 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS000G026082F00LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((290105759333 : Int) * 1099511627776 - (1160423037331 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS000G026082F00LogUp - q11EdgeS000G026082F00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1160423037331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1160423037331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1160423037331 : Int) = (1 : Int) * 1099511627776 * (1160423037331 : Int) := rfl
  have hBridge76 : ((q11EdgeS000G026082F00LogUp - q11EdgeS000G026082F00LogDown) / q11EdgeS000G026082F00LogDown) = N3.frac (1) (1160423037331) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (86386804085541009433117647939349189510422031984490730836311503922175675572382743614998728047346822947766586930687133228497315559115242073 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (20040146245611678994017648261396246600596588780848620442255976198670893160702888234924364965238460057938658153549256910791306752972137171249512227098070735650816 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (220441608701728468934194130875358712606562476589334824864815738185379824767731770584168014617623060637325239689041826018704374282693508883744634498078778092158976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((4657848582447301036649161812204612673502871313353621101119673214151079256448808266934953232556346874965796736277778409218594142629054040 : Int) * 20040146245611678994017648261396246600596588780848620442255976198670893160702888234924364965238460057938658153549256910791306752972137171249512227098070735650816 - (158884834348212901210420361904570808804477420573054348957617274811690700771266846435828934341232953422126786034214533225313109097449951171875 : Int) * 86386804085541009433117647939349189510422031984490730836311503922175675572382743614998728047346822947766586930687133228497315559115242073) * (220441608701728468934194130875358712606562476589334824864815738185379824767731770584168014617623060637325239689041826018704374282693508883744634498078778092158976 : Int) = (11885885182035649257710858111192812987053732431480141126438400889773346424223098655818175235865661295779289635066884493303401033866160335068270784918793978025855 : Int) * 86386804085541009433117647939349189510422031984490730836311503922175675572382743614998728047346822947766586930687133228497315559115242073 * 20040146245611678994017648261396246600596588780848620442255976198670893160702888234924364965238460057938658153549256910791306752972137171249512227098070735650816 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS000G026082F00LogY * q11EdgeS000G026082F00LogH0)) - ((2 : Rat) * ((q11EdgeS000G026082F00LogY * q11EdgeS000G026082F00LogP6) / ((1 : Rat) - (q11EdgeS000G026082F00LogY ^ 2))))) = N3.frac (11885885182035649257710858111192812987053732431480141126438400889773346424223098655818175235865661295779289635066884493303401033866160335068270784918793978025855) (220441608701728468934194130875358712606562476589334824864815738185379824767731770584168014617623060637325239689041826018704374282693508883744634498078778092158976) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS000G026082F00LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (220441608701728468934194130875358712606562476589334824864815738185379824767731770584168014617623060637325239689041826018704374282693508883744634498078778092158976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (105114750243057474581811013639144283583909261984507954056175107090654289611688504497608191784678964918768520206948197373726069585177187387344662903823269888000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((11885885182035649257710858111192812987053732431480141126438400889773346424223098655818175235865661295779289635066884493303401033866160335068270784918793978025855 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 220441608701728468934194130875358712606562476589334824864815738185379824767731770584168014617623060637325239689041826018704374282693508883744634498078778092158976) * (105114750243057474581811013639144283583909261984507954056175107090654289611688504497608191784678964918768520206948197373726069585177187387344662903823269888000000000000000000000 : Int) = (224247610011644855374663077296178482463696386828739981906238485990354841169775342103003325692233048919063014232560178749505394124937559155372847219752473007308988404669168602763 : Int) * 220441608701728468934194130875358712606562476589334824864815738185379824767731770584168014617623060637325239689041826018704374282693508883744634498078778092158976 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS000G026082F00LogY * q11EdgeS000G026082F00LogH0)) - ((2 : Rat) * ((q11EdgeS000G026082F00LogY * q11EdgeS000G026082F00LogP6) / ((1 : Rat) - (q11EdgeS000G026082F00LogY ^ 2))))) + ((q11EdgeS000G026082F00LogK : Rat) * L2.lo)) = N3.frac (224247610011644855374663077296178482463696386828739981906238485990354841169775342103003325692233048919063014232560178749505394124937559155372847219752473007308988404669168602763) (105114750243057474581811013639144283583909261984507954056175107090654289611688504497608191784678964918768520206948197373726069585177187387344662903823269888000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (86386804085541009433117647939349189510422031984490730836311503922175675572382743614998728047346822947766586930687133228497315559115242073 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (20040146245611678994017648261396246600596588780848620442255976198670893160702888234924364965238460057938658153549256910791306752972137171249512227098070735650816 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (220441608701728468934194130875358712606562476589334824864815738185379824767731770584168014617623060637325239689041826018704374282693508883744634498078778092158976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((4657848582447301036649161812204612673502871313353621101119673214151079256448808266934953232556346874965796736277778409218594142629054040 : Int) * 20040146245611678994017648261396246600596588780848620442255976198670893160702888234924364965238460057938658153549256910791306752972137171249512227098070735650816 + (158884834348212901210420361904570808804477420573054348957617274811690700771266846435828934341232953422126786034214533225313109097449951171875 : Int) * 86386804085541009433117647939349189510422031984490730836311503922175675572382743614998728047346822947766586930687133228497315559115242073) * (220441608701728468934194130875358712606562476589334824864815738185379824767731770584168014617623060637325239689041826018704374282693508883744634498078778092158976 : Int) = (11885885182035649261206324466853496813682980393380698920136904142380542101290678701675370652833531917367526190574009468590190326618880066025159185062692903807105 : Int) * 86386804085541009433117647939349189510422031984490730836311503922175675572382743614998728047346822947766586930687133228497315559115242073 * 20040146245611678994017648261396246600596588780848620442255976198670893160702888234924364965238460057938658153549256910791306752972137171249512227098070735650816 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS000G026082F00LogY * q11EdgeS000G026082F00LogH0)) + ((2 : Rat) * ((q11EdgeS000G026082F00LogY * q11EdgeS000G026082F00LogP6) / ((1 : Rat) - (q11EdgeS000G026082F00LogY ^ 2))))) = N3.frac (11885885182035649261206324466853496813682980393380698920136904142380542101290678701675370652833531917367526190574009468590190326618880066025159185062692903807105) (220441608701728468934194130875358712606562476589334824864815738185379824767731770584168014617623060637325239689041826018704374282693508883744634498078778092158976) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (220441608701728468934194130875358712606562476589334824864815738185379824767731770584168014617623060637325239689041826018704374282693508883744634498078778092158976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1160423037331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (220441608701728468934194130875358712606562476589334824864815738185379824767731770584168014617623060637325239689041826018704374282693508883744634498078778092158976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((11885885182035649261206324466853496813682980393380698920136904142380542101290678701675370652833531917367526190574009468590190326618880066025159185062692903807105 : Int) * 1160423037331 + (1 : Int) * 220441608701728468934194130875358712606562476589334824864815738185379824767731770584168014617623060637325239689041826018704374282693508883744634498078778092158976) * (220441608701728468934194130875358712606562476589334824864815738185379824767731770584168014617623060637325239689041826018704374282693508883744634498078778092158976 : Int) = (11885885182225615852363243671708315525859593032342039785944906020476975580261210672619416714719572161614541893168651289829917561703368189186857447794805925046401 : Int) * 220441608701728468934194130875358712606562476589334824864815738185379824767731770584168014617623060637325239689041826018704374282693508883744634498078778092158976 * 1160423037331 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS000G026082F00LogY * q11EdgeS000G026082F00LogH0)) + ((2 : Rat) * ((q11EdgeS000G026082F00LogY * q11EdgeS000G026082F00LogP6) / ((1 : Rat) - (q11EdgeS000G026082F00LogY ^ 2))))) + ((q11EdgeS000G026082F00LogUp - q11EdgeS000G026082F00LogDown) / q11EdgeS000G026082F00LogDown)) = N3.frac (11885885182225615852363243671708315525859593032342039785944906020476975580261210672619416714719572161614541893168651289829917561703368189186857447794805925046401) (220441608701728468934194130875358712606562476589334824864815738185379824767731770584168014617623060637325239689041826018704374282693508883744634498078778092158976) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS000G026082F00LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (220441608701728468934194130875358712606562476589334824864815738185379824767731770584168014617623060637325239689041826018704374282693508883744634498078778092158976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (105114750243057474581811013639144283583909261984507954056175107090654289611688504497608191784678964918768520206948197373726069585177187387344662903823269888000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((11885885182225615852363243671708315525859593032342039785944906020476975580261210672619416714719572161614541893168651289829917561703368189186857447794805925046401 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 220441608701728468934194130875358712606562476589334824864815738185379824767731770584168014617623060637325239689041826018704374282693508883744634498078778092158976) * (105114750243057474581811013639144283583909261984507954056175107090654289611688504497608191784678964918768520206948197373726069585177187387344662903823269888000000000000000000000 : Int) = (224247610011735438506125990040042869949967502605511515298823378530557760953669193970372682302129282562398240435503330213223089478876774497024143733178344128559036042367454818677 : Int) * 220441608701728468934194130875358712606562476589334824864815738185379824767731770584168014617623060637325239689041826018704374282693508883744634498078778092158976 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS000G026082F00LogY * q11EdgeS000G026082F00LogH0)) + ((2 : Rat) * ((q11EdgeS000G026082F00LogY * q11EdgeS000G026082F00LogP6) / ((1 : Rat) - (q11EdgeS000G026082F00LogY ^ 2))))) + ((q11EdgeS000G026082F00LogUp - q11EdgeS000G026082F00LogDown) / q11EdgeS000G026082F00LogDown)) + ((q11EdgeS000G026082F00LogK : Rat) * L2.hi)) = N3.frac (224247610011735438506125990040042869949967502605511515298823378530557760953669193970372682302129282562398240435503330213223089478876774497024143733178344128559036042367454818677) (105114750243057474581811013639144283583909261984507954056175107090654289611688504497608191784678964918768520206948197373726069585177187387344662903823269888000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (105114750243057474581811013639144283583909261984507954056175107090654289611688504497608191784678964918768520206948197373726069585177187387344662903823269888000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (2345654193523 : Int) * 105114750243057474581811013639144283583909261984507954056175107090654289611688504497608191784678964918768520206948197373726069585177187387344662903823269888000000000000000000000 ≤ (224247610011644855374663077296178482463696386828739981906238485990354841169775342103003325692233048919063014232560178749505394124937559155372847219752473007308988404669168602763 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 30720478276917582960374264033997088036536553164907679715976300915950516273352307079190093346029583210094585040149666863148145164898262675930133610397250789706969184537661145088 rfl
  have hInt114 : (224247610011644855374663077296178482463696386828739981906238485990354841169775342103003325692233048919063014232560178749505394124937559155372847219752473007308988404669168602763 : Int) * 1099511627776 < ((2345654193523 : Int)+1) * 105114750243057474581811013639144283583909261984507954056175107090654289611688504497608191784678964918768520206948197373726069585177187387344662903823269888000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 74394271966139891621436749605147195547372708819600274340198806174703773338336197418418098438649381708673935166798530510577924420278924711414529293426019098293030815462338854911 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS000G026082F00LogY * q11EdgeS000G026082F00LogH0)) - ((2 : Rat) * ((q11EdgeS000G026082F00LogY * q11EdgeS000G026082F00LogP6) / ((1 : Rat) - (q11EdgeS000G026082F00LogY ^ 2))))) + ((q11EdgeS000G026082F00LogK : Rat) * L2.lo))) = N3.frac (2345654193523) 1099511627776 := root129_rdn_cert (2345654193523 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (105114750243057474581811013639144283583909261984507954056175107090654289611688504497608191784678964918768520206948197373726069585177187387344662903823269888000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((2345654193525 : Int)-1) * 105114750243057474581811013639144283583909261984507954056175107090654289611688504497608191784678964918768520206948197373726069585177187387344662903823269888000000000000000000000 < (224247610011735438506125990040042869949967502605511515298823378530557760953669193970372682302129282562398240435503330213223089478876774497024143733178344128559036042367454818677 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25202934357694699559150492022012164622450621720954570804353046762379440951562347750414785196480194330518252696761692634401189638930076546298465543004122944893148409683196772351 rfl
  have hInt118 : (224247610011735438506125990040042869949967502605511515298823378530557760953669193970372682302129282562398240435503330213223089478876774497024143733178344128559036042367454818677 : Int) * 1099511627776 ≤ (2345654193525 : Int) * 105114750243057474581811013639144283583909261984507954056175107090654289611688504497608191784678964918768520206948197373726069585177187387344662903823269888000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 79911815885362775022660521617132118961458640263553383251822060328274848660126156747193406588198770588250267510186504739324879946247110841046197360819146943106851590316803227648 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS000G026082F00LogY * q11EdgeS000G026082F00LogH0)) + ((2 : Rat) * ((q11EdgeS000G026082F00LogY * q11EdgeS000G026082F00LogP6) / ((1 : Rat) - (q11EdgeS000G026082F00LogY ^ 2))))) + ((q11EdgeS000G026082F00LogUp - q11EdgeS000G026082F00LogDown) / q11EdgeS000G026082F00LogDown)) + ((q11EdgeS000G026082F00LogK : Rat) * L2.hi))) = N3.frac (2345654193525) 1099511627776 := root129_rup_cert (2345654193525 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS000G026082F00LogPositive.lo = N3.frac (2345654193523) (1099511627776) := rfl
  have hBridge121 : q11EdgeS000G026082F00LogPositive.hi = N3.frac (2345654193525) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (2345654193523 : Int) * 1099511627776 = (2345654193523 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS000G026082F00LogY * q11EdgeS000G026082F00LogH0)) - ((2 : Rat) * ((q11EdgeS000G026082F00LogY * q11EdgeS000G026082F00LogP6) / ((1 : Rat) - (q11EdgeS000G026082F00LogY ^ 2))))) + ((q11EdgeS000G026082F00LogK : Rat) * L2.lo))) = q11EdgeS000G026082F00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (2345654193525 : Int) * 1099511627776 = (2345654193525 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS000G026082F00LogY * q11EdgeS000G026082F00LogH0)) + ((2 : Rat) * ((q11EdgeS000G026082F00LogY * q11EdgeS000G026082F00LogP6) / ((1 : Rat) - (q11EdgeS000G026082F00LogY ^ 2))))) + ((q11EdgeS000G026082F00LogUp - q11EdgeS000G026082F00LogDown) / q11EdgeS000G026082F00LogDown)) + ((q11EdgeS000G026082F00LogK : Rat) * L2.hi))) = q11EdgeS000G026082F00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS000G026082F00LogValue : QI := ⟨((2345654193523 : Rat) / 1099511627776), ((2345654193525 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G026082F00LogValue_exact : logI q11EdgeS000G026082F00LogArgument = q11EdgeS000G026082F00LogValue := by
  refine q11LogI082_exact q11EdgeS000G026082F00LogArgument q11EdgeS000G026082F00LogK q11EdgeS000G026082F00LogPositive q11EdgeS000G026082F00LogValue q11EdgeS000G026082F00LogK_exact q11EdgeS000G026082F00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G026082F00LogArgument = N3.frac (338006728953388357784931137662740260755161) (40033065183423689990269516606404025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (40033065183423689990269516606404025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40033065183423689990269516606404024999999 rfl
  have hInt7 : (0 : Int) * 40033065183423689990269516606404025000000 < (338006728953388357784931137662740260755161 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 338006728953388357784931137662740260755160 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G026082F00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G026082F00LogPositive.lo = N3.frac (2345654193523) (1099511627776) := rfl
  have hBridge10 : q11EdgeS000G026082F00LogPositive.hi = N3.frac (2345654193525) (1099511627776) := rfl
  have hBridge11 : q11EdgeS000G026082F00LogValue.lo = N3.frac (2345654193523) (1099511627776) := rfl
  have hBridge12 : q11EdgeS000G026082F00LogValue.hi = N3.frac (2345654193525) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2345654193523 : Int) * 1099511627776 = (2345654193523 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS000G026082F00LogPositive.lo = q11EdgeS000G026082F00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2345654193525 : Int) * 1099511627776 = (2345654193525 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS000G026082F00LogPositive.hi = q11EdgeS000G026082F00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G026082F00AtanMagnitude : Rat := ((193769636509923333623 : Rat) / 3103414870000000000)
def q11EdgeS000G026082F00AtanReduced : Rat := ((3103414870000000000 : Rat) / 193769636509923333623)
def q11EdgeS000G026082F00AtanRatio : Rat := ((3103414870000000000 : Rat) / 193769636509923333623)
def q11EdgeS000G026082F00AtanDown : Rat := ((17609780339 : Rat) / 1099511627776)
def q11EdgeS000G026082F00AtanUp : Rat := ((4402445085 : Rat) / 274877906944)
def q11EdgeS000G026082F00AtanIndex : Nat := 0
theorem q11EdgeS000G026082F00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G026082F00AtanArgument = q11EdgeS000G026082F00AtanMagnitude := by
  have hBridge1 : q11EdgeS000G026082F00AtanArgument = N3.frac (193769636509923333623) (3103414870000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (3103414870000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3103414869999999999 rfl
  have hInt5 : (0 : Int) * 3103414870000000000 ≤ (193769636509923333623 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 193769636509923333623 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G026082F00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G026082F00AtanMagnitude = N3.frac (193769636509923333623) (3103414870000000000) := rfl
  have hInt8 : (3103414870000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3103414870000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (193769636509923333623 : Int) * 3103414870000000000 = (193769636509923333623 : Int) * 3103414870000000000 := rfl
  have hBridge11 : q11EdgeS000G026082F00AtanArgument = q11EdgeS000G026082F00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G026082F00AtanReduced_exact : q11AtanPArg082 q11EdgeS000G026082F00AtanMagnitude = q11EdgeS000G026082F00AtanReduced := by
  have hBridge1 : q11EdgeS000G026082F00AtanMagnitude = N3.frac (193769636509923333623) (3103414870000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (3103414870000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3103414869999999999 rfl
  have hInt5 : (1 : Int) * 3103414870000000000 < (193769636509923333623 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 190666221639923333622 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G026082F00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (3103414870000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (193769636509923333623 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (193769636509923333623 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 3103414870000000000 * (193769636509923333623 : Int) = (3103414870000000000 : Int) * 1 * (193769636509923333623 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G026082F00AtanMagnitude) = N3.frac (3103414870000000000) (193769636509923333623) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G026082F00AtanReduced = N3.frac (3103414870000000000) (193769636509923333623) := rfl
  have hInt14 : (193769636509923333623 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (193769636509923333623 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3103414870000000000 : Int) * 193769636509923333623 = (3103414870000000000 : Int) * 193769636509923333623 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G026082F00AtanMagnitude) = q11EdgeS000G026082F00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G026082F00AtanIndex_exact : atIdx q11EdgeS000G026082F00AtanReduced = q11EdgeS000G026082F00AtanIndex := by
  have hBridge1 : q11EdgeS000G026082F00AtanReduced = N3.frac (3103414870000000000) (193769636509923333623) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (193769636509923333623 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 193769636509923333622 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (3103414870000000000 : Int) * 8 < (1 : Int) * 193769636509923333623 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 168942317549923333622 rfl
  have hBridge13 : q11EdgeS000G026082F00AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G026082F00AtanIndex]
theorem q11EdgeS000G026082F00AtanRatio_exact : (q11EdgeS000G026082F00AtanReduced - (q11EdgeS000G026082F00AtanIndex : Rat) / 4) / (1 + q11EdgeS000G026082F00AtanReduced * ((q11EdgeS000G026082F00AtanIndex : Rat) / 4)) = q11EdgeS000G026082F00AtanRatio := by
  have hBridge1 : q11EdgeS000G026082F00AtanReduced = N3.frac (3103414870000000000) (193769636509923333623) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G026082F00AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G026082F00AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G026082F00AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G026082F00AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (193769636509923333623 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (193769636509923333623 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((3103414870000000000 : Int) * 1 - (0 : Int) * 193769636509923333623) * (193769636509923333623 : Int) = (3103414870000000000 : Int) * 193769636509923333623 * 1 := rfl
  have hBridge16 : (q11EdgeS000G026082F00AtanReduced - ((q11EdgeS000G026082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (3103414870000000000) (193769636509923333623) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (193769636509923333623 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3103414870000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 193769636509923333623 * 1 := rfl
  have hBridge22 : (q11EdgeS000G026082F00AtanReduced * ((q11EdgeS000G026082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G026082F00AtanReduced * ((q11EdgeS000G026082F00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (193769636509923333623 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (193769636509923333623 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (3103414870000000000 : Int) * 1 * (193769636509923333623 : Int) = (3103414870000000000 : Int) * 193769636509923333623 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G026082F00AtanReduced - ((q11EdgeS000G026082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G026082F00AtanReduced * ((q11EdgeS000G026082F00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (3103414870000000000) (193769636509923333623) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G026082F00AtanRatio = N3.frac (3103414870000000000) (193769636509923333623) := rfl
  have hInt35 : (193769636509923333623 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (193769636509923333623 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (3103414870000000000 : Int) * 193769636509923333623 = (3103414870000000000 : Int) * 193769636509923333623 := rfl
  have hBridge38 : ((q11EdgeS000G026082F00AtanReduced - ((q11EdgeS000G026082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G026082F00AtanReduced * ((q11EdgeS000G026082F00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G026082F00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G026082F00AtanDown_exact : rdn q11EdgeS000G026082F00AtanRatio = q11EdgeS000G026082F00AtanDown := by
  have hBridge1 : q11EdgeS000G026082F00AtanRatio = N3.frac (3103414870000000000) (193769636509923333623) := rfl
  have hInt2 : 0 < (193769636509923333623 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (17609780339 : Int) * 193769636509923333623 ≤ (3103414870000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 70318930288356961803 rfl
  have hInt4 : (3103414870000000000 : Int) * 1099511627776 < ((17609780339 : Int)+1) * 193769636509923333623 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 123450706221566371819 rfl
  have hBridge5 : (rdn q11EdgeS000G026082F00AtanRatio) = N3.frac (17609780339) 1099511627776 := root129_rdn_cert (17609780339 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G026082F00AtanDown = N3.frac (17609780339) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (17609780339 : Int) * 1099511627776 = (17609780339 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G026082F00AtanRatio) = q11EdgeS000G026082F00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G026082F00AtanUp_exact : rup q11EdgeS000G026082F00AtanRatio = q11EdgeS000G026082F00AtanUp := by
  have hBridge1 : q11EdgeS000G026082F00AtanRatio = N3.frac (3103414870000000000) (193769636509923333623) := rfl
  have hInt2 : 0 < (193769636509923333623 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((17609780340 : Int)-1) * 193769636509923333623 < (3103414870000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 70318930288356961802 rfl
  have hInt4 : (3103414870000000000 : Int) * 1099511627776 ≤ (17609780340 : Int) * 193769636509923333623 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 123450706221566371820 rfl
  have hBridge5 : (rup q11EdgeS000G026082F00AtanRatio) = N3.frac (17609780340) 1099511627776 := root129_rup_cert (17609780340 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G026082F00AtanUp = N3.frac (4402445085) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (17609780340 : Int) * 274877906944 = (4402445085 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G026082F00AtanRatio) = q11EdgeS000G026082F00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G026082F00AtanH0 : Rat := ((8946730897666083937672517539929115022639493077197986600837821955239715009820596620377944349540814235138683045224603579212973 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS000G026082F00AtanH1 : Rat := ((2466685396504180926747079891882821364379638334898010523125078535825949662373600703876740778530512027 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS000G026082F00AtanH2 : Rat := ((1224200717713202062435521473914988856455847840031555222827022434724555513693 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS000G026082F00AtanH3 : Rat := ((144659801379898946977765122493013694264544496586415 : Rat) / (693 * 2 ^ 160))
def q11EdgeS000G026082F00AtanH4 : Rat := ((13295393076488630443173647 : Rat) / (99 * 2 ^ 80))
def q11EdgeS000G026082F00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G026082F00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G026082F00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G026082F00AtanP1 : Rat := ((310104363587830954921 : Rat) / (1 * 2 ^ 80))
def q11EdgeS000G026082F00AtanP2 : Rat := ((96164716316213657000462072209334734116241 : Rat) / (1 * 2 ^ 160))
def q11EdgeS000G026082F00AtanP3 : Rat := ((29821098152843739697895724997778926821946976225166584044971961 : Rat) / (1 * 2 ^ 240))
def q11EdgeS000G026082F00AtanP4 : Rat := ((9247652664177849141532770959170210596671478639877098889020150330221313643299970081 : Rat) / (1 * 2 ^ 320))
def q11EdgeS000G026082F00AtanP5 : Rat := ((2867737444106181323106511572161466000200860800705262622271610722329383287003714724095630389364959718601 : Rat) / (1 * 2 ^ 400))
def q11EdgeS000G026082F00AtanP6 : Rat := ((889297895041540303796086382717735886795257369551721798512018653551932733534797088245807648116865267961293670324925276185521 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS000G026082F00AtanH6_exact : hsum (-q11EdgeS000G026082F00AtanDown ^ 2) 6 0 = q11EdgeS000G026082F00AtanH6 := by
  have hBridge1 : q11EdgeS000G026082F00AtanDown = N3.frac (17609780339) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (17609780339 : Int) * (17609780339 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (310104363587830954921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G026082F00AtanDown * q11EdgeS000G026082F00AtanDown) = N3.frac (310104363587830954921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G026082F00AtanDown ^ 2) = (q11EdgeS000G026082F00AtanDown * q11EdgeS000G026082F00AtanDown) := pow_two q11EdgeS000G026082F00AtanDown
  have hBridge8 : (q11EdgeS000G026082F00AtanDown ^ 2) = N3.frac (310104363587830954921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G026082F00AtanDown ^ 2)) = N3.frac (-310104363587830954921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (310104363587830954921) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G026082F00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G026082F00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G026082F00AtanH5_exact : hsum (-q11EdgeS000G026082F00AtanDown ^ 2) 5 1 = q11EdgeS000G026082F00AtanH5 := by
  have hBridge1 : q11EdgeS000G026082F00AtanDown = N3.frac (17609780339) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (17609780339 : Int) * (17609780339 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (310104363587830954921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G026082F00AtanDown * q11EdgeS000G026082F00AtanDown) = N3.frac (310104363587830954921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G026082F00AtanDown ^ 2) = (q11EdgeS000G026082F00AtanDown * q11EdgeS000G026082F00AtanDown) := pow_two q11EdgeS000G026082F00AtanDown
  have hBridge8 : (q11EdgeS000G026082F00AtanDown ^ 2) = N3.frac (310104363587830954921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G026082F00AtanDown ^ 2)) = N3.frac (-310104363587830954921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (310104363587830954921) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G026082F00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G026082F00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-310104363587830954921 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G026082F00AtanDown ^ 2)) * q11EdgeS000G026082F00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G026082F00AtanDown ^ 2)) * q11EdgeS000G026082F00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G026082F00AtanDown ^ 2)) * q11EdgeS000G026082F00AtanH6)) = q11EdgeS000G026082F00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G026082F00AtanDown ^ 2) 5 0 q11EdgeS000G026082F00AtanH6 q11EdgeS000G026082F00AtanH5 q11EdgeS000G026082F00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_fa62caf9fa36c979 : q11EdgeS000G026082F00AtanH4 = N3.frac (13295393076488630443173647) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G026082F00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G026082F00AtanH4_exact : hsum (-q11EdgeS000G026082F00AtanDown ^ 2) 4 2 = q11EdgeS000G026082F00AtanH4 := by
  have hBridge1 : q11EdgeS000G026082F00AtanDown = N3.frac (17609780339) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (17609780339 : Int) * (17609780339 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (310104363587830954921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G026082F00AtanDown * q11EdgeS000G026082F00AtanDown) = N3.frac (310104363587830954921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G026082F00AtanDown ^ 2) = (q11EdgeS000G026082F00AtanDown * q11EdgeS000G026082F00AtanDown) := pow_two q11EdgeS000G026082F00AtanDown
  have hBridge8 : (q11EdgeS000G026082F00AtanDown ^ 2) = N3.frac (310104363587830954921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G026082F00AtanDown ^ 2)) = N3.frac (-310104363587830954921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (310104363587830954921) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G026082F00AtanH4 = N3.frac (13295393076488630443173647) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_fa62caf9fa36c979
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G026082F00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-310104363587830954921 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-310104363587830954921 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G026082F00AtanDown ^ 2)) * q11EdgeS000G026082F00AtanH5) = N3.frac (-310104363587830954921) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-310104363587830954921 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13295393076488630443173647 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G026082F00AtanDown ^ 2)) * q11EdgeS000G026082F00AtanH5)) = N3.frac (13295393076488630443173647) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13295393076488630443173647 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13295393076488630443173647 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G026082F00AtanDown ^ 2)) * q11EdgeS000G026082F00AtanH5)) = q11EdgeS000G026082F00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G026082F00AtanDown ^ 2) 4 1 q11EdgeS000G026082F00AtanH5 q11EdgeS000G026082F00AtanH4 q11EdgeS000G026082F00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_efb3b4cefb22fa01 : q11EdgeS000G026082F00AtanH3 = N3.frac (144659801379898946977765122493013694264544496586415) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G026082F00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G026082F00AtanH3_exact : hsum (-q11EdgeS000G026082F00AtanDown ^ 2) 3 3 = q11EdgeS000G026082F00AtanH3 := by
  have hBridge1 : q11EdgeS000G026082F00AtanDown = N3.frac (17609780339) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (17609780339 : Int) * (17609780339 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (310104363587830954921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G026082F00AtanDown * q11EdgeS000G026082F00AtanDown) = N3.frac (310104363587830954921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G026082F00AtanDown ^ 2) = (q11EdgeS000G026082F00AtanDown * q11EdgeS000G026082F00AtanDown) := pow_two q11EdgeS000G026082F00AtanDown
  have hBridge8 : (q11EdgeS000G026082F00AtanDown ^ 2) = N3.frac (310104363587830954921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G026082F00AtanDown ^ 2)) = N3.frac (-310104363587830954921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (310104363587830954921) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G026082F00AtanH3 = N3.frac (144659801379898946977765122493013694264544496586415) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_efb3b4cefb22fa01
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G026082F00AtanH4 = N3.frac (13295393076488630443173647) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_fa62caf9fa36c979
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-310104363587830954921 : Int) * (13295393076488630443173647 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-4122959408634560628525135128332097341832166887 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G026082F00AtanDown ^ 2)) * q11EdgeS000G026082F00AtanH4) = N3.frac (-4122959408634560628525135128332097341832166887) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-4122959408634560628525135128332097341832166887 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144659801379898946977765122493013694264544496586415 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G026082F00AtanDown ^ 2)) * q11EdgeS000G026082F00AtanH4)) = N3.frac (144659801379898946977765122493013694264544496586415) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144659801379898946977765122493013694264544496586415 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144659801379898946977765122493013694264544496586415 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G026082F00AtanDown ^ 2)) * q11EdgeS000G026082F00AtanH4)) = q11EdgeS000G026082F00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G026082F00AtanDown ^ 2) 3 2 q11EdgeS000G026082F00AtanH4 q11EdgeS000G026082F00AtanH3 q11EdgeS000G026082F00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_8090ea5cad1e1e5d : q11EdgeS000G026082F00AtanH2 = N3.frac (1224200717713202062435521473914988856455847840031555222827022434724555513693) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G026082F00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G026082F00AtanH2_exact : hsum (-q11EdgeS000G026082F00AtanDown ^ 2) 2 4 = q11EdgeS000G026082F00AtanH2 := by
  have hBridge1 : q11EdgeS000G026082F00AtanDown = N3.frac (17609780339) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (17609780339 : Int) * (17609780339 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (310104363587830954921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G026082F00AtanDown * q11EdgeS000G026082F00AtanDown) = N3.frac (310104363587830954921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G026082F00AtanDown ^ 2) = (q11EdgeS000G026082F00AtanDown * q11EdgeS000G026082F00AtanDown) := pow_two q11EdgeS000G026082F00AtanDown
  have hBridge8 : (q11EdgeS000G026082F00AtanDown ^ 2) = N3.frac (310104363587830954921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G026082F00AtanDown ^ 2)) = N3.frac (-310104363587830954921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (310104363587830954921) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G026082F00AtanH2 = N3.frac (1224200717713202062435521473914988856455847840031555222827022434724555513693) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_8090ea5cad1e1e5d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G026082F00AtanH3 = N3.frac (144659801379898946977765122493013694264544496586415) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_efb3b4cefb22fa01
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-310104363587830954921 : Int) * (144659801379898946977765122493013694264544496586415 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-44859635643655593140738819970735002519700100649743030250132554245998215 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G026082F00AtanDown ^ 2)) * q11EdgeS000G026082F00AtanH3) = N3.frac (-44859635643655593140738819970735002519700100649743030250132554245998215) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-44859635643655593140738819970735002519700100649743030250132554245998215 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1224200717713202062435521473914988856455847840031555222827022434724555513693 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G026082F00AtanDown ^ 2)) * q11EdgeS000G026082F00AtanH3)) = N3.frac (1224200717713202062435521473914988856455847840031555222827022434724555513693) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1224200717713202062435521473914988856455847840031555222827022434724555513693 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1224200717713202062435521473914988856455847840031555222827022434724555513693 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G026082F00AtanDown ^ 2)) * q11EdgeS000G026082F00AtanH3)) = q11EdgeS000G026082F00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G026082F00AtanDown ^ 2) 2 3 q11EdgeS000G026082F00AtanH3 q11EdgeS000G026082F00AtanH2 q11EdgeS000G026082F00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_d8ad193e668dd0a2 : q11EdgeS000G026082F00AtanH1 = N3.frac (2466685396504180926747079891882821364379638334898010523125078535825949662373600703876740778530512027) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G026082F00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G026082F00AtanH1_exact : hsum (-q11EdgeS000G026082F00AtanDown ^ 2) 1 5 = q11EdgeS000G026082F00AtanH1 := by
  have hBridge1 : q11EdgeS000G026082F00AtanDown = N3.frac (17609780339) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (17609780339 : Int) * (17609780339 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (310104363587830954921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G026082F00AtanDown * q11EdgeS000G026082F00AtanDown) = N3.frac (310104363587830954921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G026082F00AtanDown ^ 2) = (q11EdgeS000G026082F00AtanDown * q11EdgeS000G026082F00AtanDown) := pow_two q11EdgeS000G026082F00AtanDown
  have hBridge8 : (q11EdgeS000G026082F00AtanDown ^ 2) = N3.frac (310104363587830954921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G026082F00AtanDown ^ 2)) = N3.frac (-310104363587830954921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (310104363587830954921) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G026082F00AtanH1 = N3.frac (2466685396504180926747079891882821364379638334898010523125078535825949662373600703876740778530512027) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_d8ad193e668dd0a2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G026082F00AtanH2 = N3.frac (1224200717713202062435521473914988856455847840031555222827022434724555513693) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_8090ea5cad1e1e5d
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-310104363587830954921 : Int) * (1224200717713202062435521473914988856455847840031555222827022434724555513693 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-379629984470218419170178743011327986485388423923426163754521208714120903039131399780431881233253 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G026082F00AtanDown ^ 2)) * q11EdgeS000G026082F00AtanH2) = N3.frac (-379629984470218419170178743011327986485388423923426163754521208714120903039131399780431881233253) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-379629984470218419170178743011327986485388423923426163754521208714120903039131399780431881233253 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2466685396504180926747079891882821364379638334898010523125078535825949662373600703876740778530512027 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G026082F00AtanDown ^ 2)) * q11EdgeS000G026082F00AtanH2)) = N3.frac (2466685396504180926747079891882821364379638334898010523125078535825949662373600703876740778530512027) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2466685396504180926747079891882821364379638334898010523125078535825949662373600703876740778530512027 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2466685396504180926747079891882821364379638334898010523125078535825949662373600703876740778530512027 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G026082F00AtanDown ^ 2)) * q11EdgeS000G026082F00AtanH2)) = q11EdgeS000G026082F00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G026082F00AtanDown ^ 2) 1 4 q11EdgeS000G026082F00AtanH2 q11EdgeS000G026082F00AtanH1 q11EdgeS000G026082F00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_bc0473954828677f : q11EdgeS000G026082F00AtanH0 = N3.frac (8946730897666083937672517539929115022639493077197986600837821955239715009820596620377944349540814235138683045224603579212973) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G026082F00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G026082F00AtanH0_exact : hsum (-q11EdgeS000G026082F00AtanDown ^ 2) 0 6 = q11EdgeS000G026082F00AtanH0 := by
  have hBridge1 : q11EdgeS000G026082F00AtanDown = N3.frac (17609780339) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (17609780339 : Int) * (17609780339 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (310104363587830954921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G026082F00AtanDown * q11EdgeS000G026082F00AtanDown) = N3.frac (310104363587830954921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G026082F00AtanDown ^ 2) = (q11EdgeS000G026082F00AtanDown * q11EdgeS000G026082F00AtanDown) := pow_two q11EdgeS000G026082F00AtanDown
  have hBridge8 : (q11EdgeS000G026082F00AtanDown ^ 2) = N3.frac (310104363587830954921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G026082F00AtanDown ^ 2)) = N3.frac (-310104363587830954921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (310104363587830954921) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G026082F00AtanH0 = N3.frac (8946730897666083937672517539929115022639493077197986600837821955239715009820596620377944349540814235138683045224603579212973) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_bc0473954828677f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G026082F00AtanH1 = N3.frac (2466685396504180926747079891882821364379638334898010523125078535825949662373600703876740778530512027) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_d8ad193e668dd0a2
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-310104363587830954921 : Int) * (2466685396504180926747079891882821364379638334898010523125078535825949662373600703876740778530512027 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-764929905054325485242391061321121912937494955272871120412715173629000467758119013776799574863350786721445660966485334867 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G026082F00AtanDown ^ 2)) * q11EdgeS000G026082F00AtanH1) = N3.frac (-764929905054325485242391061321121912937494955272871120412715173629000467758119013776799574863350786721445660966485334867) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-764929905054325485242391061321121912937494955272871120412715173629000467758119013776799574863350786721445660966485334867 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8946730897666083937672517539929115022639493077197986600837821955239715009820596620377944349540814235138683045224603579212973 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G026082F00AtanDown ^ 2)) * q11EdgeS000G026082F00AtanH1)) = N3.frac (8946730897666083937672517539929115022639493077197986600837821955239715009820596620377944349540814235138683045224603579212973) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8946730897666083937672517539929115022639493077197986600837821955239715009820596620377944349540814235138683045224603579212973 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8946730897666083937672517539929115022639493077197986600837821955239715009820596620377944349540814235138683045224603579212973 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G026082F00AtanDown ^ 2)) * q11EdgeS000G026082F00AtanH1)) = q11EdgeS000G026082F00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G026082F00AtanDown ^ 2) 0 5 q11EdgeS000G026082F00AtanH1 q11EdgeS000G026082F00AtanH0 q11EdgeS000G026082F00AtanH1_exact hBridge33
theorem q11EdgeS000G026082F00AtanP0_exact : (q11EdgeS000G026082F00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G026082F00AtanP0 := by
  have hBridge1 : q11EdgeS000G026082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G026082F00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_f5277a8e56add714 : q11EdgeS000G026082F00AtanP1 = N3.frac (310104363587830954921) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G026082F00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G026082F00AtanP1_exact : (q11EdgeS000G026082F00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G026082F00AtanP1 := by
  have hBridge1 : q11EdgeS000G026082F00AtanP1 = N3.frac (310104363587830954921) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_f5277a8e56add714
  have hBridge2 : q11EdgeS000G026082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G026082F00AtanDown = N3.frac (17609780339) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (17609780339 : Int) * (17609780339 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (310104363587830954921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G026082F00AtanDown * q11EdgeS000G026082F00AtanDown) = N3.frac (310104363587830954921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G026082F00AtanDown ^ 2) = (q11EdgeS000G026082F00AtanDown * q11EdgeS000G026082F00AtanDown) := pow_two q11EdgeS000G026082F00AtanDown
  have hBridge10 : (q11EdgeS000G026082F00AtanDown ^ 2) = N3.frac (310104363587830954921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (310104363587830954921 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (310104363587830954921 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G026082F00AtanP0 * (q11EdgeS000G026082F00AtanDown ^ 2)) = N3.frac (310104363587830954921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (310104363587830954921 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (310104363587830954921 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G026082F00AtanP0 * (q11EdgeS000G026082F00AtanDown ^ 2)) = q11EdgeS000G026082F00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G026082F00AtanDown ^ 2) 0 q11EdgeS000G026082F00AtanP0 q11EdgeS000G026082F00AtanP1 q11EdgeS000G026082F00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_21fe7757cb607d16 : q11EdgeS000G026082F00AtanP2 = N3.frac (96164716316213657000462072209334734116241) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G026082F00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G026082F00AtanP2_exact : (q11EdgeS000G026082F00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G026082F00AtanP2 := by
  have hBridge1 : q11EdgeS000G026082F00AtanP2 = N3.frac (96164716316213657000462072209334734116241) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_21fe7757cb607d16
  have hBridge2 : q11EdgeS000G026082F00AtanP1 = N3.frac (310104363587830954921) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_f5277a8e56add714
  have hBridge3 : q11EdgeS000G026082F00AtanDown = N3.frac (17609780339) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (17609780339 : Int) * (17609780339 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (310104363587830954921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G026082F00AtanDown * q11EdgeS000G026082F00AtanDown) = N3.frac (310104363587830954921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G026082F00AtanDown ^ 2) = (q11EdgeS000G026082F00AtanDown * q11EdgeS000G026082F00AtanDown) := pow_two q11EdgeS000G026082F00AtanDown
  have hBridge10 : (q11EdgeS000G026082F00AtanDown ^ 2) = N3.frac (310104363587830954921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (310104363587830954921 : Int) * (310104363587830954921 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (96164716316213657000462072209334734116241 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G026082F00AtanP1 * (q11EdgeS000G026082F00AtanDown ^ 2)) = N3.frac (96164716316213657000462072209334734116241) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (96164716316213657000462072209334734116241 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (96164716316213657000462072209334734116241 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G026082F00AtanP1 * (q11EdgeS000G026082F00AtanDown ^ 2)) = q11EdgeS000G026082F00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G026082F00AtanDown ^ 2) 1 q11EdgeS000G026082F00AtanP1 q11EdgeS000G026082F00AtanP2 q11EdgeS000G026082F00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_0105811e1905a53a : q11EdgeS000G026082F00AtanP3 = N3.frac (29821098152843739697895724997778926821946976225166584044971961) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G026082F00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G026082F00AtanP3_exact : (q11EdgeS000G026082F00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G026082F00AtanP3 := by
  have hBridge1 : q11EdgeS000G026082F00AtanP3 = N3.frac (29821098152843739697895724997778926821946976225166584044971961) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_0105811e1905a53a
  have hBridge2 : q11EdgeS000G026082F00AtanP2 = N3.frac (96164716316213657000462072209334734116241) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_21fe7757cb607d16
  have hBridge3 : q11EdgeS000G026082F00AtanDown = N3.frac (17609780339) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (17609780339 : Int) * (17609780339 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (310104363587830954921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G026082F00AtanDown * q11EdgeS000G026082F00AtanDown) = N3.frac (310104363587830954921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G026082F00AtanDown ^ 2) = (q11EdgeS000G026082F00AtanDown * q11EdgeS000G026082F00AtanDown) := pow_two q11EdgeS000G026082F00AtanDown
  have hBridge10 : (q11EdgeS000G026082F00AtanDown ^ 2) = N3.frac (310104363587830954921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (96164716316213657000462072209334734116241 : Int) * (310104363587830954921 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (29821098152843739697895724997778926821946976225166584044971961 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G026082F00AtanP2 * (q11EdgeS000G026082F00AtanDown ^ 2)) = N3.frac (29821098152843739697895724997778926821946976225166584044971961) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (29821098152843739697895724997778926821946976225166584044971961 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (29821098152843739697895724997778926821946976225166584044971961 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G026082F00AtanP2 * (q11EdgeS000G026082F00AtanDown ^ 2)) = q11EdgeS000G026082F00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G026082F00AtanDown ^ 2) 2 q11EdgeS000G026082F00AtanP2 q11EdgeS000G026082F00AtanP3 q11EdgeS000G026082F00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_a49164739905bd49 : q11EdgeS000G026082F00AtanP4 = N3.frac (9247652664177849141532770959170210596671478639877098889020150330221313643299970081) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G026082F00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G026082F00AtanP4_exact : (q11EdgeS000G026082F00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G026082F00AtanP4 := by
  have hBridge1 : q11EdgeS000G026082F00AtanP4 = N3.frac (9247652664177849141532770959170210596671478639877098889020150330221313643299970081) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_a49164739905bd49
  have hBridge2 : q11EdgeS000G026082F00AtanP3 = N3.frac (29821098152843739697895724997778926821946976225166584044971961) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_0105811e1905a53a
  have hBridge3 : q11EdgeS000G026082F00AtanDown = N3.frac (17609780339) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (17609780339 : Int) * (17609780339 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (310104363587830954921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G026082F00AtanDown * q11EdgeS000G026082F00AtanDown) = N3.frac (310104363587830954921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G026082F00AtanDown ^ 2) = (q11EdgeS000G026082F00AtanDown * q11EdgeS000G026082F00AtanDown) := pow_two q11EdgeS000G026082F00AtanDown
  have hBridge10 : (q11EdgeS000G026082F00AtanDown ^ 2) = N3.frac (310104363587830954921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (29821098152843739697895724997778926821946976225166584044971961 : Int) * (310104363587830954921 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (9247652664177849141532770959170210596671478639877098889020150330221313643299970081 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G026082F00AtanP3 * (q11EdgeS000G026082F00AtanDown ^ 2)) = N3.frac (9247652664177849141532770959170210596671478639877098889020150330221313643299970081) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9247652664177849141532770959170210596671478639877098889020150330221313643299970081 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (9247652664177849141532770959170210596671478639877098889020150330221313643299970081 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G026082F00AtanP3 * (q11EdgeS000G026082F00AtanDown ^ 2)) = q11EdgeS000G026082F00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G026082F00AtanDown ^ 2) 3 q11EdgeS000G026082F00AtanP3 q11EdgeS000G026082F00AtanP4 q11EdgeS000G026082F00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_c964afcbd2531249 : q11EdgeS000G026082F00AtanP5 = N3.frac (2867737444106181323106511572161466000200860800705262622271610722329383287003714724095630389364959718601) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G026082F00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G026082F00AtanP5_exact : (q11EdgeS000G026082F00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G026082F00AtanP5 := by
  have hBridge1 : q11EdgeS000G026082F00AtanP5 = N3.frac (2867737444106181323106511572161466000200860800705262622271610722329383287003714724095630389364959718601) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_c964afcbd2531249
  have hBridge2 : q11EdgeS000G026082F00AtanP4 = N3.frac (9247652664177849141532770959170210596671478639877098889020150330221313643299970081) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_a49164739905bd49
  have hBridge3 : q11EdgeS000G026082F00AtanDown = N3.frac (17609780339) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (17609780339 : Int) * (17609780339 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (310104363587830954921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G026082F00AtanDown * q11EdgeS000G026082F00AtanDown) = N3.frac (310104363587830954921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G026082F00AtanDown ^ 2) = (q11EdgeS000G026082F00AtanDown * q11EdgeS000G026082F00AtanDown) := pow_two q11EdgeS000G026082F00AtanDown
  have hBridge10 : (q11EdgeS000G026082F00AtanDown ^ 2) = N3.frac (310104363587830954921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (9247652664177849141532770959170210596671478639877098889020150330221313643299970081 : Int) * (310104363587830954921 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (2867737444106181323106511572161466000200860800705262622271610722329383287003714724095630389364959718601 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G026082F00AtanP4 * (q11EdgeS000G026082F00AtanDown ^ 2)) = N3.frac (2867737444106181323106511572161466000200860800705262622271610722329383287003714724095630389364959718601) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2867737444106181323106511572161466000200860800705262622271610722329383287003714724095630389364959718601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (2867737444106181323106511572161466000200860800705262622271610722329383287003714724095630389364959718601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G026082F00AtanP4 * (q11EdgeS000G026082F00AtanDown ^ 2)) = q11EdgeS000G026082F00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G026082F00AtanDown ^ 2) 4 q11EdgeS000G026082F00AtanP4 q11EdgeS000G026082F00AtanP5 q11EdgeS000G026082F00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_9ade2502846468fe : q11EdgeS000G026082F00AtanP6 = N3.frac (889297895041540303796086382717735886795257369551721798512018653551932733534797088245807648116865267961293670324925276185521) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS000G026082F00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G026082F00AtanP6_exact : (q11EdgeS000G026082F00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G026082F00AtanP6 := by
  have hBridge1 : q11EdgeS000G026082F00AtanP6 = N3.frac (889297895041540303796086382717735886795257369551721798512018653551932733534797088245807648116865267961293670324925276185521) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_9ade2502846468fe
  have hBridge2 : q11EdgeS000G026082F00AtanP5 = N3.frac (2867737444106181323106511572161466000200860800705262622271610722329383287003714724095630389364959718601) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_c964afcbd2531249
  have hBridge3 : q11EdgeS000G026082F00AtanDown = N3.frac (17609780339) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (17609780339 : Int) * (17609780339 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (310104363587830954921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G026082F00AtanDown * q11EdgeS000G026082F00AtanDown) = N3.frac (310104363587830954921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G026082F00AtanDown ^ 2) = (q11EdgeS000G026082F00AtanDown * q11EdgeS000G026082F00AtanDown) := pow_two q11EdgeS000G026082F00AtanDown
  have hBridge10 : (q11EdgeS000G026082F00AtanDown ^ 2) = N3.frac (310104363587830954921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2867737444106181323106511572161466000200860800705262622271610722329383287003714724095630389364959718601 : Int) * (310104363587830954921 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (889297895041540303796086382717735886795257369551721798512018653551932733534797088245807648116865267961293670324925276185521 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G026082F00AtanP5 * (q11EdgeS000G026082F00AtanDown ^ 2)) = N3.frac (889297895041540303796086382717735886795257369551721798512018653551932733534797088245807648116865267961293670324925276185521) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (889297895041540303796086382717735886795257369551721798512018653551932733534797088245807648116865267961293670324925276185521 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (889297895041540303796086382717735886795257369551721798512018653551932733534797088245807648116865267961293670324925276185521 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G026082F00AtanP5 * (q11EdgeS000G026082F00AtanDown ^ 2)) = q11EdgeS000G026082F00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G026082F00AtanDown ^ 2) 5 q11EdgeS000G026082F00AtanP5 q11EdgeS000G026082F00AtanP6 q11EdgeS000G026082F00AtanP5_exact hBridge19
def q11EdgeS000G026082F00AtanSeries : QI := ⟨((2476060880898937395624189719629599337601584250004939719585830707834762196232530778913038709475200849735637249149231708360038182967598786023323006848294570000101 : Rat) / (45045 * 2 ^ 520)), ((2476060881039556559073282115852455567869685772602084694836779094566120224479508919120370855971055547706589277107766533008686437614232882694707144072988753297691 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS000G026082F00AtanShifted : QI := ⟨((2476060880898937395624189719629599337601584250004939719585830707834762196232530778913038709475200849735637249149231708360038182967598786023323006848294570000101 : Rat) / (45045 * 2 ^ 520)), ((2476060881039556559073282115852455567869685772602084694836779094566120224479508919120370855971055547706589277107766533008686437614232882694707144072988753297691 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS000G026082F00AtanPositive : QI := ⟨((4585047482329986261927796810216396807782415078171019621444713846495905720256505361208664799617433838787428800923680906872450230802246237450433450774946073215566586149798343057 : Rat) / (859165191650390625 * 2 ^ 520)), ((4585047482332668359634060436748461522534545602354935682253481216137567288109716042294344123352408189528635995738220298880679086612663550736205574819332217354836100095586405999 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS000G026082F00AtanValue : QI := ⟨((1709500551315 : Rat) / 1099511627776), ((1709500551317 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_6e61ecf3282e23e8 : q11EdgeS000G026082F00AtanSeries.lo = N3.frac (2476060880898937395624189719629599337601584250004939719585830707834762196232530778913038709475200849735637249149231708360038182967598786023323006848294570000101) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G026082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_660ee7e2c497b262 : q11EdgeS000G026082F00AtanSeries.hi = N3.frac (2476060881039556559073282115852455567869685772602084694836779094566120224479508919120370855971055547706589277107766533008686437614232882694707144072988753297691) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G026082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G026082F00AtanSeries_exact : atser q11EdgeS000G026082F00AtanRatio = q11EdgeS000G026082F00AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G026082F00AtanRatio q11EdgeS000G026082F00AtanDown q11EdgeS000G026082F00AtanUp q11EdgeS000G026082F00AtanH0 q11EdgeS000G026082F00AtanP6 q11EdgeS000G026082F00AtanSeries
    q11EdgeS000G026082F00AtanDown_exact q11EdgeS000G026082F00AtanUp_exact q11EdgeS000G026082F00AtanH0_exact q11EdgeS000G026082F00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G026082F00AtanDown = N3.frac (17609780339) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G026082F00AtanUp = N3.frac (4402445085) (274877906944) := rfl
  have hBridge6 : q11EdgeS000G026082F00AtanH0 = N3.frac (8946730897666083937672517539929115022639493077197986600837821955239715009820596620377944349540814235138683045224603579212973) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_bc0473954828677f
  have hBridge7 : q11EdgeS000G026082F00AtanP6 = N3.frac (889297895041540303796086382717735886795257369551721798512018653551932733534797088245807648116865267961293670324925276185521) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_9ade2502846468fe
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (17609780339 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 17609780339 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G026082F00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (17609780339 : Int) * (8946730897666083937672517539929115022639493077197986600837821955239715009820596620377944349540814235138683045224603579212973 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (157549965860044025912749200795276377179346485075767713653819317994962871411901934282781371155779974195996503628148871948293641029137847 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G026082F00AtanDown * q11EdgeS000G026082F00AtanH0) = N3.frac (157549965860044025912749200795276377179346485075767713653819317994962871411901934282781371155779974195996503628148871948293641029137847) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (17609780339 : Int) * (889297895041540303796086382717735886795257369551721798512018653551932733534797088245807648116865267961293670324925276185521 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (15660340587616602030064409047528414805881852944776767771034665540520077566451595736945471520984204370056755888693016870215932622271619 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G026082F00AtanDown * q11EdgeS000G026082F00AtanP6) = N3.frac (15660340587616602030064409047528414805881852944776767771034665540520077566451595736945471520984204370056755888693016870215932622271619) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (15660340587616602030064409047528414805881852944776767771034665540520077566451595736945471520984204370056755888693016870215932622271619 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (15660340587616602030064409047528414805881852944776767771034665540520077566451595736945471520984204370056755888693016870215932622271619 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G026082F00AtanDown * q11EdgeS000G026082F00AtanP6) / (13 : Rat)) = N3.frac (15660340587616602030064409047528414805881852944776767771034665540520077566451595736945471520984204370056755888693016870215932622271619) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((157549965860044025912749200795276377179346485075767713653819317994962871411901934282781371155779974195996503628148871948293641029137847 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (15660340587616602030064409047528414805881852944776767771034665540520077566451595736945471520984204370056755888693016870215932622271619 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (2476060880898937395624189719629599337601584250004939719585830707834762196232530778913038709475200849735637249149231708360038182967598786023323006848294570000101 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G026082F00AtanDown * q11EdgeS000G026082F00AtanH0) - ((q11EdgeS000G026082F00AtanDown * q11EdgeS000G026082F00AtanP6) / (13 : Rat))) = N3.frac (2476060880898937395624189719629599337601584250004939719585830707834762196232530778913038709475200849735637249149231708360038182967598786023323006848294570000101) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((157549965860044025912749200795276377179346485075767713653819317994962871411901934282781371155779974195996503628148871948293641029137847 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (15660340587616602030064409047528414805881852944776767771034665540520077566451595736945471520984204370056755888693016870215932622271619 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (2476060880898937395624298245789871520653652596359639091500435469075669499233184049145234513612736359294094281266872128896322676285907428630233603261366912319771 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G026082F00AtanDown * q11EdgeS000G026082F00AtanH0) + ((q11EdgeS000G026082F00AtanDown * q11EdgeS000G026082F00AtanP6) / (13 : Rat))) = N3.frac (2476060880898937395624298245789871520653652596359639091500435469075669499233184049145234513612736359294094281266872128896322676285907428630233603261366912319771) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((4402445085 : Int) * 1099511627776 - (17609780339 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS000G026082F00AtanUp - q11EdgeS000G026082F00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((2476060880898937395624298245789871520653652596359639091500435469075669499233184049145234513612736359294094281266872128896322676285907428630233603261366912319771 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (2476060881039556559073282115852455567869685772602084694836779094566120224479508919120370855971055547706589277107766533008686437614232882694707144072988753297691 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G026082F00AtanDown * q11EdgeS000G026082F00AtanH0) + ((q11EdgeS000G026082F00AtanDown * q11EdgeS000G026082F00AtanP6) / (13 : Rat))) + (q11EdgeS000G026082F00AtanUp - q11EdgeS000G026082F00AtanDown)) = N3.frac (2476060881039556559073282115852455567869685772602084694836779094566120224479508919120370855971055547706589277107766533008686437614232882694707144072988753297691) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G026082F00AtanSeries.lo = N3.frac (2476060880898937395624189719629599337601584250004939719585830707834762196232530778913038709475200849735637249149231708360038182967598786023323006848294570000101) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6e61ecf3282e23e8
  have hBridge52 : q11EdgeS000G026082F00AtanSeries.hi = N3.frac (2476060881039556559073282115852455567869685772602084694836779094566120224479508919120370855971055547706589277107766533008686437614232882694707144072988753297691) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_660ee7e2c497b262
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (2476060880898937395624189719629599337601584250004939719585830707834762196232530778913038709475200849735637249149231708360038182967598786023323006848294570000101 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (2476060880898937395624189719629599337601584250004939719585830707834762196232530778913038709475200849735637249149231708360038182967598786023323006848294570000101 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G026082F00AtanDown * q11EdgeS000G026082F00AtanH0) - ((q11EdgeS000G026082F00AtanDown * q11EdgeS000G026082F00AtanP6) / (13 : Rat))) = q11EdgeS000G026082F00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (2476060881039556559073282115852455567869685772602084694836779094566120224479508919120370855971055547706589277107766533008686437614232882694707144072988753297691 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (2476060881039556559073282115852455567869685772602084694836779094566120224479508919120370855971055547706589277107766533008686437614232882694707144072988753297691 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G026082F00AtanDown * q11EdgeS000G026082F00AtanH0) + ((q11EdgeS000G026082F00AtanDown * q11EdgeS000G026082F00AtanP6) / (13 : Rat))) + (q11EdgeS000G026082F00AtanUp - q11EdgeS000G026082F00AtanDown)) = q11EdgeS000G026082F00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_38583865f19cd44e : q11EdgeS000G026082F00AtanShifted.lo = N3.frac (2476060880898937395624189719629599337601584250004939719585830707834762196232530778913038709475200849735637249149231708360038182967598786023323006848294570000101) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G026082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_140feddcc13237c3 : q11EdgeS000G026082F00AtanShifted.hi = N3.frac (2476060881039556559073282115852455567869685772602084694836779094566120224479508919120370855971055547706589277107766533008686437614232882694707144072988753297691) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G026082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G026082F00AtanShifted_exact : atanS q11EdgeS000G026082F00AtanReduced = q11EdgeS000G026082F00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G026082F00AtanReduced q11EdgeS000G026082F00AtanRatio q11EdgeS000G026082F00AtanIndex q11EdgeS000G026082F00AtanSeries q11EdgeS000G026082F00AtanShifted
    q11EdgeS000G026082F00AtanIndex_exact q11EdgeS000G026082F00AtanRatio_exact q11EdgeS000G026082F00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G026082F00AtanSeries.lo = N3.frac (2476060880898937395624189719629599337601584250004939719585830707834762196232530778913038709475200849735637249149231708360038182967598786023323006848294570000101) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6e61ecf3282e23e8
  have hBridge5 : q11EdgeS000G026082F00AtanSeries.hi = N3.frac (2476060881039556559073282115852455567869685772602084694836779094566120224479508919120370855971055547706589277107766533008686437614232882694707144072988753297691) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_660ee7e2c497b262
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (2476060880898937395624189719629599337601584250004939719585830707834762196232530778913038709475200849735637249149231708360038182967598786023323006848294570000101 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (2476060880898937395624189719629599337601584250004939719585830707834762196232530778913038709475200849735637249149231708360038182967598786023323006848294570000101 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G026082F00AtanSeries.lo) = N3.frac (2476060880898937395624189719629599337601584250004939719585830707834762196232530778913038709475200849735637249149231708360038182967598786023323006848294570000101) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (2476060881039556559073282115852455567869685772602084694836779094566120224479508919120370855971055547706589277107766533008686437614232882694707144072988753297691 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (2476060881039556559073282115852455567869685772602084694836779094566120224479508919120370855971055547706589277107766533008686437614232882694707144072988753297691 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G026082F00AtanSeries.hi) = N3.frac (2476060881039556559073282115852455567869685772602084694836779094566120224479508919120370855971055547706589277107766533008686437614232882694707144072988753297691) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G026082F00AtanShifted.lo = N3.frac (2476060880898937395624189719629599337601584250004939719585830707834762196232530778913038709475200849735637249149231708360038182967598786023323006848294570000101) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_38583865f19cd44e
  have hBridge17 : q11EdgeS000G026082F00AtanShifted.hi = N3.frac (2476060881039556559073282115852455567869685772602084694836779094566120224479508919120370855971055547706589277107766533008686437614232882694707144072988753297691) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_140feddcc13237c3
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (2476060880898937395624189719629599337601584250004939719585830707834762196232530778913038709475200849735637249149231708360038182967598786023323006848294570000101 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (2476060880898937395624189719629599337601584250004939719585830707834762196232530778913038709475200849735637249149231708360038182967598786023323006848294570000101 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G026082F00AtanSeries.lo) = q11EdgeS000G026082F00AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (2476060881039556559073282115852455567869685772602084694836779094566120224479508919120370855971055547706589277107766533008686437614232882694707144072988753297691 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (2476060881039556559073282115852455567869685772602084694836779094566120224479508919120370855971055547706589277107766533008686437614232882694707144072988753297691 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G026082F00AtanSeries.hi) = q11EdgeS000G026082F00AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G026082F00AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_3b254e116cf19c22 : q11EdgeS000G026082F00AtanPositive.lo = N3.frac (4585047482329986261927796810216396807782415078171019621444713846495905720256505361208664799617433838787428800923680906872450230802246237450433450774946073215566586149798343057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G026082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_39a7dd063bb5772f : q11EdgeS000G026082F00AtanPositive.hi = N3.frac (4585047482332668359634060436748461522534545602354935682253481216137567288109716042294344123352408189528635995738220298880679086612663550736205574819332217354836100095586405999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G026082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G026082F00AtanPositive_exact : atanP q11EdgeS000G026082F00AtanMagnitude = q11EdgeS000G026082F00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G026082F00AtanMagnitude q11EdgeS000G026082F00AtanReduced q11EdgeS000G026082F00AtanShifted q11EdgeS000G026082F00AtanPositive
    q11EdgeS000G026082F00AtanReduced_exact q11EdgeS000G026082F00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G026082F00AtanMagnitude = N3.frac (193769636509923333623) (3103414870000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (3103414870000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3103414869999999999 rfl
  have hInt7 : (1 : Int) * 3103414870000000000 < (193769636509923333623 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 190666221639923333622 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G026082F00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G026082F00AtanShifted.lo = N3.frac (2476060880898937395624189719629599337601584250004939719585830707834762196232530778913038709475200849735637249149231708360038182967598786023323006848294570000101) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_38583865f19cd44e
  have hBridge24 : q11EdgeS000G026082F00AtanShifted.hi = N3.frac (2476060881039556559073282115852455567869685772602084694836779094566120224479508919120370855971055547706589277107766533008686437614232882694707144072988753297691) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_140feddcc13237c3
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (2476060881039556559073282115852455567869685772602084694836779094566120224479508919120370855971055547706589277107766533008686437614232882694707144072988753297691 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4585047482329986261927796810216396807782415078171019621444713846495905720256505361208664799617433838787428800923680906872450230802246237450433450774946073215566586149798343057 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G026082F00AtanShifted.hi) = N3.frac (4585047482329986261927796810216396807782415078171019621444713846495905720256505361208664799617433838787428800923680906872450230802246237450433450774946073215566586149798343057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (2476060880898937395624189719629599337601584250004939719585830707834762196232530778913038709475200849735637249149231708360038182967598786023323006848294570000101 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4585047482332668359634060436748461522534545602354935682253481216137567288109716042294344123352408189528635995738220298880679086612663550736205574819332217354836100095586405999 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G026082F00AtanShifted.lo) = N3.frac (4585047482332668359634060436748461522534545602354935682253481216137567288109716042294344123352408189528635995738220298880679086612663550736205574819332217354836100095586405999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G026082F00AtanPositive.lo = N3.frac (4585047482329986261927796810216396807782415078171019621444713846495905720256505361208664799617433838787428800923680906872450230802246237450433450774946073215566586149798343057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3b254e116cf19c22
  have hBridge46 : q11EdgeS000G026082F00AtanPositive.hi = N3.frac (4585047482332668359634060436748461522534545602354935682253481216137567288109716042294344123352408189528635995738220298880679086612663550736205574819332217354836100095586405999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_39a7dd063bb5772f
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4585047482329986261927796810216396807782415078171019621444713846495905720256505361208664799617433838787428800923680906872450230802246237450433450774946073215566586149798343057 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4585047482329986261927796810216396807782415078171019621444713846495905720256505361208664799617433838787428800923680906872450230802246237450433450774946073215566586149798343057 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G026082F00AtanShifted.hi) = q11EdgeS000G026082F00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4585047482332668359634060436748461522534545602354935682253481216137567288109716042294344123352408189528635995738220298880679086612663550736205574819332217354836100095586405999 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4585047482332668359634060436748461522534545602354935682253481216137567288109716042294344123352408189528635995738220298880679086612663550736205574819332217354836100095586405999 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G026082F00AtanShifted.lo) = q11EdgeS000G026082F00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G026082F00AtanValue_exact : atanI q11EdgeS000G026082F00AtanArgument = q11EdgeS000G026082F00AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G026082F00AtanArgument q11EdgeS000G026082F00AtanMagnitude q11EdgeS000G026082F00AtanPositive q11EdgeS000G026082F00AtanValue
    q11EdgeS000G026082F00AtanMagnitude_exact q11EdgeS000G026082F00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G026082F00AtanArgument = N3.frac (193769636509923333623) (3103414870000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (3103414870000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3103414869999999999 rfl
  have hInt7 : (0 : Int) * 3103414870000000000 ≤ (193769636509923333623 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 193769636509923333623 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G026082F00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G026082F00AtanPositive.lo = N3.frac (4585047482329986261927796810216396807782415078171019621444713846495905720256505361208664799617433838787428800923680906872450230802246237450433450774946073215566586149798343057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3b254e116cf19c22
  have hBridge10 : q11EdgeS000G026082F00AtanPositive.hi = N3.frac (4585047482332668359634060436748461522534545602354935682253481216137567288109716042294344123352408189528635995738220298880679086612663550736205574819332217354836100095586405999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_39a7dd063bb5772f
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1709500551315 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4585047482329986261927796810216396807782415078171019621444713846495905720256505361208664799617433838787428800923680906872450230802246237450433450774946073215566586149798343057 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1895007116702696271054776818914865038712318231088175277263288818057885576543184948380779881813377340318224621447481114641447493956441849252941742777249183680112748749737951232 rfl
  have hInt13 : (4585047482329986261927796810216396807782415078171019621444713846495905720256505361208664799617433838787428800923680906872450230802246237450433450774946073215566586149798343057 : Int) * 1099511627776 < ((1709500551315 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1053990481950937939640105778957119037519654588192021791582208375459921360637786358113558144363029714859009192283037753330756332465746301348801927728019654719887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS000G026082F00AtanPositive.lo) = N3.frac (1709500551315) 1099511627776 := root129_rdn_cert (1709500551315 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1709500551317 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4585047482332668359634060436748461522534545602354935682253481216137567288109716042294344123352408189528635995738220298880679086612663550736205574819332217354836100095586405999 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1895007132917257979611310596331033971954027429805587855234987920124028427747101804474962260710445174957944146358037085515179456226112867699195889540366067385878453218101428223 rfl
  have hInt17 : (4585047482332668359634060436748461522534545602354935682253481216137567288109716042294344123352408189528635995738220298880679086612663550736205574819332217354836100095586405999 : Int) * 1099511627776 ≤ (1709500551317 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1053990465736376231083572001540950104277945389474609213610509273393778509433869502019375765465961880219289667372481782457024370196075282902547780964902771014121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS000G026082F00AtanPositive.hi) = N3.frac (1709500551317) 1099511627776 := root129_rup_cert (1709500551317 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G026082F00AtanValue.lo = N3.frac (1709500551315) (1099511627776) := rfl
  have hBridge20 : q11EdgeS000G026082F00AtanValue.hi = N3.frac (1709500551317) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1709500551315 : Int) * 1099511627776 = (1709500551315 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G026082F00AtanPositive.lo) = q11EdgeS000G026082F00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1709500551317 : Int) * 1099511627776 = (1709500551317 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G026082F00AtanPositive.hi) = q11EdgeS000G026082F00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G026082F00 : EV := ⟨⟨((292553126549 : Rat) / 1099511627776), ((292553126553 : Rat) / 1099511627776)⟩, ⟨((2345654193523 : Rat) / 2199023255552), ((2345654193525 : Rat) / 2199023255552)⟩, ⟨((1709500551315 : Rat) / 1099511627776), ((1709500551317 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS000G026082F00AtU_exact : edge q11EdgeS000G026082F00U q11EdgeS000G026082Y = q11EdgeS000G026082F00 := by
  refine q11Edge082_exact q11EdgeS000G026082F00U q11EdgeS000G026082Y q11EdgeS000G026082F00LogArgument q11EdgeS000G026082F00AtanArgument q11EdgeS000G026082F00LogValue q11EdgeS000G026082F00AtanValue q11EdgeS000G026082F00
    q11EdgeS000G026082F00LogArgument_exact q11EdgeS000G026082F00AtanArgument_exact q11EdgeS000G026082F00LogValue_exact q11EdgeS000G026082F00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G026082F00U = N3.frac (581308909529770000869) (200082645882704405000) := rfl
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
  have hInt18 : (0 : Int) * 200082645882704405000 ≤ (581308909529770000869 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 581308909529770000869 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G026082F00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (40016529176540881 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40016529176540880 rfl
  have hInt22 : (0 : Int) * 40016529176540881 ≤ (1862048922000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1862048922000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G026082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G026082F00LogValue.lo = N3.frac (2345654193523) (1099511627776) := rfl
  have hBridge25 : q11EdgeS000G026082F00LogValue.hi = N3.frac (2345654193525) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (2345654193523 : Int) * (2199023255552 : Int) = (2345654193523 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G026082F00LogValue.lo) = N3.frac (2345654193523) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (2345654193525 : Int) * (2199023255552 : Int) = (2345654193525 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G026082F00LogValue.hi) = N3.frac (2345654193525) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G026082F00AtanValue.lo = N3.frac (1709500551315) (1099511627776) := rfl
  have hBridge37 : q11EdgeS000G026082F00AtanValue.hi = N3.frac (1709500551317) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((2345654193523 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (146630937971 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G026082F00LogValue.lo) - (1 : Rat)) = N3.frac (146630937971) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (200082645882704405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (439986391328442609413191106560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (581308909529770000869 : Int) * (146630937971 : Int) * (439986391328442609413191106560000 : Int) = (85237870655249355775318955096799 : Int) * 200082645882704405000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS000G026082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G026082F00LogValue.lo) - (1 : Rat))) = N3.frac (85237870655249355775318955096799) (439986391328442609413191106560000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (40016529176540881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (343739368225345788604055552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (1862048922000000 : Int) * (1709500551315 : Int) * (343739368225345788604055552 : Int) = (24868544208863292440859375 : Int) * 40016529176540881 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS000G026082Y * q11EdgeS000G026082F00AtanValue.lo) = N3.frac (24868544208863292440859375) (343739368225345788604055552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (439986391328442609413191106560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (343739368225345788604055552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (439986391328442609413191106560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((85237870655249355775318955096799 : Int) * 343739368225345788604055552 + (24868544208863292440859375 : Int) * 439986391328442609413191106560000) * (439986391328442609413191106560000 : Int) = (117069607242594370099618955096799 : Int) * 439986391328442609413191106560000 * 343739368225345788604055552 := rfl
  have hBridge57 : ((q11EdgeS000G026082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G026082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS000G026082Y * q11EdgeS000G026082F00AtanValue.lo)) = N3.frac (117069607242594370099618955096799) (439986391328442609413191106560000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((2345654193525 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (146630937973 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G026082F00LogValue.hi) - (1 : Rat)) = N3.frac (146630937973) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (200082645882704405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (439986391328442609413191106560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (581308909529770000869 : Int) * (146630937973 : Int) * (439986391328442609413191106560000 : Int) = (85237870656411973594378495098537 : Int) * 200082645882704405000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS000G026082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G026082F00LogValue.hi) - (1 : Rat))) = N3.frac (85237870656411973594378495098537) (439986391328442609413191106560000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (40016529176540881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (343739368225345788604055552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (1862048922000000 : Int) * (1709500551317 : Int) * (343739368225345788604055552 : Int) = (24868544208892386955265625 : Int) * 40016529176540881 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS000G026082Y * q11EdgeS000G026082F00AtanValue.hi) = N3.frac (24868544208892386955265625) (343739368225345788604055552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (439986391328442609413191106560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (343739368225345788604055552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (439986391328442609413191106560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((85237870656411973594378495098537 : Int) * 343739368225345788604055552 + (24868544208892386955265625 : Int) * 439986391328442609413191106560000) * (439986391328442609413191106560000 : Int) = (117069607243794228897118495098537 : Int) * 439986391328442609413191106560000 * 343739368225345788604055552 := rfl
  have hBridge77 : ((q11EdgeS000G026082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G026082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS000G026082Y * q11EdgeS000G026082F00AtanValue.hi)) = N3.frac (117069607243794228897118495098537) (439986391328442609413191106560000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (439986391328442609413191106560000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (292553126549 : Int) * 439986391328442609413191106560000 ≤ (117069607242594370099618955096799 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 254227854784344168456696075649024 rfl
  have hInt80 : (117069607242594370099618955096799 : Int) * 1099511627776 < ((292553126549 : Int)+1) * 439986391328442609413191106560000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 185758536544098440956495030910975 rfl
  have hBridge81 : (rdn ((q11EdgeS000G026082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G026082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS000G026082Y * q11EdgeS000G026082F00AtanValue.lo))) = N3.frac (292553126549) 1099511627776 := root129_rdn_cert (292553126549 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (439986391328442609413191106560000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((292553126553 : Int)-1) * 439986391328442609413191106560000 < (117069607243794228897118495098537 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 253527380339089526139297005043711 rfl
  have hInt84 : (117069607243794228897118495098537 : Int) * 1099511627776 ≤ (292553126553 : Int) * 439986391328442609413191106560000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 186459010989353083273894101516288 rfl
  have hBridge85 : (rup ((q11EdgeS000G026082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G026082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS000G026082Y * q11EdgeS000G026082F00AtanValue.hi))) = N3.frac (292553126553) 1099511627776 := root129_rup_cert (292553126553 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G026082F00.g.lo = N3.frac (292553126549) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (292553126549 : Int) * 1099511627776 = (292553126549 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G026082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G026082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS000G026082Y * q11EdgeS000G026082F00AtanValue.lo))) = q11EdgeS000G026082F00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G026082F00.g.hi = N3.frac (292553126553) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (292553126553 : Int) * 1099511627776 = (292553126553 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G026082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G026082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS000G026082Y * q11EdgeS000G026082F00AtanValue.hi))) = q11EdgeS000G026082F00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G026082F00.l.lo = N3.frac (2345654193523) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (2345654193523 : Int) * 2199023255552 = (2345654193523 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G026082F00LogValue.lo) = q11EdgeS000G026082F00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G026082F00.l.hi = N3.frac (2345654193525) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (2345654193525 : Int) * 2199023255552 = (2345654193525 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G026082F00LogValue.hi) = q11EdgeS000G026082F00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G026082F00.a.lo = N3.frac (1709500551315) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1709500551315 : Int) * 1099511627776 = (1709500551315 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS000G026082F00AtanValue.lo = q11EdgeS000G026082F00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G026082F00.a.hi = N3.frac (1709500551317) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1709500551317 : Int) * 1099511627776 = (1709500551317 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS000G026082F00AtanValue.hi = q11EdgeS000G026082F00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G026082F00_exact : edge (q11EdgeS000G026082X + frequencyEdge 0) q11EdgeS000G026082Y = q11EdgeS000G026082F00 := by
  rw [q11EdgeS000G026082F00U_exact]
  exact q11EdgeS000G026082F00AtU_exact

end Li2Lean.P0.Q11Data
end
