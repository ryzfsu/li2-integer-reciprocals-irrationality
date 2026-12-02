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
def q11EdgeS000G026082P00U : Rat := ((431246925117741697119 : Rat) / 200082645882704405000)
def q11EdgeS000G026082P00LogArgument : Rat := ((186060591078205148719663325390462332900161 : Rat) / 40033065183423689990269516606404025000000)
def q11EdgeS000G026082P00AtanArgument : Rat := ((143748975039247232373 : Rat) / 3103414870000000000)
theorem q11EdgeS000G026082P00U_exact : q11EdgeS000G026082X - pinnedEdge 0 = q11EdgeS000G026082P00U := by
  have hBridge1 : q11EdgeS000G026082X = N3.frac (481267586588417798369) (200082645882704405000) := rfl
  have hBridge2 : pinnedEdge 0 = N3.frac (8) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200082645882704405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (200082645882704405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((481267586588417798369 : Int) * 32 - (8 : Int) * 200082645882704405000) * (200082645882704405000 : Int) = (431246925117741697119 : Int) * 200082645882704405000 * 32 := rfl
  have hBridge7 : (q11EdgeS000G026082X - pinnedEdge 0) = N3.frac (431246925117741697119) (200082645882704405000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G026082P00U = N3.frac (431246925117741697119) (200082645882704405000) := rfl
  have hInt9 : (200082645882704405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (200082645882704405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (431246925117741697119 : Int) * 200082645882704405000 = (431246925117741697119 : Int) * 200082645882704405000 := rfl
  have hBridge12 : (q11EdgeS000G026082X - pinnedEdge 0) = q11EdgeS000G026082P00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G026082P00LogArgument_exact : q11EdgeS000G026082P00U ^ 2 + q11EdgeS000G026082Y ^ 2 = q11EdgeS000G026082P00LogArgument := by
  have hBridge1 : q11EdgeS000G026082P00U = N3.frac (431246925117741697119) (200082645882704405000) := rfl
  have hInt2 : (200082645882704405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (200082645882704405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (40033065183423689990269516606404025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (431246925117741697119 : Int) * (431246925117741697119 : Int) * (40033065183423689990269516606404025000000 : Int) = (185973910423507114667563325390462332900161 : Int) * 200082645882704405000 * 200082645882704405000 := rfl
  have hBridge6 : (q11EdgeS000G026082P00U * q11EdgeS000G026082P00U) = N3.frac (185973910423507114667563325390462332900161) (40033065183423689990269516606404025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G026082P00U ^ 2) = (q11EdgeS000G026082P00U * q11EdgeS000G026082P00U) := pow_two q11EdgeS000G026082P00U
  have hBridge8 : (q11EdgeS000G026082P00U ^ 2) = N3.frac (185973910423507114667563325390462332900161) (40033065183423689990269516606404025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((185973910423507114667563325390462332900161 : Int) * 1601322607336947599610780664256161 + (3467226187921362084000000000000 : Int) * 40033065183423689990269516606404025000000) * (40033065183423689990269516606404025000000 : Int) = (186060591078205148719663325390462332900161 : Int) * 40033065183423689990269516606404025000000 * 1601322607336947599610780664256161 := rfl
  have hBridge21 : ((q11EdgeS000G026082P00U ^ 2) + (q11EdgeS000G026082Y ^ 2)) = N3.frac (186060591078205148719663325390462332900161) (40033065183423689990269516606404025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G026082P00LogArgument = N3.frac (186060591078205148719663325390462332900161) (40033065183423689990269516606404025000000) := rfl
  have hInt23 : (40033065183423689990269516606404025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (40033065183423689990269516606404025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (186060591078205148719663325390462332900161 : Int) * 40033065183423689990269516606404025000000 = (186060591078205148719663325390462332900161 : Int) * 40033065183423689990269516606404025000000 := rfl
  have hBridge26 : ((q11EdgeS000G026082P00U ^ 2) + (q11EdgeS000G026082Y ^ 2)) = q11EdgeS000G026082P00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G026082P00AtanArgument_exact : q11EdgeS000G026082P00U / q11EdgeS000G026082Y = q11EdgeS000G026082P00AtanArgument := by
  have hBridge1 : q11EdgeS000G026082P00U = N3.frac (431246925117741697119) (200082645882704405000) := rfl
  have hBridge2 : q11EdgeS000G026082Y = N3.frac (1862048922000000) (40016529176540881) := rfl
  have hInt3 : (200082645882704405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (40016529176540881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3103414870000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1862048922000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (431246925117741697119 : Int) * 40016529176540881 * (3103414870000000000 : Int) = (143748975039247232373 : Int) * 200082645882704405000 * (1862048922000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G026082P00U / q11EdgeS000G026082Y) = N3.frac (143748975039247232373) (3103414870000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G026082P00AtanArgument = N3.frac (143748975039247232373) (3103414870000000000) := rfl
  have hInt10 : (3103414870000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (3103414870000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (143748975039247232373 : Int) * 3103414870000000000 = (143748975039247232373 : Int) * 3103414870000000000 := rfl
  have hBridge13 : (q11EdgeS000G026082P00U / q11EdgeS000G026082Y) = q11EdgeS000G026082P00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G026082P00LogK : Int := 2
def q11EdgeS000G026082P00LogDown : Rat := ((1277542591505 : Rat) / 1099511627776)
def q11EdgeS000G026082P00LogUp : Rat := ((638771295753 : Rat) / 549755813888)
def q11EdgeS000G026082P00LogY : Rat := ((178030963729 : Rat) / 2377054219281)
theorem q11EdgeS000G026082P00LogK_exact : logRed q11EdgeS000G026082P00LogArgument = q11EdgeS000G026082P00LogK := by
  have hBridge1 : q11EdgeS000G026082P00LogArgument = N3.frac (186060591078205148719663325390462332900161) (40033065183423689990269516606404025000000) := rfl
  have hInt2 : (40033065183423689990269516606404025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-13997888658374457842210054760685875210559 : Int) * 186060591078205148719663325390462332900161 + (65057607397558724991882939488126082641560 : Int) * 40033065183423689990269516606404025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G026082P00LogArgument.num = (186060591078205148719663325390462332900161 : Int) ∧ q11EdgeS000G026082P00LogArgument.den = (40033065183423689990269516606404025000000 : Nat) := N3.canonical hInt2 (-13997888658374457842210054760685875210559) (65057607397558724991882939488126082641560) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 137 ≤ 186060591078205148719663325390462332900161 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (186060591078205148719663325390462332900161 : Nat) < 2 ^ (137 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 186060591078205148719663325390462332900161 = 137 := N3.log2 hInt5 hInt6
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
  have hInt21 : (186060591078205148719663325390462332900161 : Int) * 1 * (320264521467389519922156132851232200000000 : Int) = (186060591078205148719663325390462332900161 : Int) * 40033065183423689990269516606404025000000 * (8 : Int) := rfl
  have hBridge22 : (q11EdgeS000G026082P00LogArgument / pow2z (3 : Int)) = N3.frac (186060591078205148719663325390462332900161) (320264521467389519922156132851232200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt41 : (186060591078205148719663325390462332900161 : Int) * 3 ≤ (4 : Int) * 320264521467389519922156132851232200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 722876312634942633529634555233541801299517 rfl
  have hBridge42 : (q11EdgeS000G026082P00LogArgument / pow2z (3 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (320264521467389519922156132851232200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 320264521467389519922156132851232199999999 rfl
  have hInt44 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt45 : (186060591078205148719663325390462332900161 : Int) * 3 < (2 : Int) * 320264521467389519922156132851232200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 82347269700163593685322289531077401299516 rfl
  have hBridge46 : (q11EdgeS000G026082P00LogArgument / pow2z (3 : Int)) < ((2 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge38] using N3.lt hInt43 hInt44 hInt45
  have hInt47 : (137 : Int) - 134 = 3 := rfl
  have he : (Nat.log2 q11EdgeS000G026082P00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G026082P00LogArgument.den : Int) = 3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 186060591078205148719663325390462332900161 : Int) - (Nat.log2 40033065183423689990269516606404025000000 : Int)) = 3
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_lower q11EdgeS000G026082P00LogArgument 3 he hBridge42 hBridge46
theorem q11EdgeS000G026082P00LogDown_exact : rdn (q11EdgeS000G026082P00LogArgument / pow2z q11EdgeS000G026082P00LogK) = q11EdgeS000G026082P00LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G026082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G026082P00LogK]
  have hBridge8 : pow2z q11EdgeS000G026082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G026082P00LogArgument = N3.frac (186060591078205148719663325390462332900161) (40033065183423689990269516606404025000000) := rfl
  have hInt10 : (40033065183423689990269516606404025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (160132260733694759961078066425616100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (186060591078205148719663325390462332900161 : Int) * 1 * (160132260733694759961078066425616100000000 : Int) = (186060591078205148719663325390462332900161 : Int) * 40033065183423689990269516606404025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G026082P00LogArgument / pow2z q11EdgeS000G026082P00LogK) = N3.frac (186060591078205148719663325390462332900161) (160132260733694759961078066425616100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (160132260733694759961078066425616100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1277542591505 : Int) * 160132260733694759961078066425616100000000 ≤ (186060591078205148719663325390462332900161 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 83289670906599283760265722019189502471936 rfl
  have hInt18 : (186060591078205148719663325390462332900161 : Int) * 1099511627776 < ((1277542591505 : Int)+1) * 160132260733694759961078066425616100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 76842589827095476200812344406426597528063 rfl
  have hBridge19 : (rdn (q11EdgeS000G026082P00LogArgument / pow2z q11EdgeS000G026082P00LogK)) = N3.frac (1277542591505) 1099511627776 := root129_rdn_cert (1277542591505 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G026082P00LogDown = N3.frac (1277542591505) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1277542591505 : Int) * 1099511627776 = (1277542591505 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G026082P00LogArgument / pow2z q11EdgeS000G026082P00LogK)) = q11EdgeS000G026082P00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G026082P00LogUp_exact : rup (q11EdgeS000G026082P00LogArgument / pow2z q11EdgeS000G026082P00LogK) = q11EdgeS000G026082P00LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G026082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G026082P00LogK]
  have hBridge8 : pow2z q11EdgeS000G026082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G026082P00LogArgument = N3.frac (186060591078205148719663325390462332900161) (40033065183423689990269516606404025000000) := rfl
  have hInt10 : (40033065183423689990269516606404025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (160132260733694759961078066425616100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (186060591078205148719663325390462332900161 : Int) * 1 * (160132260733694759961078066425616100000000 : Int) = (186060591078205148719663325390462332900161 : Int) * 40033065183423689990269516606404025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G026082P00LogArgument / pow2z q11EdgeS000G026082P00LogK) = N3.frac (186060591078205148719663325390462332900161) (160132260733694759961078066425616100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (160132260733694759961078066425616100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1277542591506 : Int)-1) * 160132260733694759961078066425616100000000 < (186060591078205148719663325390462332900161 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 83289670906599283760265722019189502471935 rfl
  have hInt18 : (186060591078205148719663325390462332900161 : Int) * 1099511627776 ≤ (1277542591506 : Int) * 160132260733694759961078066425616100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 76842589827095476200812344406426597528064 rfl
  have hBridge19 : (rup (q11EdgeS000G026082P00LogArgument / pow2z q11EdgeS000G026082P00LogK)) = N3.frac (1277542591506) 1099511627776 := root129_rup_cert (1277542591506 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G026082P00LogUp = N3.frac (638771295753) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1277542591506 : Int) * 549755813888 = (638771295753 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G026082P00LogArgument / pow2z q11EdgeS000G026082P00LogK)) = q11EdgeS000G026082P00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G026082P00LogY_exact : logCoordinate q11EdgeS000G026082P00LogDown = q11EdgeS000G026082P00LogY := by
  have hBridge1 : q11EdgeS000G026082P00LogDown = N3.frac (1277542591505) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1277542591505 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (178030963729 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS000G026082P00LogDown - (1 : Rat)) = N3.frac (178030963729) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1277542591505 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2377054219281 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS000G026082P00LogDown + (1 : Rat)) = N3.frac (2377054219281) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2377054219281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2377054219281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (178030963729 : Int) * 1099511627776 * (2377054219281 : Int) = (178030963729 : Int) * 1099511627776 * (2377054219281 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G026082P00LogDown - (1 : Rat)) / (q11EdgeS000G026082P00LogDown + (1 : Rat))) = N3.frac (178030963729) (2377054219281) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G026082P00LogDown = ((q11EdgeS000G026082P00LogDown - (1 : Rat)) / (q11EdgeS000G026082P00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G026082P00LogDown = N3.frac (178030963729) (2377054219281) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G026082P00LogY = N3.frac (178030963729) (2377054219281) := rfl
  have hInt23 : (2377054219281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2377054219281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (178030963729 : Int) * 2377054219281 = (178030963729 : Int) * 2377054219281 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G026082P00LogDown = q11EdgeS000G026082P00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G026082P00LogH0 : Rat := ((105790417546694849457017027254260170099986332165189772265608837063734536952446607201627445015394800541029893403393106295814492 : Rat) / 105592315462936899291229334331486405583833524302954241604320396622687106348730149992796571128354839445158610558666533867614685)
def q11EdgeS000G026082P00LogH1 : Rat := ((6250258194116212297399115187949535938749512361109345720907163319143074963167686849375124494717856927 : Rat) / 18687626161141620620192884672673719739776374892725086334038548447925894210681158904706165775352993085)
def q11EdgeS000G026082P00LogH2 : Rat := ((664125501370141820418260196918067577311374852219017059869675751779706224352 : Rat) / 3307318056314090077244608028729583616324312682230077637246407455644987747485)
def q11EdgeS000G026082P00LogH3 : Rat := ((16796895963462883310051729892029898206149273594331 : Rat) / 117065192029215876799461226567954109331932116103577)
def q11EdgeS000G026082P00LogH4 : Rat := ((2312574429327190273185020 : Rat) / 20718084791805882917908857)
def q11EdgeS000G026082P00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G026082P00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G026082P00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G026082P00LogP1 : Rat := ((31695024046276513585441 : Rat) / 5650386761401604432156961)
def q11EdgeS000G026082P00LogP2 : Rat := ((1004574549294046419595272800791505437207164481 : Rat) / 31926870553422511854398516336714757090526940755521)
def q11EdgeS000G026082P00LogP3 : Rat := ((31840014496152192104180450379893910267062186619910309462134333921121 : Rat) / 180399166708041276940614983385250015435871600848913325667985861216999331681)
def q11EdgeS000G026082P00LogP4 : Rat := ((1009170025089336499786435169650986067382904942360543607833633896459338195172483516187999361 : Rat) / 1019325063334997488374157345782202894896893175966822890947557188068685138764426849347609042291981441)
def q11EdgeS000G026082P00LogP5 : Rat := ((31985668211987992880873572928599789152848243703542857120960813670971310280580229122530411258013249073926726903201 : Rat) / 5759580843432921779521600054444713031845464961979322269326567088510205800839826363243449334273900333372287848654538210960801)
def q11EdgeS000G026082P00LogP6 : Rat := ((1013786523115181731622587727027836492752766375963069639684221708022083264742138375137519808057527208916208355682744061496167743049896641 : Rat) / 32543859348955668208646398911302561978615714537760323376378414404111465471257559788038597140650141124933164671084328346007390515803434632000650285761)
theorem q11EdgeS000G026082P00LogH6_exact : hsum (q11EdgeS000G026082P00LogY ^ 2) 6 0 = q11EdgeS000G026082P00LogH6 := by
  have hBridge1 : q11EdgeS000G026082P00LogY = N3.frac (178030963729) (2377054219281) := rfl
  have hInt2 : (2377054219281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2377054219281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5650386761401604432156961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (178030963729 : Int) * (178030963729 : Int) * (5650386761401604432156961 : Int) = (31695024046276513585441 : Int) * 2377054219281 * 2377054219281 := rfl
  have hBridge6 : (q11EdgeS000G026082P00LogY * q11EdgeS000G026082P00LogY) = N3.frac (31695024046276513585441) (5650386761401604432156961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G026082P00LogY ^ 2) = (q11EdgeS000G026082P00LogY * q11EdgeS000G026082P00LogY) := pow_two q11EdgeS000G026082P00LogY
  have hBridge8 : (q11EdgeS000G026082P00LogY ^ 2) = N3.frac (31695024046276513585441) (5650386761401604432156961) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G026082P00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G026082P00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G026082P00LogH5_exact : hsum (q11EdgeS000G026082P00LogY ^ 2) 5 1 = q11EdgeS000G026082P00LogH5 := by
  have hBridge1 : q11EdgeS000G026082P00LogY = N3.frac (178030963729) (2377054219281) := rfl
  have hInt2 : (2377054219281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2377054219281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5650386761401604432156961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (178030963729 : Int) * (178030963729 : Int) * (5650386761401604432156961 : Int) = (31695024046276513585441 : Int) * 2377054219281 * 2377054219281 := rfl
  have hBridge6 : (q11EdgeS000G026082P00LogY * q11EdgeS000G026082P00LogY) = N3.frac (31695024046276513585441) (5650386761401604432156961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G026082P00LogY ^ 2) = (q11EdgeS000G026082P00LogY * q11EdgeS000G026082P00LogY) := pow_two q11EdgeS000G026082P00LogY
  have hBridge8 : (q11EdgeS000G026082P00LogY ^ 2) = N3.frac (31695024046276513585441) (5650386761401604432156961) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G026082P00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G026082P00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5650386761401604432156961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (31695024046276513585441 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5650386761401604432156961 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G026082P00LogY ^ 2) * q11EdgeS000G026082P00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G026082P00LogY ^ 2) * q11EdgeS000G026082P00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G026082P00LogY ^ 2) * q11EdgeS000G026082P00LogH6)) = q11EdgeS000G026082P00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G026082P00LogY ^ 2) 5 0 q11EdgeS000G026082P00LogH6 q11EdgeS000G026082P00LogH5 q11EdgeS000G026082P00LogH6_exact hBridge32
theorem q11EdgeS000G026082P00LogH4_exact : hsum (q11EdgeS000G026082P00LogY ^ 2) 4 2 = q11EdgeS000G026082P00LogH4 := by
  have hBridge1 : q11EdgeS000G026082P00LogY = N3.frac (178030963729) (2377054219281) := rfl
  have hInt2 : (2377054219281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2377054219281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5650386761401604432156961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (178030963729 : Int) * (178030963729 : Int) * (5650386761401604432156961 : Int) = (31695024046276513585441 : Int) * 2377054219281 * 2377054219281 := rfl
  have hBridge6 : (q11EdgeS000G026082P00LogY * q11EdgeS000G026082P00LogY) = N3.frac (31695024046276513585441) (5650386761401604432156961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G026082P00LogY ^ 2) = (q11EdgeS000G026082P00LogY * q11EdgeS000G026082P00LogY) := pow_two q11EdgeS000G026082P00LogY
  have hBridge8 : (q11EdgeS000G026082P00LogY ^ 2) = N3.frac (31695024046276513585441) (5650386761401604432156961) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G026082P00LogH4 = N3.frac (2312574429327190273185020) (20718084791805882917908857) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G026082P00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5650386761401604432156961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (62154254375417648753726571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (31695024046276513585441 : Int) * (1 : Int) * (62154254375417648753726571 : Int) = (31695024046276513585441 : Int) * 5650386761401604432156961 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G026082P00LogY ^ 2) * q11EdgeS000G026082P00LogH5) = N3.frac (31695024046276513585441) (62154254375417648753726571) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (62154254375417648753726571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (20718084791805882917908857 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 62154254375417648753726571 + (31695024046276513585441 : Int) * 9) * (20718084791805882917908857 : Int) = (2312574429327190273185020 : Int) * 9 * 62154254375417648753726571 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G026082P00LogY ^ 2) * q11EdgeS000G026082P00LogH5)) = N3.frac (2312574429327190273185020) (20718084791805882917908857) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (20718084791805882917908857 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (20718084791805882917908857 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2312574429327190273185020 : Int) * 20718084791805882917908857 = (2312574429327190273185020 : Int) * 20718084791805882917908857 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G026082P00LogY ^ 2) * q11EdgeS000G026082P00LogH5)) = q11EdgeS000G026082P00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G026082P00LogY ^ 2) 4 1 q11EdgeS000G026082P00LogH5 q11EdgeS000G026082P00LogH4 q11EdgeS000G026082P00LogH5_exact hBridge32
theorem q11EdgeS000G026082P00LogH3_exact : hsum (q11EdgeS000G026082P00LogY ^ 2) 3 3 = q11EdgeS000G026082P00LogH3 := by
  have hBridge1 : q11EdgeS000G026082P00LogY = N3.frac (178030963729) (2377054219281) := rfl
  have hInt2 : (2377054219281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2377054219281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5650386761401604432156961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (178030963729 : Int) * (178030963729 : Int) * (5650386761401604432156961 : Int) = (31695024046276513585441 : Int) * 2377054219281 * 2377054219281 := rfl
  have hBridge6 : (q11EdgeS000G026082P00LogY * q11EdgeS000G026082P00LogY) = N3.frac (31695024046276513585441) (5650386761401604432156961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G026082P00LogY ^ 2) = (q11EdgeS000G026082P00LogY * q11EdgeS000G026082P00LogY) := pow_two q11EdgeS000G026082P00LogY
  have hBridge8 : (q11EdgeS000G026082P00LogY ^ 2) = N3.frac (31695024046276513585441) (5650386761401604432156961) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G026082P00LogH3 = N3.frac (16796895963462883310051729892029898206149273594331) (117065192029215876799461226567954109331932116103577) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G026082P00LogH4 = N3.frac (2312574429327190273185020) (20718084791805882917908857) := rfl
  have hInt19 : (5650386761401604432156961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (20718084791805882917908857 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (117065192029215876799461226567954109331932116103577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (31695024046276513585441 : Int) * (2312574429327190273185020 : Int) * (117065192029215876799461226567954109331932116103577 : Int) = (73297102146329481557268953750739730158971293820 : Int) * 5650386761401604432156961 * 20718084791805882917908857 := rfl
  have hBridge23 : ((q11EdgeS000G026082P00LogY ^ 2) * q11EdgeS000G026082P00LogH4) = N3.frac (73297102146329481557268953750739730158971293820) (117065192029215876799461226567954109331932116103577) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (117065192029215876799461226567954109331932116103577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (117065192029215876799461226567954109331932116103577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 117065192029215876799461226567954109331932116103577 + (73297102146329481557268953750739730158971293820 : Int) * 7) * (117065192029215876799461226567954109331932116103577 : Int) = (16796895963462883310051729892029898206149273594331 : Int) * 7 * 117065192029215876799461226567954109331932116103577 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G026082P00LogY ^ 2) * q11EdgeS000G026082P00LogH4)) = N3.frac (16796895963462883310051729892029898206149273594331) (117065192029215876799461226567954109331932116103577) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (117065192029215876799461226567954109331932116103577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (117065192029215876799461226567954109331932116103577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (16796895963462883310051729892029898206149273594331 : Int) * 117065192029215876799461226567954109331932116103577 = (16796895963462883310051729892029898206149273594331 : Int) * 117065192029215876799461226567954109331932116103577 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G026082P00LogY ^ 2) * q11EdgeS000G026082P00LogH4)) = q11EdgeS000G026082P00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G026082P00LogY ^ 2) 3 2 q11EdgeS000G026082P00LogH4 q11EdgeS000G026082P00LogH3 q11EdgeS000G026082P00LogH4_exact hBridge32
theorem q11EdgeS000G026082P00LogH2_exact : hsum (q11EdgeS000G026082P00LogY ^ 2) 2 4 = q11EdgeS000G026082P00LogH2 := by
  have hBridge1 : q11EdgeS000G026082P00LogY = N3.frac (178030963729) (2377054219281) := rfl
  have hInt2 : (2377054219281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2377054219281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5650386761401604432156961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (178030963729 : Int) * (178030963729 : Int) * (5650386761401604432156961 : Int) = (31695024046276513585441 : Int) * 2377054219281 * 2377054219281 := rfl
  have hBridge6 : (q11EdgeS000G026082P00LogY * q11EdgeS000G026082P00LogY) = N3.frac (31695024046276513585441) (5650386761401604432156961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G026082P00LogY ^ 2) = (q11EdgeS000G026082P00LogY * q11EdgeS000G026082P00LogY) := pow_two q11EdgeS000G026082P00LogY
  have hBridge8 : (q11EdgeS000G026082P00LogY ^ 2) = N3.frac (31695024046276513585441) (5650386761401604432156961) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G026082P00LogH2 = N3.frac (664125501370141820418260196918067577311374852219017059869675751779706224352) (3307318056314090077244608028729583616324312682230077637246407455644987747485) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G026082P00LogH3 = N3.frac (16796895963462883310051729892029898206149273594331) (117065192029215876799461226567954109331932116103577) := rfl
  have hInt19 : (5650386761401604432156961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (117065192029215876799461226567954109331932116103577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (661463611262818015448921605745916723264862536446015527449281491128997549497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (31695024046276513585441 : Int) * (16796895963462883310051729892029898206149273594331 : Int) * (661463611262818015448921605745916723264862536446015527449281491128997549497 : Int) = (532378021464760993867718234430170809302463154600306484078852130141734971 : Int) * 5650386761401604432156961 * 117065192029215876799461226567954109331932116103577 := rfl
  have hBridge23 : ((q11EdgeS000G026082P00LogY ^ 2) * q11EdgeS000G026082P00LogH3) = N3.frac (532378021464760993867718234430170809302463154600306484078852130141734971) (661463611262818015448921605745916723264862536446015527449281491128997549497) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (661463611262818015448921605745916723264862536446015527449281491128997549497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3307318056314090077244608028729583616324312682230077637246407455644987747485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 661463611262818015448921605745916723264862536446015527449281491128997549497 + (532378021464760993867718234430170809302463154600306484078852130141734971 : Int) * 5) * (3307318056314090077244608028729583616324312682230077637246407455644987747485 : Int) = (664125501370141820418260196918067577311374852219017059869675751779706224352 : Int) * 5 * 661463611262818015448921605745916723264862536446015527449281491128997549497 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G026082P00LogY ^ 2) * q11EdgeS000G026082P00LogH3)) = N3.frac (664125501370141820418260196918067577311374852219017059869675751779706224352) (3307318056314090077244608028729583616324312682230077637246407455644987747485) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3307318056314090077244608028729583616324312682230077637246407455644987747485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3307318056314090077244608028729583616324312682230077637246407455644987747485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (664125501370141820418260196918067577311374852219017059869675751779706224352 : Int) * 3307318056314090077244608028729583616324312682230077637246407455644987747485 = (664125501370141820418260196918067577311374852219017059869675751779706224352 : Int) * 3307318056314090077244608028729583616324312682230077637246407455644987747485 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G026082P00LogY ^ 2) * q11EdgeS000G026082P00LogH3)) = q11EdgeS000G026082P00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G026082P00LogY ^ 2) 2 3 q11EdgeS000G026082P00LogH3 q11EdgeS000G026082P00LogH2 q11EdgeS000G026082P00LogH3_exact hBridge32
theorem q11EdgeS000G026082P00LogH1_exact : hsum (q11EdgeS000G026082P00LogY ^ 2) 1 5 = q11EdgeS000G026082P00LogH1 := by
  have hBridge1 : q11EdgeS000G026082P00LogY = N3.frac (178030963729) (2377054219281) := rfl
  have hInt2 : (2377054219281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2377054219281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5650386761401604432156961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (178030963729 : Int) * (178030963729 : Int) * (5650386761401604432156961 : Int) = (31695024046276513585441 : Int) * 2377054219281 * 2377054219281 := rfl
  have hBridge6 : (q11EdgeS000G026082P00LogY * q11EdgeS000G026082P00LogY) = N3.frac (31695024046276513585441) (5650386761401604432156961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G026082P00LogY ^ 2) = (q11EdgeS000G026082P00LogY * q11EdgeS000G026082P00LogY) := pow_two q11EdgeS000G026082P00LogY
  have hBridge8 : (q11EdgeS000G026082P00LogY ^ 2) = N3.frac (31695024046276513585441) (5650386761401604432156961) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G026082P00LogH1 = N3.frac (6250258194116212297399115187949535938749512361109345720907163319143074963167686849375124494717856927) (18687626161141620620192884672673719739776374892725086334038548447925894210681158904706165775352993085) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G026082P00LogH2 = N3.frac (664125501370141820418260196918067577311374852219017059869675751779706224352) (3307318056314090077244608028729583616324312682230077637246407455644987747485) := rfl
  have hInt19 : (5650386761401604432156961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3307318056314090077244608028729583616324312682230077637246407455644987747485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (18687626161141620620192884672673719739776374892725086334038548447925894210681158904706165775352993085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (31695024046276513585441 : Int) * (664125501370141820418260196918067577311374852219017059869675751779706224352 : Int) * (18687626161141620620192884672673719739776374892725086334038548447925894210681158904706165775352993085 : Int) = (21049473735672090668153630391629358824054063534316942894313836501110226273967214473069236266859232 : Int) * 5650386761401604432156961 * 3307318056314090077244608028729583616324312682230077637246407455644987747485 := rfl
  have hBridge23 : ((q11EdgeS000G026082P00LogY ^ 2) * q11EdgeS000G026082P00LogH2) = N3.frac (21049473735672090668153630391629358824054063534316942894313836501110226273967214473069236266859232) (18687626161141620620192884672673719739776374892725086334038548447925894210681158904706165775352993085) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (18687626161141620620192884672673719739776374892725086334038548447925894210681158904706165775352993085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (18687626161141620620192884672673719739776374892725086334038548447925894210681158904706165775352993085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 18687626161141620620192884672673719739776374892725086334038548447925894210681158904706165775352993085 + (21049473735672090668153630391629358824054063534316942894313836501110226273967214473069236266859232 : Int) * 3) * (18687626161141620620192884672673719739776374892725086334038548447925894210681158904706165775352993085 : Int) = (6250258194116212297399115187949535938749512361109345720907163319143074963167686849375124494717856927 : Int) * 3 * 18687626161141620620192884672673719739776374892725086334038548447925894210681158904706165775352993085 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G026082P00LogY ^ 2) * q11EdgeS000G026082P00LogH2)) = N3.frac (6250258194116212297399115187949535938749512361109345720907163319143074963167686849375124494717856927) (18687626161141620620192884672673719739776374892725086334038548447925894210681158904706165775352993085) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (18687626161141620620192884672673719739776374892725086334038548447925894210681158904706165775352993085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (18687626161141620620192884672673719739776374892725086334038548447925894210681158904706165775352993085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (6250258194116212297399115187949535938749512361109345720907163319143074963167686849375124494717856927 : Int) * 18687626161141620620192884672673719739776374892725086334038548447925894210681158904706165775352993085 = (6250258194116212297399115187949535938749512361109345720907163319143074963167686849375124494717856927 : Int) * 18687626161141620620192884672673719739776374892725086334038548447925894210681158904706165775352993085 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G026082P00LogY ^ 2) * q11EdgeS000G026082P00LogH2)) = q11EdgeS000G026082P00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G026082P00LogY ^ 2) 1 4 q11EdgeS000G026082P00LogH2 q11EdgeS000G026082P00LogH1 q11EdgeS000G026082P00LogH2_exact hBridge32
theorem q11EdgeS000G026082P00LogH0_exact : hsum (q11EdgeS000G026082P00LogY ^ 2) 0 6 = q11EdgeS000G026082P00LogH0 := by
  have hBridge1 : q11EdgeS000G026082P00LogY = N3.frac (178030963729) (2377054219281) := rfl
  have hInt2 : (2377054219281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2377054219281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5650386761401604432156961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (178030963729 : Int) * (178030963729 : Int) * (5650386761401604432156961 : Int) = (31695024046276513585441 : Int) * 2377054219281 * 2377054219281 := rfl
  have hBridge6 : (q11EdgeS000G026082P00LogY * q11EdgeS000G026082P00LogY) = N3.frac (31695024046276513585441) (5650386761401604432156961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G026082P00LogY ^ 2) = (q11EdgeS000G026082P00LogY * q11EdgeS000G026082P00LogY) := pow_two q11EdgeS000G026082P00LogY
  have hBridge8 : (q11EdgeS000G026082P00LogY ^ 2) = N3.frac (31695024046276513585441) (5650386761401604432156961) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G026082P00LogH0 = N3.frac (105790417546694849457017027254260170099986332165189772265608837063734536952446607201627445015394800541029893403393106295814492) (105592315462936899291229334331486405583833524302954241604320396622687106348730149992796571128354839445158610558666533867614685) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G026082P00LogH1 = N3.frac (6250258194116212297399115187949535938749512361109345720907163319143074963167686849375124494717856927) (18687626161141620620192884672673719739776374892725086334038548447925894210681158904706165775352993085) := rfl
  have hInt19 : (5650386761401604432156961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (18687626161141620620192884672673719739776374892725086334038548447925894210681158904706165775352993085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (105592315462936899291229334331486405583833524302954241604320396622687106348730149992796571128354839445158610558666533867614685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (31695024046276513585441 : Int) * (6250258194116212297399115187949535938749512361109345720907163319143074963167686849375124494717856927 : Int) * (105592315462936899291229334331486405583833524302954241604320396622687106348730149992796571128354839445158610558666533867614685 : Int) = (198102083757950165787692922773764516152807862235530661288440441047430603716457208830873887039961095871282844726572428199807 : Int) * 5650386761401604432156961 * 18687626161141620620192884672673719739776374892725086334038548447925894210681158904706165775352993085 := rfl
  have hBridge23 : ((q11EdgeS000G026082P00LogY ^ 2) * q11EdgeS000G026082P00LogH1) = N3.frac (198102083757950165787692922773764516152807862235530661288440441047430603716457208830873887039961095871282844726572428199807) (105592315462936899291229334331486405583833524302954241604320396622687106348730149992796571128354839445158610558666533867614685) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (105592315462936899291229334331486405583833524302954241604320396622687106348730149992796571128354839445158610558666533867614685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (105592315462936899291229334331486405583833524302954241604320396622687106348730149992796571128354839445158610558666533867614685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 105592315462936899291229334331486405583833524302954241604320396622687106348730149992796571128354839445158610558666533867614685 + (198102083757950165787692922773764516152807862235530661288440441047430603716457208830873887039961095871282844726572428199807 : Int) * 1) * (105592315462936899291229334331486405583833524302954241604320396622687106348730149992796571128354839445158610558666533867614685 : Int) = (105790417546694849457017027254260170099986332165189772265608837063734536952446607201627445015394800541029893403393106295814492 : Int) * 1 * 105592315462936899291229334331486405583833524302954241604320396622687106348730149992796571128354839445158610558666533867614685 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G026082P00LogY ^ 2) * q11EdgeS000G026082P00LogH1)) = N3.frac (105790417546694849457017027254260170099986332165189772265608837063734536952446607201627445015394800541029893403393106295814492) (105592315462936899291229334331486405583833524302954241604320396622687106348730149992796571128354839445158610558666533867614685) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (105592315462936899291229334331486405583833524302954241604320396622687106348730149992796571128354839445158610558666533867614685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (105592315462936899291229334331486405583833524302954241604320396622687106348730149992796571128354839445158610558666533867614685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (105790417546694849457017027254260170099986332165189772265608837063734536952446607201627445015394800541029893403393106295814492 : Int) * 105592315462936899291229334331486405583833524302954241604320396622687106348730149992796571128354839445158610558666533867614685 = (105790417546694849457017027254260170099986332165189772265608837063734536952446607201627445015394800541029893403393106295814492 : Int) * 105592315462936899291229334331486405583833524302954241604320396622687106348730149992796571128354839445158610558666533867614685 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G026082P00LogY ^ 2) * q11EdgeS000G026082P00LogH1)) = q11EdgeS000G026082P00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G026082P00LogY ^ 2) 0 5 q11EdgeS000G026082P00LogH1 q11EdgeS000G026082P00LogH0 q11EdgeS000G026082P00LogH1_exact hBridge32
theorem q11EdgeS000G026082P00LogP0_exact : (q11EdgeS000G026082P00LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G026082P00LogP0 := by
  have hBridge1 : q11EdgeS000G026082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G026082P00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G026082P00LogP1_exact : (q11EdgeS000G026082P00LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G026082P00LogP1 := by
  have hBridge1 : q11EdgeS000G026082P00LogP1 = N3.frac (31695024046276513585441) (5650386761401604432156961) := rfl
  have hBridge2 : q11EdgeS000G026082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G026082P00LogY = N3.frac (178030963729) (2377054219281) := rfl
  have hInt4 : (2377054219281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2377054219281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5650386761401604432156961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (178030963729 : Int) * (178030963729 : Int) * (5650386761401604432156961 : Int) = (31695024046276513585441 : Int) * 2377054219281 * 2377054219281 := rfl
  have hBridge8 : (q11EdgeS000G026082P00LogY * q11EdgeS000G026082P00LogY) = N3.frac (31695024046276513585441) (5650386761401604432156961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G026082P00LogY ^ 2) = (q11EdgeS000G026082P00LogY * q11EdgeS000G026082P00LogY) := pow_two q11EdgeS000G026082P00LogY
  have hBridge10 : (q11EdgeS000G026082P00LogY ^ 2) = N3.frac (31695024046276513585441) (5650386761401604432156961) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5650386761401604432156961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5650386761401604432156961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (31695024046276513585441 : Int) * (5650386761401604432156961 : Int) = (31695024046276513585441 : Int) * 1 * 5650386761401604432156961 := rfl
  have hBridge15 : (q11EdgeS000G026082P00LogP0 * (q11EdgeS000G026082P00LogY ^ 2)) = N3.frac (31695024046276513585441) (5650386761401604432156961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5650386761401604432156961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5650386761401604432156961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (31695024046276513585441 : Int) * 5650386761401604432156961 = (31695024046276513585441 : Int) * 5650386761401604432156961 := rfl
  have hBridge19 : (q11EdgeS000G026082P00LogP0 * (q11EdgeS000G026082P00LogY ^ 2)) = q11EdgeS000G026082P00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G026082P00LogY ^ 2) 0 q11EdgeS000G026082P00LogP0 q11EdgeS000G026082P00LogP1 q11EdgeS000G026082P00LogP0_exact hBridge19
theorem q11EdgeS000G026082P00LogP2_exact : (q11EdgeS000G026082P00LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G026082P00LogP2 := by
  have hBridge1 : q11EdgeS000G026082P00LogP2 = N3.frac (1004574549294046419595272800791505437207164481) (31926870553422511854398516336714757090526940755521) := rfl
  have hBridge2 : q11EdgeS000G026082P00LogP1 = N3.frac (31695024046276513585441) (5650386761401604432156961) := rfl
  have hBridge3 : q11EdgeS000G026082P00LogY = N3.frac (178030963729) (2377054219281) := rfl
  have hInt4 : (2377054219281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2377054219281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5650386761401604432156961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (178030963729 : Int) * (178030963729 : Int) * (5650386761401604432156961 : Int) = (31695024046276513585441 : Int) * 2377054219281 * 2377054219281 := rfl
  have hBridge8 : (q11EdgeS000G026082P00LogY * q11EdgeS000G026082P00LogY) = N3.frac (31695024046276513585441) (5650386761401604432156961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G026082P00LogY ^ 2) = (q11EdgeS000G026082P00LogY * q11EdgeS000G026082P00LogY) := pow_two q11EdgeS000G026082P00LogY
  have hBridge10 : (q11EdgeS000G026082P00LogY ^ 2) = N3.frac (31695024046276513585441) (5650386761401604432156961) := hBridge9.trans hBridge8
  have hInt11 : (5650386761401604432156961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5650386761401604432156961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (31926870553422511854398516336714757090526940755521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (31695024046276513585441 : Int) * (31695024046276513585441 : Int) * (31926870553422511854398516336714757090526940755521 : Int) = (1004574549294046419595272800791505437207164481 : Int) * 5650386761401604432156961 * 5650386761401604432156961 := rfl
  have hBridge15 : (q11EdgeS000G026082P00LogP1 * (q11EdgeS000G026082P00LogY ^ 2)) = N3.frac (1004574549294046419595272800791505437207164481) (31926870553422511854398516336714757090526940755521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (31926870553422511854398516336714757090526940755521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (31926870553422511854398516336714757090526940755521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1004574549294046419595272800791505437207164481 : Int) * 31926870553422511854398516336714757090526940755521 = (1004574549294046419595272800791505437207164481 : Int) * 31926870553422511854398516336714757090526940755521 := rfl
  have hBridge19 : (q11EdgeS000G026082P00LogP1 * (q11EdgeS000G026082P00LogY ^ 2)) = q11EdgeS000G026082P00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G026082P00LogY ^ 2) 1 q11EdgeS000G026082P00LogP1 q11EdgeS000G026082P00LogP2 q11EdgeS000G026082P00LogP1_exact hBridge19
theorem q11EdgeS000G026082P00LogP3_exact : (q11EdgeS000G026082P00LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G026082P00LogP3 := by
  have hBridge1 : q11EdgeS000G026082P00LogP3 = N3.frac (31840014496152192104180450379893910267062186619910309462134333921121) (180399166708041276940614983385250015435871600848913325667985861216999331681) := rfl
  have hBridge2 : q11EdgeS000G026082P00LogP2 = N3.frac (1004574549294046419595272800791505437207164481) (31926870553422511854398516336714757090526940755521) := rfl
  have hBridge3 : q11EdgeS000G026082P00LogY = N3.frac (178030963729) (2377054219281) := rfl
  have hInt4 : (2377054219281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2377054219281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5650386761401604432156961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (178030963729 : Int) * (178030963729 : Int) * (5650386761401604432156961 : Int) = (31695024046276513585441 : Int) * 2377054219281 * 2377054219281 := rfl
  have hBridge8 : (q11EdgeS000G026082P00LogY * q11EdgeS000G026082P00LogY) = N3.frac (31695024046276513585441) (5650386761401604432156961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G026082P00LogY ^ 2) = (q11EdgeS000G026082P00LogY * q11EdgeS000G026082P00LogY) := pow_two q11EdgeS000G026082P00LogY
  have hBridge10 : (q11EdgeS000G026082P00LogY ^ 2) = N3.frac (31695024046276513585441) (5650386761401604432156961) := hBridge9.trans hBridge8
  have hInt11 : (31926870553422511854398516336714757090526940755521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5650386761401604432156961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (180399166708041276940614983385250015435871600848913325667985861216999331681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1004574549294046419595272800791505437207164481 : Int) * (31695024046276513585441 : Int) * (180399166708041276940614983385250015435871600848913325667985861216999331681 : Int) = (31840014496152192104180450379893910267062186619910309462134333921121 : Int) * 31926870553422511854398516336714757090526940755521 * 5650386761401604432156961 := rfl
  have hBridge15 : (q11EdgeS000G026082P00LogP2 * (q11EdgeS000G026082P00LogY ^ 2)) = N3.frac (31840014496152192104180450379893910267062186619910309462134333921121) (180399166708041276940614983385250015435871600848913325667985861216999331681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (180399166708041276940614983385250015435871600848913325667985861216999331681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (180399166708041276940614983385250015435871600848913325667985861216999331681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (31840014496152192104180450379893910267062186619910309462134333921121 : Int) * 180399166708041276940614983385250015435871600848913325667985861216999331681 = (31840014496152192104180450379893910267062186619910309462134333921121 : Int) * 180399166708041276940614983385250015435871600848913325667985861216999331681 := rfl
  have hBridge19 : (q11EdgeS000G026082P00LogP2 * (q11EdgeS000G026082P00LogY ^ 2)) = q11EdgeS000G026082P00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G026082P00LogY ^ 2) 2 q11EdgeS000G026082P00LogP2 q11EdgeS000G026082P00LogP3 q11EdgeS000G026082P00LogP2_exact hBridge19
theorem q11EdgeS000G026082P00LogP4_exact : (q11EdgeS000G026082P00LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G026082P00LogP4 := by
  have hBridge1 : q11EdgeS000G026082P00LogP4 = N3.frac (1009170025089336499786435169650986067382904942360543607833633896459338195172483516187999361) (1019325063334997488374157345782202894896893175966822890947557188068685138764426849347609042291981441) := rfl
  have hBridge2 : q11EdgeS000G026082P00LogP3 = N3.frac (31840014496152192104180450379893910267062186619910309462134333921121) (180399166708041276940614983385250015435871600848913325667985861216999331681) := rfl
  have hBridge3 : q11EdgeS000G026082P00LogY = N3.frac (178030963729) (2377054219281) := rfl
  have hInt4 : (2377054219281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2377054219281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5650386761401604432156961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (178030963729 : Int) * (178030963729 : Int) * (5650386761401604432156961 : Int) = (31695024046276513585441 : Int) * 2377054219281 * 2377054219281 := rfl
  have hBridge8 : (q11EdgeS000G026082P00LogY * q11EdgeS000G026082P00LogY) = N3.frac (31695024046276513585441) (5650386761401604432156961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G026082P00LogY ^ 2) = (q11EdgeS000G026082P00LogY * q11EdgeS000G026082P00LogY) := pow_two q11EdgeS000G026082P00LogY
  have hBridge10 : (q11EdgeS000G026082P00LogY ^ 2) = N3.frac (31695024046276513585441) (5650386761401604432156961) := hBridge9.trans hBridge8
  have hInt11 : (180399166708041276940614983385250015435871600848913325667985861216999331681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5650386761401604432156961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1019325063334997488374157345782202894896893175966822890947557188068685138764426849347609042291981441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (31840014496152192104180450379893910267062186619910309462134333921121 : Int) * (31695024046276513585441 : Int) * (1019325063334997488374157345782202894896893175966822890947557188068685138764426849347609042291981441 : Int) = (1009170025089336499786435169650986067382904942360543607833633896459338195172483516187999361 : Int) * 180399166708041276940614983385250015435871600848913325667985861216999331681 * 5650386761401604432156961 := rfl
  have hBridge15 : (q11EdgeS000G026082P00LogP3 * (q11EdgeS000G026082P00LogY ^ 2)) = N3.frac (1009170025089336499786435169650986067382904942360543607833633896459338195172483516187999361) (1019325063334997488374157345782202894896893175966822890947557188068685138764426849347609042291981441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1019325063334997488374157345782202894896893175966822890947557188068685138764426849347609042291981441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1019325063334997488374157345782202894896893175966822890947557188068685138764426849347609042291981441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1009170025089336499786435169650986067382904942360543607833633896459338195172483516187999361 : Int) * 1019325063334997488374157345782202894896893175966822890947557188068685138764426849347609042291981441 = (1009170025089336499786435169650986067382904942360543607833633896459338195172483516187999361 : Int) * 1019325063334997488374157345782202894896893175966822890947557188068685138764426849347609042291981441 := rfl
  have hBridge19 : (q11EdgeS000G026082P00LogP3 * (q11EdgeS000G026082P00LogY ^ 2)) = q11EdgeS000G026082P00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G026082P00LogY ^ 2) 3 q11EdgeS000G026082P00LogP3 q11EdgeS000G026082P00LogP4 q11EdgeS000G026082P00LogP3_exact hBridge19
theorem q11EdgeS000G026082P00LogP5_exact : (q11EdgeS000G026082P00LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G026082P00LogP5 := by
  have hBridge1 : q11EdgeS000G026082P00LogP5 = N3.frac (31985668211987992880873572928599789152848243703542857120960813670971310280580229122530411258013249073926726903201) (5759580843432921779521600054444713031845464961979322269326567088510205800839826363243449334273900333372287848654538210960801) := rfl
  have hBridge2 : q11EdgeS000G026082P00LogP4 = N3.frac (1009170025089336499786435169650986067382904942360543607833633896459338195172483516187999361) (1019325063334997488374157345782202894896893175966822890947557188068685138764426849347609042291981441) := rfl
  have hBridge3 : q11EdgeS000G026082P00LogY = N3.frac (178030963729) (2377054219281) := rfl
  have hInt4 : (2377054219281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2377054219281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5650386761401604432156961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (178030963729 : Int) * (178030963729 : Int) * (5650386761401604432156961 : Int) = (31695024046276513585441 : Int) * 2377054219281 * 2377054219281 := rfl
  have hBridge8 : (q11EdgeS000G026082P00LogY * q11EdgeS000G026082P00LogY) = N3.frac (31695024046276513585441) (5650386761401604432156961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G026082P00LogY ^ 2) = (q11EdgeS000G026082P00LogY * q11EdgeS000G026082P00LogY) := pow_two q11EdgeS000G026082P00LogY
  have hBridge10 : (q11EdgeS000G026082P00LogY ^ 2) = N3.frac (31695024046276513585441) (5650386761401604432156961) := hBridge9.trans hBridge8
  have hInt11 : (1019325063334997488374157345782202894896893175966822890947557188068685138764426849347609042291981441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5650386761401604432156961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5759580843432921779521600054444713031845464961979322269326567088510205800839826363243449334273900333372287848654538210960801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1009170025089336499786435169650986067382904942360543607833633896459338195172483516187999361 : Int) * (31695024046276513585441 : Int) * (5759580843432921779521600054444713031845464961979322269326567088510205800839826363243449334273900333372287848654538210960801 : Int) = (31985668211987992880873572928599789152848243703542857120960813670971310280580229122530411258013249073926726903201 : Int) * 1019325063334997488374157345782202894896893175966822890947557188068685138764426849347609042291981441 * 5650386761401604432156961 := rfl
  have hBridge15 : (q11EdgeS000G026082P00LogP4 * (q11EdgeS000G026082P00LogY ^ 2)) = N3.frac (31985668211987992880873572928599789152848243703542857120960813670971310280580229122530411258013249073926726903201) (5759580843432921779521600054444713031845464961979322269326567088510205800839826363243449334273900333372287848654538210960801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5759580843432921779521600054444713031845464961979322269326567088510205800839826363243449334273900333372287848654538210960801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5759580843432921779521600054444713031845464961979322269326567088510205800839826363243449334273900333372287848654538210960801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (31985668211987992880873572928599789152848243703542857120960813670971310280580229122530411258013249073926726903201 : Int) * 5759580843432921779521600054444713031845464961979322269326567088510205800839826363243449334273900333372287848654538210960801 = (31985668211987992880873572928599789152848243703542857120960813670971310280580229122530411258013249073926726903201 : Int) * 5759580843432921779521600054444713031845464961979322269326567088510205800839826363243449334273900333372287848654538210960801 := rfl
  have hBridge19 : (q11EdgeS000G026082P00LogP4 * (q11EdgeS000G026082P00LogY ^ 2)) = q11EdgeS000G026082P00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G026082P00LogY ^ 2) 4 q11EdgeS000G026082P00LogP4 q11EdgeS000G026082P00LogP5 q11EdgeS000G026082P00LogP4_exact hBridge19
theorem q11EdgeS000G026082P00LogP6_exact : (q11EdgeS000G026082P00LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G026082P00LogP6 := by
  have hBridge1 : q11EdgeS000G026082P00LogP6 = N3.frac (1013786523115181731622587727027836492752766375963069639684221708022083264742138375137519808057527208916208355682744061496167743049896641) (32543859348955668208646398911302561978615714537760323376378414404111465471257559788038597140650141124933164671084328346007390515803434632000650285761) := rfl
  have hBridge2 : q11EdgeS000G026082P00LogP5 = N3.frac (31985668211987992880873572928599789152848243703542857120960813670971310280580229122530411258013249073926726903201) (5759580843432921779521600054444713031845464961979322269326567088510205800839826363243449334273900333372287848654538210960801) := rfl
  have hBridge3 : q11EdgeS000G026082P00LogY = N3.frac (178030963729) (2377054219281) := rfl
  have hInt4 : (2377054219281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2377054219281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5650386761401604432156961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (178030963729 : Int) * (178030963729 : Int) * (5650386761401604432156961 : Int) = (31695024046276513585441 : Int) * 2377054219281 * 2377054219281 := rfl
  have hBridge8 : (q11EdgeS000G026082P00LogY * q11EdgeS000G026082P00LogY) = N3.frac (31695024046276513585441) (5650386761401604432156961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G026082P00LogY ^ 2) = (q11EdgeS000G026082P00LogY * q11EdgeS000G026082P00LogY) := pow_two q11EdgeS000G026082P00LogY
  have hBridge10 : (q11EdgeS000G026082P00LogY ^ 2) = N3.frac (31695024046276513585441) (5650386761401604432156961) := hBridge9.trans hBridge8
  have hInt11 : (5759580843432921779521600054444713031845464961979322269326567088510205800839826363243449334273900333372287848654538210960801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5650386761401604432156961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32543859348955668208646398911302561978615714537760323376378414404111465471257559788038597140650141124933164671084328346007390515803434632000650285761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (31985668211987992880873572928599789152848243703542857120960813670971310280580229122530411258013249073926726903201 : Int) * (31695024046276513585441 : Int) * (32543859348955668208646398911302561978615714537760323376378414404111465471257559788038597140650141124933164671084328346007390515803434632000650285761 : Int) = (1013786523115181731622587727027836492752766375963069639684221708022083264742138375137519808057527208916208355682744061496167743049896641 : Int) * 5759580843432921779521600054444713031845464961979322269326567088510205800839826363243449334273900333372287848654538210960801 * 5650386761401604432156961 := rfl
  have hBridge15 : (q11EdgeS000G026082P00LogP5 * (q11EdgeS000G026082P00LogY ^ 2)) = N3.frac (1013786523115181731622587727027836492752766375963069639684221708022083264742138375137519808057527208916208355682744061496167743049896641) (32543859348955668208646398911302561978615714537760323376378414404111465471257559788038597140650141124933164671084328346007390515803434632000650285761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (32543859348955668208646398911302561978615714537760323376378414404111465471257559788038597140650141124933164671084328346007390515803434632000650285761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (32543859348955668208646398911302561978615714537760323376378414404111465471257559788038597140650141124933164671084328346007390515803434632000650285761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1013786523115181731622587727027836492752766375963069639684221708022083264742138375137519808057527208916208355682744061496167743049896641 : Int) * 32543859348955668208646398911302561978615714537760323376378414404111465471257559788038597140650141124933164671084328346007390515803434632000650285761 = (1013786523115181731622587727027836492752766375963069639684221708022083264742138375137519808057527208916208355682744061496167743049896641 : Int) * 32543859348955668208646398911302561978615714537760323376378414404111465471257559788038597140650141124933164671084328346007390515803434632000650285761 := rfl
  have hBridge19 : (q11EdgeS000G026082P00LogP5 * (q11EdgeS000G026082P00LogY ^ 2)) = q11EdgeS000G026082P00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G026082P00LogY ^ 2) 5 q11EdgeS000G026082P00LogP5 q11EdgeS000G026082P00LogP6 q11EdgeS000G026082P00LogP5_exact hBridge19
def q11EdgeS000G026082P00LogPositive : QI := ⟨((1689252981821 : Rat) / 1099511627776), ((1689252981823 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G026082P00LogPositive_exact : logPos q11EdgeS000G026082P00LogArgument q11EdgeS000G026082P00LogK = q11EdgeS000G026082P00LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G026082P00LogArgument q11EdgeS000G026082P00LogK q11EdgeS000G026082P00LogDown q11EdgeS000G026082P00LogUp q11EdgeS000G026082P00LogY q11EdgeS000G026082P00LogH0 q11EdgeS000G026082P00LogP6 q11EdgeS000G026082P00LogPositive
    q11EdgeS000G026082P00LogDown_exact q11EdgeS000G026082P00LogUp_exact q11EdgeS000G026082P00LogY_exact q11EdgeS000G026082P00LogH0_exact q11EdgeS000G026082P00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G026082P00LogDown = N3.frac (1277542591505) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G026082P00LogUp = N3.frac (638771295753) (549755813888) := rfl
  have hBridge6 : q11EdgeS000G026082P00LogY = N3.frac (178030963729) (2377054219281) := rfl
  have hBridge7 : q11EdgeS000G026082P00LogH0 = N3.frac (105790417546694849457017027254260170099986332165189772265608837063734536952446607201627445015394800541029893403393106295814492) (105592315462936899291229334331486405583833524302954241604320396622687106348730149992796571128354839445158610558666533867614685) := rfl
  have hBridge8 : q11EdgeS000G026082P00LogP6 = N3.frac (1013786523115181731622587727027836492752766375963069639684221708022083264742138375137519808057527208916208355682744061496167743049896641) (32543859348955668208646398911302561978615714537760323376378414404111465471257559788038597140650141124933164671084328346007390515803434632000650285761) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1277542591505 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1277542591504 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G026082P00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2377054219281 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2377054219280 rfl
  have hInt15 : (0 : Int) * 2377054219281 ≤ (178030963729 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 178030963729 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS000G026082P00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2377054219281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (105592315462936899291229334331486405583833524302954241604320396622687106348730149992796571128354839445158610558666533867614685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (250998658994824535236080067570056747881344317107033634498625269310525768714125765216873081157365298119249604236745800911105170462405741485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (178030963729 : Int) * (105790417546694849457017027254260170099986332165189772265608837063734536952446607201627445015394800541029893403393106295814492 : Int) * (250998658994824535236080067570056747881344317107033634498625269310525768714125765216873081157365298119249604236745800911105170462405741485 : Int) = (18833969989131395907513313723638596803800037005096646382620377025395594209465632124522045853306693581735282528804214472478791369764560668 : Int) * 2377054219281 * 105592315462936899291229334331486405583833524302954241604320396622687106348730149992796571128354839445158610558666533867614685 := rfl
  have hBridge21 : (q11EdgeS000G026082P00LogY * q11EdgeS000G026082P00LogH0) = N3.frac (18833969989131395907513313723638596803800037005096646382620377025395594209465632124522045853306693581735282528804214472478791369764560668) (250998658994824535236080067570056747881344317107033634498625269310525768714125765216873081157365298119249604236745800911105170462405741485) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (250998658994824535236080067570056747881344317107033634498625269310525768714125765216873081157365298119249604236745800911105170462405741485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (250998658994824535236080067570056747881344317107033634498625269310525768714125765216873081157365298119249604236745800911105170462405741485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (18833969989131395907513313723638596803800037005096646382620377025395594209465632124522045853306693581735282528804214472478791369764560668 : Int) * (250998658994824535236080067570056747881344317107033634498625269310525768714125765216873081157365298119249604236745800911105170462405741485 : Int) = (37667939978262791815026627447277193607600074010193292765240754050791188418931264249044091706613387163470565057608428944957582739529121336 : Int) * 1 * 250998658994824535236080067570056747881344317107033634498625269310525768714125765216873081157365298119249604236745800911105170462405741485 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS000G026082P00LogY * q11EdgeS000G026082P00LogH0)) = N3.frac (37667939978262791815026627447277193607600074010193292765240754050791188418931264249044091706613387163470565057608428944957582739529121336) (250998658994824535236080067570056747881344317107033634498625269310525768714125765216873081157365298119249604236745800911105170462405741485) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2377054219281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (32543859348955668208646398911302561978615714537760323376378414404111465471257559788038597140650141124933164671084328346007390515803434632000650285761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (77358518177122488836383637577898399830853491937673827277735285768585864392280927527225267368462600160490474830528969272232855695999217201628623304103923405957841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (178030963729 : Int) * (1013786523115181731622587727027836492752766375963069639684221708022083264742138375137519808057527208916208355682744061496167743049896641 : Int) * (77358518177122488836383637577898399830853491937673827277735285768585864392280927527225267368462600160490474830528969272232855695999217201628623304103923405957841 : Int) = (180485391725667938951744327947613311614610322043492028466122773914473934036325541602006784335308668475992095170761339043414384935415940731069934289 : Int) * 2377054219281 * 32543859348955668208646398911302561978615714537760323376378414404111465471257559788038597140650141124933164671084328346007390515803434632000650285761 := rfl
  have hBridge31 : (q11EdgeS000G026082P00LogY * q11EdgeS000G026082P00LogP6) = N3.frac (180485391725667938951744327947613311614610322043492028466122773914473934036325541602006784335308668475992095170761339043414384935415940731069934289) (77358518177122488836383637577898399830853491937673827277735285768585864392280927527225267368462600160490474830528969272232855695999217201628623304103923405957841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2377054219281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2377054219281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5650386761401604432156961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (178030963729 : Int) * (178030963729 : Int) * (5650386761401604432156961 : Int) = (31695024046276513585441 : Int) * 2377054219281 * 2377054219281 := rfl
  have hBridge36 : (q11EdgeS000G026082P00LogY * q11EdgeS000G026082P00LogY) = N3.frac (31695024046276513585441) (5650386761401604432156961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS000G026082P00LogY ^ 2) = (q11EdgeS000G026082P00LogY * q11EdgeS000G026082P00LogY) := pow_two q11EdgeS000G026082P00LogY
  have hBridge38 : (q11EdgeS000G026082P00LogY ^ 2) = N3.frac (31695024046276513585441) (5650386761401604432156961) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5650386761401604432156961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5650386761401604432156961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5650386761401604432156961 - (31695024046276513585441 : Int) * 1) * (5650386761401604432156961 : Int) = (5618691737355327918571520 : Int) * 1 * 5650386761401604432156961 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS000G026082P00LogY ^ 2)) = N3.frac (5618691737355327918571520) (5650386761401604432156961) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (77358518177122488836383637577898399830853491937673827277735285768585864392280927527225267368462600160490474830528969272232855695999217201628623304103923405957841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5650386761401604432156961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (76924586802626627616038299003404851193332380067201751628714030208172664221522779072822090550370051907335000202986009970484768608807240305051863592406476778373120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5618691737355327918571520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (180485391725667938951744327947613311614610322043492028466122773914473934036325541602006784335308668475992095170761339043414384935415940731069934289 : Int) * 5650386761401604432156961 * (76924586802626627616038299003404851193332380067201751628714030208172664221522779072822090550370051907335000202986009970484768608807240305051863592406476778373120 : Int) = (180485391725667938951744327947613311614610322043492028466122773914473934036325541602006784335308668475992095170761339043414384935415940731069934289 : Int) * 77358518177122488836383637577898399830853491937673827277735285768585864392280927527225267368462600160490474830528969272232855695999217201628623304103923405957841 * (5618691737355327918571520 : Int) := rfl
  have hBridge49 : ((q11EdgeS000G026082P00LogY * q11EdgeS000G026082P00LogP6) / ((1 : Rat) - (q11EdgeS000G026082P00LogY ^ 2))) = N3.frac (180485391725667938951744327947613311614610322043492028466122773914473934036325541602006784335308668475992095170761339043414384935415940731069934289) (76924586802626627616038299003404851193332380067201751628714030208172664221522779072822090550370051907335000202986009970484768608807240305051863592406476778373120) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (76924586802626627616038299003404851193332380067201751628714030208172664221522779072822090550370051907335000202986009970484768608807240305051863592406476778373120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (38462293401313313808019149501702425596666190033600875814357015104086332110761389536411045275185025953667500101493004985242384304403620152525931796203238389186560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (180485391725667938951744327947613311614610322043492028466122773914473934036325541602006784335308668475992095170761339043414384935415940731069934289 : Int) * (38462293401313313808019149501702425596666190033600875814357015104086332110761389536411045275185025953667500101493004985242384304403620152525931796203238389186560 : Int) = (180485391725667938951744327947613311614610322043492028466122773914473934036325541602006784335308668475992095170761339043414384935415940731069934289 : Int) * 1 * 76924586802626627616038299003404851193332380067201751628714030208172664221522779072822090550370051907335000202986009970484768608807240305051863592406476778373120 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS000G026082P00LogY * q11EdgeS000G026082P00LogP6) / ((1 : Rat) - (q11EdgeS000G026082P00LogY ^ 2)))) = N3.frac (180485391725667938951744327947613311614610322043492028466122773914473934036325541602006784335308668475992095170761339043414384935415940731069934289) (38462293401313313808019149501702425596666190033600875814357015104086332110761389536411045275185025953667500101493004985242384304403620152525931796203238389186560) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS000G026082P00LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS000G026082P00LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS000G026082P00LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS000G026082P00LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((638771295753 : Int) * 1099511627776 - (1277542591505 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS000G026082P00LogUp - q11EdgeS000G026082P00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1277542591505 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1277542591505 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1277542591505 : Int) = (1 : Int) * 1099511627776 * (1277542591505 : Int) := rfl
  have hBridge76 : ((q11EdgeS000G026082P00LogUp - q11EdgeS000G026082P00LogDown) / q11EdgeS000G026082P00LogDown) = N3.frac (1) (1277542591505) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (250998658994824535236080067570056747881344317107033634498625269310525768714125765216873081157365298119249604236745800911105170462405741485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (38462293401313313808019149501702425596666190033600875814357015104086332110761389536411045275185025953667500101493004985242384304403620152525931796203238389186560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (423085227414446451888210644518726681563328090369609633957927166144949653218375284900521498027035285490342501116423054837666227348439821677785249758235622281052160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((37667939978262791815026627447277193607600074010193292765240754050791188418931264249044091706613387163470565057608428944957582739529121336 : Int) * 38462293401313313808019149501702425596666190033600875814357015104086332110761389536411045275185025953667500101493004985242384304403620152525931796203238389186560 - (180485391725667938951744327947613311614610322043492028466122773914473934036325541602006784335308668475992095170761339043414384935415940731069934289 : Int) * 250998658994824535236080067570056747881344317107033634498625269310525768714125765216873081157365298119249604236745800911105170462405741485) * (423085227414446451888210644518726681563328090369609633957927166144949653218375284900521498027035285490342501116423054837666227348439821677785249758235622281052160 : Int) = (63493362935716488269189340113232943100922106553712483125912599606178730430087125925471686260000517960042195539384668065689636148892476773333323615847740792908037 : Int) * 250998658994824535236080067570056747881344317107033634498625269310525768714125765216873081157365298119249604236745800911105170462405741485 * 38462293401313313808019149501702425596666190033600875814357015104086332110761389536411045275185025953667500101493004985242384304403620152525931796203238389186560 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS000G026082P00LogY * q11EdgeS000G026082P00LogH0)) - ((2 : Rat) * ((q11EdgeS000G026082P00LogY * q11EdgeS000G026082P00LogP6) / ((1 : Rat) - (q11EdgeS000G026082P00LogY ^ 2))))) = N3.frac (63493362935716488269189340113232943100922106553712483125912599606178730430087125925471686260000517960042195539384668065689636148892476773333323615847740792908037) (423085227414446451888210644518726681563328090369609633957927166144949653218375284900521498027035285490342501116423054837666227348439821677785249758235622281052160) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS000G026082P00LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (423085227414446451888210644518726681563328090369609633957927166144949653218375284900521498027035285490342501116423054837666227348439821677785249758235622281052160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (40348551503605504216023506595490139156658944165192569156449047674651112863385704507877492716506508397135019408838563426748869643062574546602749801467478016000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((63493362935716488269189340113232943100922106553712483125912599606178730430087125925471686260000517960042195539384668065689636148892476773333323615847740792908037 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 423085227414446451888210644518726681563328090369609633957927166144949653218375284900521498027035285490342501116423054837666227348439821677785249758235622281052160) * (40348551503605504216023506595490139156658944165192569156449047674651112863385704507877492716506508397135019408838563426748869643062574546602749801467478016000000000000000000000 : Int) = (61990168378209129733325497236075638066549552400620974327855025871644654463257239630981235273449586707221135638762395579051913590165243637298503827097385312512275810063188756469 : Int) * 423085227414446451888210644518726681563328090369609633957927166144949653218375284900521498027035285490342501116423054837666227348439821677785249758235622281052160 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS000G026082P00LogY * q11EdgeS000G026082P00LogH0)) - ((2 : Rat) * ((q11EdgeS000G026082P00LogY * q11EdgeS000G026082P00LogP6) / ((1 : Rat) - (q11EdgeS000G026082P00LogY ^ 2))))) + ((q11EdgeS000G026082P00LogK : Rat) * L2.lo)) = N3.frac (61990168378209129733325497236075638066549552400620974327855025871644654463257239630981235273449586707221135638762395579051913590165243637298503827097385312512275810063188756469) (40348551503605504216023506595490139156658944165192569156449047674651112863385704507877492716506508397135019408838563426748869643062574546602749801467478016000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (250998658994824535236080067570056747881344317107033634498625269310525768714125765216873081157365298119249604236745800911105170462405741485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (38462293401313313808019149501702425596666190033600875814357015104086332110761389536411045275185025953667500101493004985242384304403620152525931796203238389186560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (84617045482889290377642128903745336312665618073921926791585433228989930643675056980104299605407057098068500223284610967533245469687964335557049951647124456210432 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((37667939978262791815026627447277193607600074010193292765240754050791188418931264249044091706613387163470565057608428944957582739529121336 : Int) * 38462293401313313808019149501702425596666190033600875814357015104086332110761389536411045275185025953667500101493004985242384304403620152525931796203238389186560 + (180485391725667938951744327947613311614610322043492028466122773914473934036325541602006784335308668475992095170761339043414384935415940731069934289 : Int) * 250998658994824535236080067570056747881344317107033634498625269310525768714125765216873081157365298119249604236745800911105170462405741485) * (84617045482889290377642128903745336312665618073921926791585433228989930643675056980104299605407057098068500223284610967533245469687964335557049951647124456210432 : Int) = (12698672587144091789561460961577976295227390809313600910599511286160997026222648870404097084383152421859514466018227978356678579670286377960380553308764866292479 : Int) * 250998658994824535236080067570056747881344317107033634498625269310525768714125765216873081157365298119249604236745800911105170462405741485 * 38462293401313313808019149501702425596666190033600875814357015104086332110761389536411045275185025953667500101493004985242384304403620152525931796203238389186560 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS000G026082P00LogY * q11EdgeS000G026082P00LogH0)) + ((2 : Rat) * ((q11EdgeS000G026082P00LogY * q11EdgeS000G026082P00LogP6) / ((1 : Rat) - (q11EdgeS000G026082P00LogY ^ 2))))) = N3.frac (12698672587144091789561460961577976295227390809313600910599511286160997026222648870404097084383152421859514466018227978356678579670286377960380553308764866292479) (84617045482889290377642128903745336312665618073921926791585433228989930643675056980104299605407057098068500223284610967533245469687964335557049951647124456210432) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (84617045482889290377642128903745336312665618073921926791585433228989930643675056980104299605407057098068500223284610967533245469687964335557049951647124456210432 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1277542591505 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (423085227414446451888210644518726681563328090369609633957927166144949653218375284900521498027035285490342501116423054837666227348439821677785249758235622281052160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((12698672587144091789561460961577976295227390809313600910599511286160997026222648870404097084383152421859514466018227978356678579670286377960380553308764866292479 : Int) * 1277542591505 + (1 : Int) * 84617045482889290377642128903745336312665618073921926791585433228989930643675056980104299605407057098068500223284610967533245469687964335557049951647124456210432) * (423085227414446451888210644518726681563328090369609633957927166144949653218375284900521498027035285490342501116423054837666227348439821677785249758235622281052160 : Int) = (63493362936051630080752496010326191552384259443103656228284134440428623010505879430223599959337824977046529857627001864240178692310914373622202396263593053247227 : Int) * 84617045482889290377642128903745336312665618073921926791585433228989930643675056980104299605407057098068500223284610967533245469687964335557049951647124456210432 * 1277542591505 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS000G026082P00LogY * q11EdgeS000G026082P00LogH0)) + ((2 : Rat) * ((q11EdgeS000G026082P00LogY * q11EdgeS000G026082P00LogP6) / ((1 : Rat) - (q11EdgeS000G026082P00LogY ^ 2))))) + ((q11EdgeS000G026082P00LogUp - q11EdgeS000G026082P00LogDown) / q11EdgeS000G026082P00LogDown)) = N3.frac (63493362936051630080752496010326191552384259443103656228284134440428623010505879430223599959337824977046529857627001864240178692310914373622202396263593053247227) (423085227414446451888210644518726681563328090369609633957927166144949653218375284900521498027035285490342501116423054837666227348439821677785249758235622281052160) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS000G026082P00LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (423085227414446451888210644518726681563328090369609633957927166144949653218375284900521498027035285490342501116423054837666227348439821677785249758235622281052160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (40348551503605504216023506595490139156658944165192569156449047674651112863385704507877492716506508397135019408838563426748869643062574546602749801467478016000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((63493362936051630080752496010326191552384259443103656228284134440428623010505879430223599959337824977046529857627001864240178692310914373622202396263593053247227 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 423085227414446451888210644518726681563328090369609633957927166144949653218375284900521498027035285490342501116423054837666227348439821677785249758235622281052160) * (40348551503605504216023506595490139156658944165192569156449047674651112863385704507877492716506508397135019408838563426748869643062574546602749801467478016000000000000000000000 : Int) = (61990168378241091347210358834273779293817635417820359633784037313351227172181972586631737764997558202544829611759718078282415484701384433002793381227246372053478402866807306251 : Int) * 423085227414446451888210644518726681563328090369609633957927166144949653218375284900521498027035285490342501116423054837666227348439821677785249758235622281052160 * 250000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS000G026082P00LogY * q11EdgeS000G026082P00LogH0)) + ((2 : Rat) * ((q11EdgeS000G026082P00LogY * q11EdgeS000G026082P00LogP6) / ((1 : Rat) - (q11EdgeS000G026082P00LogY ^ 2))))) + ((q11EdgeS000G026082P00LogUp - q11EdgeS000G026082P00LogDown) / q11EdgeS000G026082P00LogDown)) + ((q11EdgeS000G026082P00LogK : Rat) * L2.hi)) = N3.frac (61990168378241091347210358834273779293817635417820359633784037313351227172181972586631737764997558202544829611759718078282415484701384433002793381227246372053478402866807306251) (40348551503605504216023506595490139156658944165192569156449047674651112863385704507877492716506508397135019408838563426748869643062574546602749801467478016000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (40348551503605504216023506595490139156658944165192569156449047674651112863385704507877492716506508397135019408838563426748869643062574546602749801467478016000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1689252981821 : Int) * 40348551503605504216023506595490139156658944165192569156449047674651112863385704507877492716506508397135019408838563426748869643062574546602749801467478016000000000000000000000 ≤ (61990168378209129733325497236075638066549552400620974327855025871644654463257239630981235273449586707221135638762395579051913590165243637298503827097385312512275810063188756469 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9251211447182815821936119421376096789878910223678558214428590814720376119819600489954819117455989845675134171031842045601177127912662454258782149081688768845671042371440082944 rfl
  have hInt114 : (61990168378209129733325497236075638066549552400620974327855025871644654463257239630981235273449586707221135638762395579051913590165243637298503827097385312512275810063188756469 : Int) * 1099511627776 < ((1689252981821 : Int)+1) * 40348551503605504216023506595490139156658944165192569156449047674651112863385704507877492716506508397135019408838563426748869643062574546602749801467478016000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 31097340056422688394087387174114042366780033941514010942020456859930736743566104017922673599050518551459885237806721381147692515149912092343967652385789247154328957628559917055 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS000G026082P00LogY * q11EdgeS000G026082P00LogH0)) - ((2 : Rat) * ((q11EdgeS000G026082P00LogY * q11EdgeS000G026082P00LogP6) / ((1 : Rat) - (q11EdgeS000G026082P00LogY ^ 2))))) + ((q11EdgeS000G026082P00LogK : Rat) * L2.lo))) = N3.frac (1689252981821) 1099511627776 := root129_rdn_cert (1689252981821 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (40348551503605504216023506595490139156658944165192569156449047674651112863385704507877492716506508397135019408838563426748869643062574546602749801467478016000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1689252981823 : Int)-1) * 40348551503605504216023506595490139156658944165192569156449047674651112863385704507877492716506508397135019408838563426748869643062574546602749801467478016000000000000000000000 < (61990168378241091347210358834273779293817635417820359633784037313351227172181972586631737764997558202544829611759718078282415484701384433002793381227246372053478402866807306251 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4044826052469490485223742196950273405217508527109103231301837688000237989829507416331147215153013720106765580750924109736354230793363914612829212477929306944006216166750027775 rfl
  have hInt118 : (61990168378241091347210358834273779293817635417820359633784037313351227172181972586631737764997558202544829611759718078282415484701384433002793381227246372053478402866807306251 : Int) * 1099511627776 ≤ (1689252981823 : Int) * 40348551503605504216023506595490139156658944165192569156449047674651112863385704507877492716506508397135019408838563426748869643062574546602749801467478016000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 36303725451136013730799764398539865751441435638083465925147209986650874873556197091546345501353494677028253828087639317012515412269210631989920588989548709055993783833249972224 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS000G026082P00LogY * q11EdgeS000G026082P00LogH0)) + ((2 : Rat) * ((q11EdgeS000G026082P00LogY * q11EdgeS000G026082P00LogP6) / ((1 : Rat) - (q11EdgeS000G026082P00LogY ^ 2))))) + ((q11EdgeS000G026082P00LogUp - q11EdgeS000G026082P00LogDown) / q11EdgeS000G026082P00LogDown)) + ((q11EdgeS000G026082P00LogK : Rat) * L2.hi))) = N3.frac (1689252981823) 1099511627776 := root129_rup_cert (1689252981823 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS000G026082P00LogPositive.lo = N3.frac (1689252981821) (1099511627776) := rfl
  have hBridge121 : q11EdgeS000G026082P00LogPositive.hi = N3.frac (1689252981823) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1689252981821 : Int) * 1099511627776 = (1689252981821 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS000G026082P00LogY * q11EdgeS000G026082P00LogH0)) - ((2 : Rat) * ((q11EdgeS000G026082P00LogY * q11EdgeS000G026082P00LogP6) / ((1 : Rat) - (q11EdgeS000G026082P00LogY ^ 2))))) + ((q11EdgeS000G026082P00LogK : Rat) * L2.lo))) = q11EdgeS000G026082P00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1689252981823 : Int) * 1099511627776 = (1689252981823 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS000G026082P00LogY * q11EdgeS000G026082P00LogH0)) + ((2 : Rat) * ((q11EdgeS000G026082P00LogY * q11EdgeS000G026082P00LogP6) / ((1 : Rat) - (q11EdgeS000G026082P00LogY ^ 2))))) + ((q11EdgeS000G026082P00LogUp - q11EdgeS000G026082P00LogDown) / q11EdgeS000G026082P00LogDown)) + ((q11EdgeS000G026082P00LogK : Rat) * L2.hi))) = q11EdgeS000G026082P00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS000G026082P00LogValue : QI := ⟨((1689252981821 : Rat) / 1099511627776), ((1689252981823 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G026082P00LogValue_exact : logI q11EdgeS000G026082P00LogArgument = q11EdgeS000G026082P00LogValue := by
  refine q11LogI082_exact q11EdgeS000G026082P00LogArgument q11EdgeS000G026082P00LogK q11EdgeS000G026082P00LogPositive q11EdgeS000G026082P00LogValue q11EdgeS000G026082P00LogK_exact q11EdgeS000G026082P00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G026082P00LogArgument = N3.frac (186060591078205148719663325390462332900161) (40033065183423689990269516606404025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (40033065183423689990269516606404025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40033065183423689990269516606404024999999 rfl
  have hInt7 : (0 : Int) * 40033065183423689990269516606404025000000 < (186060591078205148719663325390462332900161 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 186060591078205148719663325390462332900160 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G026082P00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G026082P00LogPositive.lo = N3.frac (1689252981821) (1099511627776) := rfl
  have hBridge10 : q11EdgeS000G026082P00LogPositive.hi = N3.frac (1689252981823) (1099511627776) := rfl
  have hBridge11 : q11EdgeS000G026082P00LogValue.lo = N3.frac (1689252981821) (1099511627776) := rfl
  have hBridge12 : q11EdgeS000G026082P00LogValue.hi = N3.frac (1689252981823) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1689252981821 : Int) * 1099511627776 = (1689252981821 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS000G026082P00LogPositive.lo = q11EdgeS000G026082P00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1689252981823 : Int) * 1099511627776 = (1689252981823 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS000G026082P00LogPositive.hi = q11EdgeS000G026082P00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G026082P00AtanMagnitude : Rat := ((143748975039247232373 : Rat) / 3103414870000000000)
def q11EdgeS000G026082P00AtanReduced : Rat := ((3103414870000000000 : Rat) / 143748975039247232373)
def q11EdgeS000G026082P00AtanRatio : Rat := ((3103414870000000000 : Rat) / 143748975039247232373)
def q11EdgeS000G026082P00AtanDown : Rat := ((11868748053 : Rat) / 549755813888)
def q11EdgeS000G026082P00AtanUp : Rat := ((23737496107 : Rat) / 1099511627776)
def q11EdgeS000G026082P00AtanIndex : Nat := 0
theorem q11EdgeS000G026082P00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G026082P00AtanArgument = q11EdgeS000G026082P00AtanMagnitude := by
  have hBridge1 : q11EdgeS000G026082P00AtanArgument = N3.frac (143748975039247232373) (3103414870000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (3103414870000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3103414869999999999 rfl
  have hInt5 : (0 : Int) * 3103414870000000000 ≤ (143748975039247232373 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 143748975039247232373 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G026082P00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G026082P00AtanMagnitude = N3.frac (143748975039247232373) (3103414870000000000) := rfl
  have hInt8 : (3103414870000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3103414870000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (143748975039247232373 : Int) * 3103414870000000000 = (143748975039247232373 : Int) * 3103414870000000000 := rfl
  have hBridge11 : q11EdgeS000G026082P00AtanArgument = q11EdgeS000G026082P00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G026082P00AtanReduced_exact : q11AtanPArg082 q11EdgeS000G026082P00AtanMagnitude = q11EdgeS000G026082P00AtanReduced := by
  have hBridge1 : q11EdgeS000G026082P00AtanMagnitude = N3.frac (143748975039247232373) (3103414870000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (3103414870000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3103414869999999999 rfl
  have hInt5 : (1 : Int) * 3103414870000000000 < (143748975039247232373 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 140645560169247232372 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G026082P00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (3103414870000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (143748975039247232373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (143748975039247232373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 3103414870000000000 * (143748975039247232373 : Int) = (3103414870000000000 : Int) * 1 * (143748975039247232373 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G026082P00AtanMagnitude) = N3.frac (3103414870000000000) (143748975039247232373) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G026082P00AtanReduced = N3.frac (3103414870000000000) (143748975039247232373) := rfl
  have hInt14 : (143748975039247232373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (143748975039247232373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3103414870000000000 : Int) * 143748975039247232373 = (3103414870000000000 : Int) * 143748975039247232373 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G026082P00AtanMagnitude) = q11EdgeS000G026082P00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G026082P00AtanIndex_exact : atIdx q11EdgeS000G026082P00AtanReduced = q11EdgeS000G026082P00AtanIndex := by
  have hBridge1 : q11EdgeS000G026082P00AtanReduced = N3.frac (3103414870000000000) (143748975039247232373) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (143748975039247232373 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 143748975039247232372 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (3103414870000000000 : Int) * 8 < (1 : Int) * 143748975039247232373 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 118921656079247232372 rfl
  have hBridge13 : q11EdgeS000G026082P00AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G026082P00AtanIndex]
theorem q11EdgeS000G026082P00AtanRatio_exact : (q11EdgeS000G026082P00AtanReduced - (q11EdgeS000G026082P00AtanIndex : Rat) / 4) / (1 + q11EdgeS000G026082P00AtanReduced * ((q11EdgeS000G026082P00AtanIndex : Rat) / 4)) = q11EdgeS000G026082P00AtanRatio := by
  have hBridge1 : q11EdgeS000G026082P00AtanReduced = N3.frac (3103414870000000000) (143748975039247232373) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G026082P00AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G026082P00AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G026082P00AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G026082P00AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (143748975039247232373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (143748975039247232373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((3103414870000000000 : Int) * 1 - (0 : Int) * 143748975039247232373) * (143748975039247232373 : Int) = (3103414870000000000 : Int) * 143748975039247232373 * 1 := rfl
  have hBridge16 : (q11EdgeS000G026082P00AtanReduced - ((q11EdgeS000G026082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (3103414870000000000) (143748975039247232373) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (143748975039247232373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3103414870000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 143748975039247232373 * 1 := rfl
  have hBridge22 : (q11EdgeS000G026082P00AtanReduced * ((q11EdgeS000G026082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G026082P00AtanReduced * ((q11EdgeS000G026082P00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (143748975039247232373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (143748975039247232373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (3103414870000000000 : Int) * 1 * (143748975039247232373 : Int) = (3103414870000000000 : Int) * 143748975039247232373 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G026082P00AtanReduced - ((q11EdgeS000G026082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G026082P00AtanReduced * ((q11EdgeS000G026082P00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (3103414870000000000) (143748975039247232373) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G026082P00AtanRatio = N3.frac (3103414870000000000) (143748975039247232373) := rfl
  have hInt35 : (143748975039247232373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (143748975039247232373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (3103414870000000000 : Int) * 143748975039247232373 = (3103414870000000000 : Int) * 143748975039247232373 := rfl
  have hBridge38 : ((q11EdgeS000G026082P00AtanReduced - ((q11EdgeS000G026082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G026082P00AtanReduced * ((q11EdgeS000G026082P00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G026082P00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G026082P00AtanDown_exact : rdn q11EdgeS000G026082P00AtanRatio = q11EdgeS000G026082P00AtanDown := by
  have hBridge1 : q11EdgeS000G026082P00AtanRatio = N3.frac (3103414870000000000) (143748975039247232373) := rfl
  have hInt2 : 0 < (143748975039247232373 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (23737496106 : Int) * 143748975039247232373 ≤ (3103414870000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 142321053494635360462 rfl
  have hInt4 : (3103414870000000000 : Int) * 1099511627776 < ((23737496106 : Int)+1) * 143748975039247232373 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1427921544611871910 rfl
  have hBridge5 : (rdn q11EdgeS000G026082P00AtanRatio) = N3.frac (23737496106) 1099511627776 := root129_rdn_cert (23737496106 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G026082P00AtanDown = N3.frac (11868748053) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (23737496106 : Int) * 549755813888 = (11868748053 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G026082P00AtanRatio) = q11EdgeS000G026082P00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G026082P00AtanUp_exact : rup q11EdgeS000G026082P00AtanRatio = q11EdgeS000G026082P00AtanUp := by
  have hBridge1 : q11EdgeS000G026082P00AtanRatio = N3.frac (3103414870000000000) (143748975039247232373) := rfl
  have hInt2 : 0 < (143748975039247232373 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((23737496107 : Int)-1) * 143748975039247232373 < (3103414870000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 142321053494635360461 rfl
  have hInt4 : (3103414870000000000 : Int) * 1099511627776 ≤ (23737496107 : Int) * 143748975039247232373 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1427921544611871911 rfl
  have hBridge5 : (rup q11EdgeS000G026082P00AtanRatio) = N3.frac (23737496107) 1099511627776 := root129_rup_cert (23737496107 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G026082P00AtanUp = N3.frac (23737496107) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (23737496107 : Int) * 1099511627776 = (23737496107 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G026082P00AtanRatio) = q11EdgeS000G026082P00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G026082P00AtanH0 : Rat := ((970714637827364144318347992013747733212395084169216341265697619867866289664582901820185298010358139798697720176971942293 : Rat) / (385 * 2 ^ 390))
def q11EdgeS000G026082P00AtanH1 : Rat := ((3211426212107245184028443490409152067127787258401362772095804345849876779174057129121983402235849 : Rat) / (1155 * 2 ^ 312))
def q11EdgeS000G026082P00AtanH2 : Rat := ((2125030426966306248324518292037224033143634153340712227174736347449600293 : Rat) / (385 * 2 ^ 234))
def q11EdgeS000G026082P00AtanH3 : Rat := ((1004418266130985485568446451409889741513550025175 : Rat) / (77 * 2 ^ 156))
def q11EdgeS000G026082P00AtanH4 : Rat := ((3323278199317119908824703 : Rat) / (99 * 2 ^ 78))
def q11EdgeS000G026082P00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G026082P00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G026082P00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G026082P00AtanP1 : Rat := ((140867180345591290809 : Rat) / (1 * 2 ^ 78))
def q11EdgeS000G026082P00AtanP2 : Rat := ((19843562498517341257080837523030807874481 : Rat) / (1 * 2 ^ 156))
def q11EdgeS000G026082P00AtanP3 : Rat := ((2795306697177654422094305727612852309242951592795970440945129 : Rat) / (1 * 2 ^ 234))
def q11EdgeS000G026082P00AtanP4 : Rat := ((393766972632563787139622610829168682093950109523224753918758827026256037051019361 : Rat) / (1 * 2 ^ 312))
def q11EdgeS000G026082P00AtanP5 : Rat := ((55468843147968873214518799516354145976466313622473398950507671334301718048519192288462690757240353049 : Rat) / (1 * 2 ^ 390))
def q11EdgeS000G026082P00AtanP6 : Rat := ((7813739531286247000695316225612989509667070178579219396469377883801492332928059892607605936164413093249119092866788826641 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS000G026082P00AtanH6_exact : hsum (-q11EdgeS000G026082P00AtanDown ^ 2) 6 0 = q11EdgeS000G026082P00AtanH6 := by
  have hBridge1 : q11EdgeS000G026082P00AtanDown = N3.frac (11868748053) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11868748053 : Int) * (11868748053 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (140867180345591290809 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G026082P00AtanDown * q11EdgeS000G026082P00AtanDown) = N3.frac (140867180345591290809) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G026082P00AtanDown ^ 2) = (q11EdgeS000G026082P00AtanDown * q11EdgeS000G026082P00AtanDown) := pow_two q11EdgeS000G026082P00AtanDown
  have hBridge8 : (q11EdgeS000G026082P00AtanDown ^ 2) = N3.frac (140867180345591290809) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G026082P00AtanDown ^ 2)) = N3.frac (-140867180345591290809) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (140867180345591290809) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G026082P00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G026082P00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G026082P00AtanH5_exact : hsum (-q11EdgeS000G026082P00AtanDown ^ 2) 5 1 = q11EdgeS000G026082P00AtanH5 := by
  have hBridge1 : q11EdgeS000G026082P00AtanDown = N3.frac (11868748053) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11868748053 : Int) * (11868748053 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (140867180345591290809 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G026082P00AtanDown * q11EdgeS000G026082P00AtanDown) = N3.frac (140867180345591290809) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G026082P00AtanDown ^ 2) = (q11EdgeS000G026082P00AtanDown * q11EdgeS000G026082P00AtanDown) := pow_two q11EdgeS000G026082P00AtanDown
  have hBridge8 : (q11EdgeS000G026082P00AtanDown ^ 2) = N3.frac (140867180345591290809) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G026082P00AtanDown ^ 2)) = N3.frac (-140867180345591290809) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (140867180345591290809) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G026082P00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G026082P00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-140867180345591290809 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G026082P00AtanDown ^ 2)) * q11EdgeS000G026082P00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G026082P00AtanDown ^ 2)) * q11EdgeS000G026082P00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G026082P00AtanDown ^ 2)) * q11EdgeS000G026082P00AtanH6)) = q11EdgeS000G026082P00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G026082P00AtanDown ^ 2) 5 0 q11EdgeS000G026082P00AtanH6 q11EdgeS000G026082P00AtanH5 q11EdgeS000G026082P00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_d3419bc13e84ea2d : q11EdgeS000G026082P00AtanH4 = N3.frac (3323278199317119908824703) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS000G026082P00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G026082P00AtanH4_exact : hsum (-q11EdgeS000G026082P00AtanDown ^ 2) 4 2 = q11EdgeS000G026082P00AtanH4 := by
  have hBridge1 : q11EdgeS000G026082P00AtanDown = N3.frac (11868748053) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11868748053 : Int) * (11868748053 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (140867180345591290809 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G026082P00AtanDown * q11EdgeS000G026082P00AtanDown) = N3.frac (140867180345591290809) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G026082P00AtanDown ^ 2) = (q11EdgeS000G026082P00AtanDown * q11EdgeS000G026082P00AtanDown) := pow_two q11EdgeS000G026082P00AtanDown
  have hBridge8 : (q11EdgeS000G026082P00AtanDown ^ 2) = N3.frac (140867180345591290809) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G026082P00AtanDown ^ 2)) = N3.frac (-140867180345591290809) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (140867180345591290809) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G026082P00AtanH4 = N3.frac (3323278199317119908824703) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_d3419bc13e84ea2d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G026082P00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-140867180345591290809 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-140867180345591290809 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G026082P00AtanDown ^ 2)) * q11EdgeS000G026082P00AtanH5) = N3.frac (-140867180345591290809) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-140867180345591290809 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3323278199317119908824703 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G026082P00AtanDown ^ 2)) * q11EdgeS000G026082P00AtanH5)) = N3.frac (3323278199317119908824703) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3323278199317119908824703 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3323278199317119908824703 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G026082P00AtanDown ^ 2)) * q11EdgeS000G026082P00AtanH5)) = q11EdgeS000G026082P00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G026082P00AtanDown ^ 2) 4 1 q11EdgeS000G026082P00AtanH5 q11EdgeS000G026082P00AtanH4 q11EdgeS000G026082P00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_b70bdb8fa8d3dcc4 : q11EdgeS000G026082P00AtanH3 = N3.frac (1004418266130985485568446451409889741513550025175) (((77 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS000G026082P00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G026082P00AtanH3_exact : hsum (-q11EdgeS000G026082P00AtanDown ^ 2) 3 3 = q11EdgeS000G026082P00AtanH3 := by
  have hBridge1 : q11EdgeS000G026082P00AtanDown = N3.frac (11868748053) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11868748053 : Int) * (11868748053 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (140867180345591290809 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G026082P00AtanDown * q11EdgeS000G026082P00AtanDown) = N3.frac (140867180345591290809) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G026082P00AtanDown ^ 2) = (q11EdgeS000G026082P00AtanDown * q11EdgeS000G026082P00AtanDown) := pow_two q11EdgeS000G026082P00AtanDown
  have hBridge8 : (q11EdgeS000G026082P00AtanDown ^ 2) = N3.frac (140867180345591290809) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G026082P00AtanDown ^ 2)) = N3.frac (-140867180345591290809) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (140867180345591290809) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G026082P00AtanH3 = N3.frac (1004418266130985485568446451409889741513550025175) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_b70bdb8fa8d3dcc4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G026082P00AtanH4 = N3.frac (3323278199317119908824703) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_d3419bc13e84ea2d
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-140867180345591290809 : Int) * (3323278199317119908824703 : Int) * (((11 * 2 ^ 156 : Nat) : Int) : Int) = (-52015647715752956655267297507833499986228303 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G026082P00AtanDown ^ 2)) * q11EdgeS000G026082P00AtanH4) = N3.frac (-52015647715752956655267297507833499986228303) (((11 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 156 : Nat) : Int) + (-52015647715752956655267297507833499986228303 : Int) * 7) * (((77 * 2 ^ 156 : Nat) : Int) : Int) = (1004418266130985485568446451409889741513550025175 : Int) * 7 * ((11 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G026082P00AtanDown ^ 2)) * q11EdgeS000G026082P00AtanH4)) = N3.frac (1004418266130985485568446451409889741513550025175) (((77 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (1004418266130985485568446451409889741513550025175 : Int) * ((77 * 2 ^ 156 : Nat) : Int) = (1004418266130985485568446451409889741513550025175 : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G026082P00AtanDown ^ 2)) * q11EdgeS000G026082P00AtanH4)) = q11EdgeS000G026082P00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G026082P00AtanDown ^ 2) 3 2 q11EdgeS000G026082P00AtanH4 q11EdgeS000G026082P00AtanH3 q11EdgeS000G026082P00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_c0b59fbd0ff082b8 : q11EdgeS000G026082P00AtanH2 = N3.frac (2125030426966306248324518292037224033143634153340712227174736347449600293) (((385 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS000G026082P00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G026082P00AtanH2_exact : hsum (-q11EdgeS000G026082P00AtanDown ^ 2) 2 4 = q11EdgeS000G026082P00AtanH2 := by
  have hBridge1 : q11EdgeS000G026082P00AtanDown = N3.frac (11868748053) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11868748053 : Int) * (11868748053 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (140867180345591290809 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G026082P00AtanDown * q11EdgeS000G026082P00AtanDown) = N3.frac (140867180345591290809) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G026082P00AtanDown ^ 2) = (q11EdgeS000G026082P00AtanDown * q11EdgeS000G026082P00AtanDown) := pow_two q11EdgeS000G026082P00AtanDown
  have hBridge8 : (q11EdgeS000G026082P00AtanDown ^ 2) = N3.frac (140867180345591290809) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G026082P00AtanDown ^ 2)) = N3.frac (-140867180345591290809) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (140867180345591290809) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G026082P00AtanH2 = N3.frac (2125030426966306248324518292037224033143634153340712227174736347449600293) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_c0b59fbd0ff082b8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G026082P00AtanH3 = N3.frac (1004418266130985485568446451409889741513550025175) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_b70bdb8fa8d3dcc4
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-140867180345591290809 : Int) * (1004418266130985485568446451409889741513550025175 : Int) * (((77 * 2 ^ 234 : Nat) : Int) : Int) = (-141489569037479641077302708819961242261482017553366363064222696116575 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G026082P00AtanDown ^ 2)) * q11EdgeS000G026082P00AtanH3) = N3.frac (-141489569037479641077302708819961242261482017553366363064222696116575) (((77 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 234 : Nat) : Int) + (-141489569037479641077302708819961242261482017553366363064222696116575 : Int) * 5) * (((385 * 2 ^ 234 : Nat) : Int) : Int) = (2125030426966306248324518292037224033143634153340712227174736347449600293 : Int) * 5 * ((77 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G026082P00AtanDown ^ 2)) * q11EdgeS000G026082P00AtanH3)) = N3.frac (2125030426966306248324518292037224033143634153340712227174736347449600293) (((385 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (2125030426966306248324518292037224033143634153340712227174736347449600293 : Int) * ((385 * 2 ^ 234 : Nat) : Int) = (2125030426966306248324518292037224033143634153340712227174736347449600293 : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G026082P00AtanDown ^ 2)) * q11EdgeS000G026082P00AtanH3)) = q11EdgeS000G026082P00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G026082P00AtanDown ^ 2) 2 3 q11EdgeS000G026082P00AtanH3 q11EdgeS000G026082P00AtanH2 q11EdgeS000G026082P00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_95f78c8552451723 : q11EdgeS000G026082P00AtanH1 = N3.frac (3211426212107245184028443490409152067127787258401362772095804345849876779174057129121983402235849) (((1155 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS000G026082P00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G026082P00AtanH1_exact : hsum (-q11EdgeS000G026082P00AtanDown ^ 2) 1 5 = q11EdgeS000G026082P00AtanH1 := by
  have hBridge1 : q11EdgeS000G026082P00AtanDown = N3.frac (11868748053) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11868748053 : Int) * (11868748053 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (140867180345591290809 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G026082P00AtanDown * q11EdgeS000G026082P00AtanDown) = N3.frac (140867180345591290809) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G026082P00AtanDown ^ 2) = (q11EdgeS000G026082P00AtanDown * q11EdgeS000G026082P00AtanDown) := pow_two q11EdgeS000G026082P00AtanDown
  have hBridge8 : (q11EdgeS000G026082P00AtanDown ^ 2) = N3.frac (140867180345591290809) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G026082P00AtanDown ^ 2)) = N3.frac (-140867180345591290809) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (140867180345591290809) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G026082P00AtanH1 = N3.frac (3211426212107245184028443490409152067127787258401362772095804345849876779174057129121983402235849) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_95f78c8552451723
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G026082P00AtanH2 = N3.frac (2125030426966306248324518292037224033143634153340712227174736347449600293) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_c0b59fbd0ff082b8
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-140867180345591290809 : Int) * (2125030426966306248324518292037224033143634153340712227174736347449600293 : Int) * (((385 * 2 ^ 312 : Nat) : Int) : Int) = (-299347044395331524481540794966972574645446558024019235787899054669451766911441020328974607037 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G026082P00AtanDown ^ 2)) * q11EdgeS000G026082P00AtanH2) = N3.frac (-299347044395331524481540794966972574645446558024019235787899054669451766911441020328974607037) (((385 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 312 : Nat) : Int) + (-299347044395331524481540794966972574645446558024019235787899054669451766911441020328974607037 : Int) * 3) * (((1155 * 2 ^ 312 : Nat) : Int) : Int) = (3211426212107245184028443490409152067127787258401362772095804345849876779174057129121983402235849 : Int) * 3 * ((385 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G026082P00AtanDown ^ 2)) * q11EdgeS000G026082P00AtanH2)) = N3.frac (3211426212107245184028443490409152067127787258401362772095804345849876779174057129121983402235849) (((1155 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (3211426212107245184028443490409152067127787258401362772095804345849876779174057129121983402235849 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) = (3211426212107245184028443490409152067127787258401362772095804345849876779174057129121983402235849 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G026082P00AtanDown ^ 2)) * q11EdgeS000G026082P00AtanH2)) = q11EdgeS000G026082P00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G026082P00AtanDown ^ 2) 1 4 q11EdgeS000G026082P00AtanH2 q11EdgeS000G026082P00AtanH1 q11EdgeS000G026082P00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_2bee647e29018351 : q11EdgeS000G026082P00AtanH0 = N3.frac (970714637827364144318347992013747733212395084169216341265697619867866289664582901820185298010358139798697720176971942293) (((385 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS000G026082P00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G026082P00AtanH0_exact : hsum (-q11EdgeS000G026082P00AtanDown ^ 2) 0 6 = q11EdgeS000G026082P00AtanH0 := by
  have hBridge1 : q11EdgeS000G026082P00AtanDown = N3.frac (11868748053) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11868748053 : Int) * (11868748053 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (140867180345591290809 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G026082P00AtanDown * q11EdgeS000G026082P00AtanDown) = N3.frac (140867180345591290809) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G026082P00AtanDown ^ 2) = (q11EdgeS000G026082P00AtanDown * q11EdgeS000G026082P00AtanDown) := pow_two q11EdgeS000G026082P00AtanDown
  have hBridge8 : (q11EdgeS000G026082P00AtanDown ^ 2) = N3.frac (140867180345591290809) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G026082P00AtanDown ^ 2)) = N3.frac (-140867180345591290809) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (140867180345591290809) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G026082P00AtanH0 = N3.frac (970714637827364144318347992013747733212395084169216341265697619867866289664582901820185298010358139798697720176971942293) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_2bee647e29018351
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G026082P00AtanH1 = N3.frac (3211426212107245184028443490409152067127787258401362772095804345849876779174057129121983402235849) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_95f78c8552451723
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-140867180345591290809 : Int) * (3211426212107245184028443490409152067127787258401362772095804345849876779174057129121983402235849 : Int) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (-150794851795823472207556053790910944769691455052264632548329612748294785108367645062222510006181590777593504188003947 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G026082P00AtanDown ^ 2)) * q11EdgeS000G026082P00AtanH1) = N3.frac (-150794851795823472207556053790910944769691455052264632548329612748294785108367645062222510006181590777593504188003947) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 390 : Nat) : Int) + (-150794851795823472207556053790910944769691455052264632548329612748294785108367645062222510006181590777593504188003947 : Int) * 1) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (970714637827364144318347992013747733212395084169216341265697619867866289664582901820185298010358139798697720176971942293 : Int) * 1 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G026082P00AtanDown ^ 2)) * q11EdgeS000G026082P00AtanH1)) = N3.frac (970714637827364144318347992013747733212395084169216341265697619867866289664582901820185298010358139798697720176971942293) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (970714637827364144318347992013747733212395084169216341265697619867866289664582901820185298010358139798697720176971942293 : Int) * ((385 * 2 ^ 390 : Nat) : Int) = (970714637827364144318347992013747733212395084169216341265697619867866289664582901820185298010358139798697720176971942293 : Int) * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G026082P00AtanDown ^ 2)) * q11EdgeS000G026082P00AtanH1)) = q11EdgeS000G026082P00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G026082P00AtanDown ^ 2) 0 5 q11EdgeS000G026082P00AtanH1 q11EdgeS000G026082P00AtanH0 q11EdgeS000G026082P00AtanH1_exact hBridge33
theorem q11EdgeS000G026082P00AtanP0_exact : (q11EdgeS000G026082P00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G026082P00AtanP0 := by
  have hBridge1 : q11EdgeS000G026082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G026082P00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_d1245e027065712b : q11EdgeS000G026082P00AtanP1 = N3.frac (140867180345591290809) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS000G026082P00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G026082P00AtanP1_exact : (q11EdgeS000G026082P00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G026082P00AtanP1 := by
  have hBridge1 : q11EdgeS000G026082P00AtanP1 = N3.frac (140867180345591290809) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_d1245e027065712b
  have hBridge2 : q11EdgeS000G026082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G026082P00AtanDown = N3.frac (11868748053) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (11868748053 : Int) * (11868748053 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (140867180345591290809 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G026082P00AtanDown * q11EdgeS000G026082P00AtanDown) = N3.frac (140867180345591290809) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G026082P00AtanDown ^ 2) = (q11EdgeS000G026082P00AtanDown * q11EdgeS000G026082P00AtanDown) := pow_two q11EdgeS000G026082P00AtanDown
  have hBridge10 : (q11EdgeS000G026082P00AtanDown ^ 2) = N3.frac (140867180345591290809) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (140867180345591290809 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (140867180345591290809 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G026082P00AtanP0 * (q11EdgeS000G026082P00AtanDown ^ 2)) = N3.frac (140867180345591290809) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (140867180345591290809 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (140867180345591290809 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G026082P00AtanP0 * (q11EdgeS000G026082P00AtanDown ^ 2)) = q11EdgeS000G026082P00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G026082P00AtanDown ^ 2) 0 q11EdgeS000G026082P00AtanP0 q11EdgeS000G026082P00AtanP1 q11EdgeS000G026082P00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_d1eda18a8ca65ea6 : q11EdgeS000G026082P00AtanP2 = N3.frac (19843562498517341257080837523030807874481) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS000G026082P00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G026082P00AtanP2_exact : (q11EdgeS000G026082P00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G026082P00AtanP2 := by
  have hBridge1 : q11EdgeS000G026082P00AtanP2 = N3.frac (19843562498517341257080837523030807874481) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_d1eda18a8ca65ea6
  have hBridge2 : q11EdgeS000G026082P00AtanP1 = N3.frac (140867180345591290809) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_d1245e027065712b
  have hBridge3 : q11EdgeS000G026082P00AtanDown = N3.frac (11868748053) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (11868748053 : Int) * (11868748053 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (140867180345591290809 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G026082P00AtanDown * q11EdgeS000G026082P00AtanDown) = N3.frac (140867180345591290809) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G026082P00AtanDown ^ 2) = (q11EdgeS000G026082P00AtanDown * q11EdgeS000G026082P00AtanDown) := pow_two q11EdgeS000G026082P00AtanDown
  have hBridge10 : (q11EdgeS000G026082P00AtanDown ^ 2) = N3.frac (140867180345591290809) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (140867180345591290809 : Int) * (140867180345591290809 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (19843562498517341257080837523030807874481 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G026082P00AtanP1 * (q11EdgeS000G026082P00AtanDown ^ 2)) = N3.frac (19843562498517341257080837523030807874481) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (19843562498517341257080837523030807874481 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (19843562498517341257080837523030807874481 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G026082P00AtanP1 * (q11EdgeS000G026082P00AtanDown ^ 2)) = q11EdgeS000G026082P00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G026082P00AtanDown ^ 2) 1 q11EdgeS000G026082P00AtanP1 q11EdgeS000G026082P00AtanP2 q11EdgeS000G026082P00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_22f8024fbb9f0ee2 : q11EdgeS000G026082P00AtanP3 = N3.frac (2795306697177654422094305727612852309242951592795970440945129) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS000G026082P00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G026082P00AtanP3_exact : (q11EdgeS000G026082P00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G026082P00AtanP3 := by
  have hBridge1 : q11EdgeS000G026082P00AtanP3 = N3.frac (2795306697177654422094305727612852309242951592795970440945129) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_22f8024fbb9f0ee2
  have hBridge2 : q11EdgeS000G026082P00AtanP2 = N3.frac (19843562498517341257080837523030807874481) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_d1eda18a8ca65ea6
  have hBridge3 : q11EdgeS000G026082P00AtanDown = N3.frac (11868748053) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (11868748053 : Int) * (11868748053 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (140867180345591290809 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G026082P00AtanDown * q11EdgeS000G026082P00AtanDown) = N3.frac (140867180345591290809) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G026082P00AtanDown ^ 2) = (q11EdgeS000G026082P00AtanDown * q11EdgeS000G026082P00AtanDown) := pow_two q11EdgeS000G026082P00AtanDown
  have hBridge10 : (q11EdgeS000G026082P00AtanDown ^ 2) = N3.frac (140867180345591290809) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (19843562498517341257080837523030807874481 : Int) * (140867180345591290809 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (2795306697177654422094305727612852309242951592795970440945129 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G026082P00AtanP2 * (q11EdgeS000G026082P00AtanDown ^ 2)) = N3.frac (2795306697177654422094305727612852309242951592795970440945129) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2795306697177654422094305727612852309242951592795970440945129 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (2795306697177654422094305727612852309242951592795970440945129 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G026082P00AtanP2 * (q11EdgeS000G026082P00AtanDown ^ 2)) = q11EdgeS000G026082P00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G026082P00AtanDown ^ 2) 2 q11EdgeS000G026082P00AtanP2 q11EdgeS000G026082P00AtanP3 q11EdgeS000G026082P00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_bbf1869486867488 : q11EdgeS000G026082P00AtanP4 = N3.frac (393766972632563787139622610829168682093950109523224753918758827026256037051019361) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS000G026082P00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G026082P00AtanP4_exact : (q11EdgeS000G026082P00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G026082P00AtanP4 := by
  have hBridge1 : q11EdgeS000G026082P00AtanP4 = N3.frac (393766972632563787139622610829168682093950109523224753918758827026256037051019361) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_bbf1869486867488
  have hBridge2 : q11EdgeS000G026082P00AtanP3 = N3.frac (2795306697177654422094305727612852309242951592795970440945129) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_22f8024fbb9f0ee2
  have hBridge3 : q11EdgeS000G026082P00AtanDown = N3.frac (11868748053) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (11868748053 : Int) * (11868748053 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (140867180345591290809 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G026082P00AtanDown * q11EdgeS000G026082P00AtanDown) = N3.frac (140867180345591290809) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G026082P00AtanDown ^ 2) = (q11EdgeS000G026082P00AtanDown * q11EdgeS000G026082P00AtanDown) := pow_two q11EdgeS000G026082P00AtanDown
  have hBridge10 : (q11EdgeS000G026082P00AtanDown ^ 2) = N3.frac (140867180345591290809) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2795306697177654422094305727612852309242951592795970440945129 : Int) * (140867180345591290809 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (393766972632563787139622610829168682093950109523224753918758827026256037051019361 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G026082P00AtanP3 * (q11EdgeS000G026082P00AtanDown ^ 2)) = N3.frac (393766972632563787139622610829168682093950109523224753918758827026256037051019361) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (393766972632563787139622610829168682093950109523224753918758827026256037051019361 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (393766972632563787139622610829168682093950109523224753918758827026256037051019361 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G026082P00AtanP3 * (q11EdgeS000G026082P00AtanDown ^ 2)) = q11EdgeS000G026082P00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G026082P00AtanDown ^ 2) 3 q11EdgeS000G026082P00AtanP3 q11EdgeS000G026082P00AtanP4 q11EdgeS000G026082P00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_64e5d20115a822fa : q11EdgeS000G026082P00AtanP5 = N3.frac (55468843147968873214518799516354145976466313622473398950507671334301718048519192288462690757240353049) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS000G026082P00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G026082P00AtanP5_exact : (q11EdgeS000G026082P00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G026082P00AtanP5 := by
  have hBridge1 : q11EdgeS000G026082P00AtanP5 = N3.frac (55468843147968873214518799516354145976466313622473398950507671334301718048519192288462690757240353049) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_64e5d20115a822fa
  have hBridge2 : q11EdgeS000G026082P00AtanP4 = N3.frac (393766972632563787139622610829168682093950109523224753918758827026256037051019361) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_bbf1869486867488
  have hBridge3 : q11EdgeS000G026082P00AtanDown = N3.frac (11868748053) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (11868748053 : Int) * (11868748053 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (140867180345591290809 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G026082P00AtanDown * q11EdgeS000G026082P00AtanDown) = N3.frac (140867180345591290809) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G026082P00AtanDown ^ 2) = (q11EdgeS000G026082P00AtanDown * q11EdgeS000G026082P00AtanDown) := pow_two q11EdgeS000G026082P00AtanDown
  have hBridge10 : (q11EdgeS000G026082P00AtanDown ^ 2) = N3.frac (140867180345591290809) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (393766972632563787139622610829168682093950109523224753918758827026256037051019361 : Int) * (140867180345591290809 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (55468843147968873214518799516354145976466313622473398950507671334301718048519192288462690757240353049 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G026082P00AtanP4 * (q11EdgeS000G026082P00AtanDown ^ 2)) = N3.frac (55468843147968873214518799516354145976466313622473398950507671334301718048519192288462690757240353049) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (55468843147968873214518799516354145976466313622473398950507671334301718048519192288462690757240353049 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (55468843147968873214518799516354145976466313622473398950507671334301718048519192288462690757240353049 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G026082P00AtanP4 * (q11EdgeS000G026082P00AtanDown ^ 2)) = q11EdgeS000G026082P00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G026082P00AtanDown ^ 2) 4 q11EdgeS000G026082P00AtanP4 q11EdgeS000G026082P00AtanP5 q11EdgeS000G026082P00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_f05f82dc80fd7b0e : q11EdgeS000G026082P00AtanP6 = N3.frac (7813739531286247000695316225612989509667070178579219396469377883801492332928059892607605936164413093249119092866788826641) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS000G026082P00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G026082P00AtanP6_exact : (q11EdgeS000G026082P00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G026082P00AtanP6 := by
  have hBridge1 : q11EdgeS000G026082P00AtanP6 = N3.frac (7813739531286247000695316225612989509667070178579219396469377883801492332928059892607605936164413093249119092866788826641) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_f05f82dc80fd7b0e
  have hBridge2 : q11EdgeS000G026082P00AtanP5 = N3.frac (55468843147968873214518799516354145976466313622473398950507671334301718048519192288462690757240353049) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_64e5d20115a822fa
  have hBridge3 : q11EdgeS000G026082P00AtanDown = N3.frac (11868748053) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (11868748053 : Int) * (11868748053 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (140867180345591290809 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G026082P00AtanDown * q11EdgeS000G026082P00AtanDown) = N3.frac (140867180345591290809) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G026082P00AtanDown ^ 2) = (q11EdgeS000G026082P00AtanDown * q11EdgeS000G026082P00AtanDown) := pow_two q11EdgeS000G026082P00AtanDown
  have hBridge10 : (q11EdgeS000G026082P00AtanDown ^ 2) = N3.frac (140867180345591290809) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (55468843147968873214518799516354145976466313622473398950507671334301718048519192288462690757240353049 : Int) * (140867180345591290809 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (7813739531286247000695316225612989509667070178579219396469377883801492332928059892607605936164413093249119092866788826641 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G026082P00AtanP5 * (q11EdgeS000G026082P00AtanDown ^ 2)) = N3.frac (7813739531286247000695316225612989509667070178579219396469377883801492332928059892607605936164413093249119092866788826641) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7813739531286247000695316225612989509667070178579219396469377883801492332928059892607605936164413093249119092866788826641 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (7813739531286247000695316225612989509667070178579219396469377883801492332928059892607605936164413093249119092866788826641 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G026082P00AtanP5 * (q11EdgeS000G026082P00AtanDown ^ 2)) = q11EdgeS000G026082P00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G026082P00AtanDown ^ 2) 5 q11EdgeS000G026082P00AtanP5 q11EdgeS000G026082P00AtanP6 q11EdgeS000G026082P00AtanP5_exact hBridge19
def q11EdgeS000G026082P00AtanSeries : QI := ⟨((45266769677497761171880083213051436799402938428853713727247043183940041885344626374180767638560373231872621810739249058764219030094789121678883519017363483 : Rat) / (5005 * 2 ^ 507)), ((45266769679405030641474385681443641959795707276552461223456031660112670246591402962819202947757707150876072772680996786253447876037975578795701731371407333 : Rat) / (5005 * 2 ^ 507))⟩
def q11EdgeS000G026082P00AtanShifted : QI := ⟨((45266769677497761171880083213051436799402938428853713727247043183940041885344626374180767638560373231872621810739249058764219030094789121678883519017363483 : Rat) / (5005 * 2 ^ 507)), ((45266769679405030641474385681443641959795707276552461223456031660112670246591402962819202947757707150876072772680996786253447876037975578795701731371407333 : Rat) / (5005 * 2 ^ 507))⟩
def q11EdgeS000G026082P00AtanPositive : QI := ⟨((61965850163173232173055289316250943601886987975107603800212557248433295197247601591054371275427153789827689451266655370434257432946343531951759153048800283022267441764719 : Rat) / (95462799072265625 * 2 ^ 507)), ((61965850163209610451407638163899661993275290169408768677161664156812998213431829639358432613581770860086889389500604725057574180088002064601248420942054066077161353881233 : Rat) / (95462799072265625 * 2 ^ 507))⟩
def q11EdgeS000G026082P00AtanValue : QI := ⟨((425843754245 : Rat) / 274877906944), ((851687508491 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_1464f90bd9f5d995 : q11EdgeS000G026082P00AtanSeries.lo = N3.frac (45266769677497761171880083213051436799402938428853713727247043183940041885344626374180767638560373231872621810739249058764219030094789121678883519017363483) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G026082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7d86776ed76fd59a : q11EdgeS000G026082P00AtanSeries.hi = N3.frac (45266769679405030641474385681443641959795707276552461223456031660112670246591402962819202947757707150876072772680996786253447876037975578795701731371407333) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G026082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G026082P00AtanSeries_exact : atser q11EdgeS000G026082P00AtanRatio = q11EdgeS000G026082P00AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G026082P00AtanRatio q11EdgeS000G026082P00AtanDown q11EdgeS000G026082P00AtanUp q11EdgeS000G026082P00AtanH0 q11EdgeS000G026082P00AtanP6 q11EdgeS000G026082P00AtanSeries
    q11EdgeS000G026082P00AtanDown_exact q11EdgeS000G026082P00AtanUp_exact q11EdgeS000G026082P00AtanH0_exact q11EdgeS000G026082P00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G026082P00AtanDown = N3.frac (11868748053) (549755813888) := rfl
  have hBridge5 : q11EdgeS000G026082P00AtanUp = N3.frac (23737496107) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G026082P00AtanH0 = N3.frac (970714637827364144318347992013747733212395084169216341265697619867866289664582901820185298010358139798697720176971942293) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_2bee647e29018351
  have hBridge7 : q11EdgeS000G026082P00AtanP6 = N3.frac (7813739531286247000695316225612989509667070178579219396469377883801492332928059892607605936164413093249119092866788826641) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_f05f82dc80fd7b0e
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (11868748053 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11868748053 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G026082P00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (11868748053 : Int) * (970714637827364144318347992013747733212395084169216341265697619867866289664582901820185298010358139798697720176971942293 : Int) * (((385 * 2 ^ 429 : Nat) : Int) : Int) = (11521167467732128338000403742389627957797777590700157572933032181493472142720852339035414411859662945568495378285974555525672105529 : Int) * 549755813888 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G026082P00AtanDown * q11EdgeS000G026082P00AtanH0) = N3.frac (11521167467732128338000403742389627957797777590700157572933032181493472142720852339035414411859662945568495378285974555525672105529) (((385 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (11868748053 : Int) * (7813739531286247000695316225612989509667070178579219396469377883801492332928059892607605936164413093249119092866788826641 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (92739305848602776675179624098963477974370463860226472518105763832490222364934338639453912047842620188388189677427826074557523279973 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G026082P00AtanDown * q11EdgeS000G026082P00AtanP6) = N3.frac (92739305848602776675179624098963477974370463860226472518105763832490222364934338639453912047842620188388189677427826074557523279973) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (92739305848602776675179624098963477974370463860226472518105763832490222364934338639453912047842620188388189677427826074557523279973 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (92739305848602776675179624098963477974370463860226472518105763832490222364934338639453912047842620188388189677427826074557523279973 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G026082P00AtanDown * q11EdgeS000G026082P00AtanP6) / (13 : Rat)) = N3.frac (92739305848602776675179624098963477974370463860226472518105763832490222364934338639453912047842620188388189677427826074557523279973) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((11521167467732128338000403742389627957797777590700157572933032181493472142720852339035414411859662945568495378285974555525672105529 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (92739305848602776675179624098963477974370463860226472518105763832490222364934338639453912047842620188388189677427826074557523279973 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (45266769677497761171880083213051436799402938428853713727247043183940041885344626374180767638560373231872621810739249058764219030094789121678883519017363483 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G026082P00AtanDown * q11EdgeS000G026082P00AtanH0) - ((q11EdgeS000G026082P00AtanDown * q11EdgeS000G026082P00AtanP6) / (13 : Rat))) = N3.frac (45266769677497761171880083213051436799402938428853713727247043183940041885344626374180767638560373231872621810739249058764219030094789121678883519017363483) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((11521167467732128338000403742389627957797777590700157572933032181493472142720852339035414411859662945568495378285974555525672105529 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (92739305848602776675179624098963477974370463860226472518105763832490222364934338639453912047842620188388189677427826074557523279973 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (45266769677497761171951492478554860937442826739409915605287308441112416269183567812331785109781372672625001323016087876309277936146408547756292811942942693 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G026082P00AtanDown * q11EdgeS000G026082P00AtanH0) + ((q11EdgeS000G026082P00AtanDown * q11EdgeS000G026082P00AtanP6) / (13 : Rat))) = N3.frac (45266769677497761171951492478554860937442826739409915605287308441112416269183567812331785109781372672625001323016087876309277936146408547756292811942942693) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((23737496107 : Int) * 549755813888 - (11868748053 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS000G026082P00AtanUp - q11EdgeS000G026082P00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((45266769677497761171951492478554860937442826739409915605287308441112416269183567812331785109781372672625001323016087876309277936146408547756292811942942693 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 507 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (45266769679405030641474385681443641959795707276552461223456031660112670246591402962819202947757707150876072772680996786253447876037975578795701731371407333 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G026082P00AtanDown * q11EdgeS000G026082P00AtanH0) + ((q11EdgeS000G026082P00AtanDown * q11EdgeS000G026082P00AtanP6) / (13 : Rat))) + (q11EdgeS000G026082P00AtanUp - q11EdgeS000G026082P00AtanDown)) = N3.frac (45266769679405030641474385681443641959795707276552461223456031660112670246591402962819202947757707150876072772680996786253447876037975578795701731371407333) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G026082P00AtanSeries.lo = N3.frac (45266769677497761171880083213051436799402938428853713727247043183940041885344626374180767638560373231872621810739249058764219030094789121678883519017363483) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_1464f90bd9f5d995
  have hBridge52 : q11EdgeS000G026082P00AtanSeries.hi = N3.frac (45266769679405030641474385681443641959795707276552461223456031660112670246591402962819202947757707150876072772680996786253447876037975578795701731371407333) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_7d86776ed76fd59a
  have hInt53 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (45266769677497761171880083213051436799402938428853713727247043183940041885344626374180767638560373231872621810739249058764219030094789121678883519017363483 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (45266769677497761171880083213051436799402938428853713727247043183940041885344626374180767638560373231872621810739249058764219030094789121678883519017363483 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G026082P00AtanDown * q11EdgeS000G026082P00AtanH0) - ((q11EdgeS000G026082P00AtanDown * q11EdgeS000G026082P00AtanP6) / (13 : Rat))) = q11EdgeS000G026082P00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (45266769679405030641474385681443641959795707276552461223456031660112670246591402962819202947757707150876072772680996786253447876037975578795701731371407333 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (45266769679405030641474385681443641959795707276552461223456031660112670246591402962819202947757707150876072772680996786253447876037975578795701731371407333 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G026082P00AtanDown * q11EdgeS000G026082P00AtanH0) + ((q11EdgeS000G026082P00AtanDown * q11EdgeS000G026082P00AtanP6) / (13 : Rat))) + (q11EdgeS000G026082P00AtanUp - q11EdgeS000G026082P00AtanDown)) = q11EdgeS000G026082P00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_73eb6a71e0c98906 : q11EdgeS000G026082P00AtanShifted.lo = N3.frac (45266769677497761171880083213051436799402938428853713727247043183940041885344626374180767638560373231872621810739249058764219030094789121678883519017363483) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G026082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_14e333f0454220d6 : q11EdgeS000G026082P00AtanShifted.hi = N3.frac (45266769679405030641474385681443641959795707276552461223456031660112670246591402962819202947757707150876072772680996786253447876037975578795701731371407333) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G026082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G026082P00AtanShifted_exact : atanS q11EdgeS000G026082P00AtanReduced = q11EdgeS000G026082P00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G026082P00AtanReduced q11EdgeS000G026082P00AtanRatio q11EdgeS000G026082P00AtanIndex q11EdgeS000G026082P00AtanSeries q11EdgeS000G026082P00AtanShifted
    q11EdgeS000G026082P00AtanIndex_exact q11EdgeS000G026082P00AtanRatio_exact q11EdgeS000G026082P00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G026082P00AtanSeries.lo = N3.frac (45266769677497761171880083213051436799402938428853713727247043183940041885344626374180767638560373231872621810739249058764219030094789121678883519017363483) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_1464f90bd9f5d995
  have hBridge5 : q11EdgeS000G026082P00AtanSeries.hi = N3.frac (45266769679405030641474385681443641959795707276552461223456031660112670246591402962819202947757707150876072772680996786253447876037975578795701731371407333) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_7d86776ed76fd59a
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) + (45266769677497761171880083213051436799402938428853713727247043183940041885344626374180767638560373231872621810739249058764219030094789121678883519017363483 : Int) * 1) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (45266769677497761171880083213051436799402938428853713727247043183940041885344626374180767638560373231872621810739249058764219030094789121678883519017363483 : Int) * 1 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G026082P00AtanSeries.lo) = N3.frac (45266769677497761171880083213051436799402938428853713727247043183940041885344626374180767638560373231872621810739249058764219030094789121678883519017363483) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) + (45266769679405030641474385681443641959795707276552461223456031660112670246591402962819202947757707150876072772680996786253447876037975578795701731371407333 : Int) * 1) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (45266769679405030641474385681443641959795707276552461223456031660112670246591402962819202947757707150876072772680996786253447876037975578795701731371407333 : Int) * 1 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G026082P00AtanSeries.hi) = N3.frac (45266769679405030641474385681443641959795707276552461223456031660112670246591402962819202947757707150876072772680996786253447876037975578795701731371407333) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G026082P00AtanShifted.lo = N3.frac (45266769677497761171880083213051436799402938428853713727247043183940041885344626374180767638560373231872621810739249058764219030094789121678883519017363483) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_73eb6a71e0c98906
  have hBridge17 : q11EdgeS000G026082P00AtanShifted.hi = N3.frac (45266769679405030641474385681443641959795707276552461223456031660112670246591402962819202947757707150876072772680996786253447876037975578795701731371407333) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_14e333f0454220d6
  have hInt18 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (45266769677497761171880083213051436799402938428853713727247043183940041885344626374180767638560373231872621810739249058764219030094789121678883519017363483 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (45266769677497761171880083213051436799402938428853713727247043183940041885344626374180767638560373231872621810739249058764219030094789121678883519017363483 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G026082P00AtanSeries.lo) = q11EdgeS000G026082P00AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (45266769679405030641474385681443641959795707276552461223456031660112670246591402962819202947757707150876072772680996786253447876037975578795701731371407333 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (45266769679405030641474385681443641959795707276552461223456031660112670246591402962819202947757707150876072772680996786253447876037975578795701731371407333 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G026082P00AtanSeries.hi) = q11EdgeS000G026082P00AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G026082P00AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_dbeace88e0de829b : q11EdgeS000G026082P00AtanPositive.lo = N3.frac (61965850163173232173055289316250943601886987975107603800212557248433295197247601591054371275427153789827689451266655370434257432946343531951759153048800283022267441764719) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G026082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c0651f0e20b2fad2 : q11EdgeS000G026082P00AtanPositive.hi = N3.frac (61965850163209610451407638163899661993275290169408768677161664156812998213431829639358432613581770860086889389500604725057574180088002064601248420942054066077161353881233) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G026082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G026082P00AtanPositive_exact : atanP q11EdgeS000G026082P00AtanMagnitude = q11EdgeS000G026082P00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G026082P00AtanMagnitude q11EdgeS000G026082P00AtanReduced q11EdgeS000G026082P00AtanShifted q11EdgeS000G026082P00AtanPositive
    q11EdgeS000G026082P00AtanReduced_exact q11EdgeS000G026082P00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G026082P00AtanMagnitude = N3.frac (143748975039247232373) (3103414870000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (3103414870000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3103414869999999999 rfl
  have hInt7 : (1 : Int) * 3103414870000000000 < (143748975039247232373 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 140645560169247232372 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G026082P00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G026082P00AtanShifted.lo = N3.frac (45266769677497761171880083213051436799402938428853713727247043183940041885344626374180767638560373231872621810739249058764219030094789121678883519017363483) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_73eb6a71e0c98906
  have hBridge24 : q11EdgeS000G026082P00AtanShifted.hi = N3.frac (45266769679405030641474385681443641959795707276552461223456031660112670246591402962819202947757707150876072772680996786253447876037975578795701731371407333) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_14e333f0454220d6
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) - (45266769679405030641474385681443641959795707276552461223456031660112670246591402962819202947757707150876072772680996786253447876037975578795701731371407333 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) = (61965850163173232173055289316250943601886987975107603800212557248433295197247601591054371275427153789827689451266655370434257432946343531951759153048800283022267441764719 : Int) * 100000000000000000000 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G026082P00AtanShifted.hi) = N3.frac (61965850163173232173055289316250943601886987975107603800212557248433295197247601591054371275427153789827689451266655370434257432946343531951759153048800283022267441764719) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) - (45266769677497761171880083213051436799402938428853713727247043183940041885344626374180767638560373231872621810739249058764219030094789121678883519017363483 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) = (61965850163209610451407638163899661993275290169408768677161664156812998213431829639358432613581770860086889389500604725057574180088002064601248420942054066077161353881233 : Int) * 200000000000000000000 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G026082P00AtanShifted.lo) = N3.frac (61965850163209610451407638163899661993275290169408768677161664156812998213431829639358432613581770860086889389500604725057574180088002064601248420942054066077161353881233) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G026082P00AtanPositive.lo = N3.frac (61965850163173232173055289316250943601886987975107603800212557248433295197247601591054371275427153789827689451266655370434257432946343531951759153048800283022267441764719) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_dbeace88e0de829b
  have hBridge46 : q11EdgeS000G026082P00AtanPositive.hi = N3.frac (61965850163209610451407638163899661993275290169408768677161664156812998213431829639358432613581770860086889389500604725057574180088002064601248420942054066077161353881233) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c0651f0e20b2fad2
  have hInt47 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (61965850163173232173055289316250943601886987975107603800212557248433295197247601591054371275427153789827689451266655370434257432946343531951759153048800283022267441764719 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) = (61965850163173232173055289316250943601886987975107603800212557248433295197247601591054371275427153789827689451266655370434257432946343531951759153048800283022267441764719 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G026082P00AtanShifted.hi) = q11EdgeS000G026082P00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (61965850163209610451407638163899661993275290169408768677161664156812998213431829639358432613581770860086889389500604725057574180088002064601248420942054066077161353881233 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) = (61965850163209610451407638163899661993275290169408768677161664156812998213431829639358432613581770860086889389500604725057574180088002064601248420942054066077161353881233 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G026082P00AtanShifted.lo) = q11EdgeS000G026082P00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G026082P00AtanValue_exact : atanI q11EdgeS000G026082P00AtanArgument = q11EdgeS000G026082P00AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G026082P00AtanArgument q11EdgeS000G026082P00AtanMagnitude q11EdgeS000G026082P00AtanPositive q11EdgeS000G026082P00AtanValue
    q11EdgeS000G026082P00AtanMagnitude_exact q11EdgeS000G026082P00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G026082P00AtanArgument = N3.frac (143748975039247232373) (3103414870000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (3103414870000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3103414869999999999 rfl
  have hInt7 : (0 : Int) * 3103414870000000000 ≤ (143748975039247232373 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 143748975039247232373 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G026082P00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G026082P00AtanPositive.lo = N3.frac (61965850163173232173055289316250943601886987975107603800212557248433295197247601591054371275427153789827689451266655370434257432946343531951759153048800283022267441764719) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_dbeace88e0de829b
  have hBridge10 : q11EdgeS000G026082P00AtanPositive.hi = N3.frac (61965850163209610451407638163899661993275290169408768677161664156812998213431829639358432613581770860086889389500604725057574180088002064601248420942054066077161353881233) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c0651f0e20b2fad2
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1703375016980 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) ≤ (61965850163173232173055289316250943601886987975107603800212557248433295197247601591054371275427153789827689451266655370434257432946343531951759153048800283022267441764719 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 20614018189800369071436907833298300347309693622943619749528184100672540671272078457687545530769157207159396014385271823839277085999386654887967793198771749133473697234944 rfl
  have hInt13 : (61965850163173232173055289316250943601886987975107603800212557248433295197247601591054371275427153789827689451266655370434257432946343531951759153048800283022267441764719 : Int) * 1099511627776 < ((1703375016980 : Int)+1) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 19384321635688376190809221152595580894985944659394122612200022191615422343877814479789912506562752720917234488687086953995518736784198287084466973854028250866526302765055 rfl
  have hBridge14 : (rdn q11EdgeS000G026082P00AtanPositive.lo) = N3.frac (1703375016980) 1099511627776 := root129_rdn_cert (1703375016980 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1703375016982 : Int)-1) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) < (61965850163209610451407638163899661993275290169408768677161664156812998213431829639358432613581770860086889389500604725057574180088002064601248420942054066077161353881233 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 20614018411191128560430967602984825246080479967877154929814135812562031344916223626341878384086329606131079118340581019770849757015388709269534241902343023354471207927807 rfl
  have hInt17 : (61965850163209610451407638163899661993275290169408768677161664156812998213431829639358432613581770860086889389500604725057574180088002064601248420942054066077161353881233 : Int) * 1099511627776 ≤ (1703375016982 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 19384321414297616701815161382909055996215158314460587431914070479725931670233669311135579653245580321945551384731777758063946065768196232702900525150456976645528792072192 rfl
  have hBridge18 : (rup q11EdgeS000G026082P00AtanPositive.hi) = N3.frac (1703375016982) 1099511627776 := root129_rup_cert (1703375016982 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G026082P00AtanValue.lo = N3.frac (425843754245) (274877906944) := rfl
  have hBridge20 : q11EdgeS000G026082P00AtanValue.hi = N3.frac (851687508491) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1703375016980 : Int) * 274877906944 = (425843754245 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G026082P00AtanPositive.lo) = q11EdgeS000G026082P00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1703375016982 : Int) * 549755813888 = (851687508491 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G026082P00AtanPositive.hi) = q11EdgeS000G026082P00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G026082P00 : EV := ⟨⟨((-235051853313 : Rat) / 549755813888), ((-235051853311 : Rat) / 549755813888)⟩, ⟨((1689252981821 : Rat) / 2199023255552), ((1689252981823 : Rat) / 2199023255552)⟩, ⟨((425843754245 : Rat) / 274877906944), ((851687508491 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS000G026082P00AtU_exact : edge q11EdgeS000G026082P00U q11EdgeS000G026082Y = q11EdgeS000G026082P00 := by
  refine q11Edge082_exact q11EdgeS000G026082P00U q11EdgeS000G026082Y q11EdgeS000G026082P00LogArgument q11EdgeS000G026082P00AtanArgument q11EdgeS000G026082P00LogValue q11EdgeS000G026082P00AtanValue q11EdgeS000G026082P00
    q11EdgeS000G026082P00LogArgument_exact q11EdgeS000G026082P00AtanArgument_exact q11EdgeS000G026082P00LogValue_exact q11EdgeS000G026082P00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G026082P00U = N3.frac (431246925117741697119) (200082645882704405000) := rfl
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
  have hInt18 : (0 : Int) * 200082645882704405000 ≤ (431246925117741697119 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 431246925117741697119 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G026082P00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (40016529176540881 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40016529176540880 rfl
  have hInt22 : (0 : Int) * 40016529176540881 ≤ (1862048922000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1862048922000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G026082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G026082P00LogValue.lo = N3.frac (1689252981821) (1099511627776) := rfl
  have hBridge25 : q11EdgeS000G026082P00LogValue.hi = N3.frac (1689252981823) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1689252981821 : Int) * (2199023255552 : Int) = (1689252981821 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G026082P00LogValue.lo) = N3.frac (1689252981821) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1689252981823 : Int) * (2199023255552 : Int) = (1689252981823 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G026082P00LogValue.hi) = N3.frac (1689252981823) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G026082P00AtanValue.lo = N3.frac (425843754245) (274877906944) := rfl
  have hBridge37 : q11EdgeS000G026082P00AtanValue.hi = N3.frac (851687508491) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1689252981821 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-509770273731 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G026082P00LogValue.lo) - (1 : Rat)) = N3.frac (-509770273731) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (200082645882704405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (439986391328442609413191106560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (431246925117741697119 : Int) * (-509770273731 : Int) * (439986391328442609413191106560000 : Int) = (-219836863062923244344905124080989 : Int) * 200082645882704405000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS000G026082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G026082P00LogValue.lo) - (1 : Rat))) = N3.frac (-219836863062923244344905124080989) (439986391328442609413191106560000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (40016529176540881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (85934842056336447151013888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (1862048922000000 : Int) * (425843754245 : Int) * (85934842056336447151013888 : Int) = (6194858621346368546015625 : Int) * 40016529176540881 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS000G026082Y * q11EdgeS000G026082P00AtanValue.lo) = N3.frac (6194858621346368546015625) (85934842056336447151013888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (439986391328442609413191106560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (85934842056336447151013888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (439986391328442609413191106560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-219836863062923244344905124080989 : Int) * 85934842056336447151013888 + (6194858621346368546015625 : Int) * 439986391328442609413191106560000) * (439986391328442609413191106560000 : Int) = (-188119186921629837389305124080989 : Int) * 439986391328442609413191106560000 * 85934842056336447151013888 := rfl
  have hBridge57 : ((q11EdgeS000G026082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G026082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS000G026082Y * q11EdgeS000G026082P00AtanValue.lo)) = N3.frac (-188119186921629837389305124080989) (439986391328442609413191106560000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1689252981823 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-509770273729 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G026082P00LogValue.hi) - (1 : Rat)) = N3.frac (-509770273729) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (200082645882704405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (439986391328442609413191106560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (431246925117741697119 : Int) * (-509770273729 : Int) * (439986391328442609413191106560000 : Int) = (-219836863062060750494669640686751 : Int) * 200082645882704405000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS000G026082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G026082P00LogValue.hi) - (1 : Rat))) = N3.frac (-219836863062060750494669640686751) (439986391328442609413191106560000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (40016529176540881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (171869684112672894302027776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (1862048922000000 : Int) * (851687508491 : Int) * (171869684112672894302027776 : Int) = (12389717242707284349234375 : Int) * 40016529176540881 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS000G026082Y * q11EdgeS000G026082P00AtanValue.hi) = N3.frac (12389717242707284349234375) (171869684112672894302027776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (439986391328442609413191106560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (171869684112672894302027776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (439986391328442609413191106560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-219836863062060750494669640686751 : Int) * 171869684112672894302027776 + (12389717242707284349234375 : Int) * 439986391328442609413191106560000) * (439986391328442609413191106560000 : Int) = (-188119186920730102560629640686751 : Int) * 439986391328442609413191106560000 * 171869684112672894302027776 := rfl
  have hBridge77 : ((q11EdgeS000G026082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G026082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS000G026082Y * q11EdgeS000G026082P00AtanValue.hi)) = N3.frac (-188119186920730102560629640686751) (439986391328442609413191106560000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (439986391328442609413191106560000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-470103706626 : Int) * 439986391328442609413191106560000 ≤ (-188119186921629837389305124080989 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 399781814211634780928672620609536 rfl
  have hInt80 : (-188119186921629837389305124080989 : Int) * 1099511627776 < ((-470103706626 : Int)+1) * 439986391328442609413191106560000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40204577116807828484518485950463 rfl
  have hBridge81 : (rdn ((q11EdgeS000G026082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G026082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS000G026082Y * q11EdgeS000G026082P00AtanValue.lo))) = N3.frac (-470103706626) 1099511627776 := root129_rdn_cert (-470103706626 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (439986391328442609413191106560000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-470103706622 : Int)-1) * 439986391328442609413191106560000 < (-188119186920730102560629640686751 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 69091546270048181551380220084223 rfl
  have hInt84 : (-188119186920730102560629640686751 : Int) * 1099511627776 ≤ (-470103706622 : Int) * 439986391328442609413191106560000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 370894845058394427861810886475776 rfl
  have hBridge85 : (rup ((q11EdgeS000G026082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G026082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS000G026082Y * q11EdgeS000G026082P00AtanValue.hi))) = N3.frac (-470103706622) 1099511627776 := root129_rup_cert (-470103706622 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G026082P00.g.lo = N3.frac (-235051853313) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-470103706626 : Int) * 549755813888 = (-235051853313 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G026082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G026082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS000G026082Y * q11EdgeS000G026082P00AtanValue.lo))) = q11EdgeS000G026082P00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G026082P00.g.hi = N3.frac (-235051853311) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-470103706622 : Int) * 549755813888 = (-235051853311 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G026082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G026082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS000G026082Y * q11EdgeS000G026082P00AtanValue.hi))) = q11EdgeS000G026082P00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G026082P00.l.lo = N3.frac (1689252981821) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1689252981821 : Int) * 2199023255552 = (1689252981821 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G026082P00LogValue.lo) = q11EdgeS000G026082P00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G026082P00.l.hi = N3.frac (1689252981823) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1689252981823 : Int) * 2199023255552 = (1689252981823 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G026082P00LogValue.hi) = q11EdgeS000G026082P00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G026082P00.a.lo = N3.frac (425843754245) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (425843754245 : Int) * 274877906944 = (425843754245 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS000G026082P00AtanValue.lo = q11EdgeS000G026082P00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G026082P00.a.hi = N3.frac (851687508491) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (851687508491 : Int) * 549755813888 = (851687508491 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS000G026082P00AtanValue.hi = q11EdgeS000G026082P00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G026082P00_exact : edge (q11EdgeS000G026082X - pinnedEdge 0) q11EdgeS000G026082Y = q11EdgeS000G026082P00 := by
  rw [q11EdgeS000G026082P00U_exact]
  exact q11EdgeS000G026082P00AtU_exact

end Li2Lean.P0.Q11Data
end
