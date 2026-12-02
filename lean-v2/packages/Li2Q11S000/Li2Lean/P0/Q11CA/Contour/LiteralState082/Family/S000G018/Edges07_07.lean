/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S000G018.Coordinates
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
def q11EdgeS000G018082P07U : Rat := ((1281143220748885163 : Rat) / 1000201363904575625)
def q11EdgeS000G018082P07LogArgument : Rat := ((1642383924522811733895418707361536569 : Rat) / 1000402768356573315941410811344140625)
def q11EdgeS000G018082P07AtanArgument : Rat := ((1281143220748885163 : Rat) / 32495729750000000)
theorem q11EdgeS000G018082P07U_exact : q11EdgeS000G018082X - pinnedEdge 7 = q11EdgeS000G018082P07U := by
  have hBridge1 : q11EdgeS000G018082X = N3.frac (19250958041132261929) (8001610911236605000) := rfl
  have hBridge2 : pinnedEdge 7 = N3.frac (36) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (8001610911236605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1000201363904575625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((19250958041132261929 : Int) * 32 - (36 : Int) * 8001610911236605000) * (1000201363904575625 : Int) = (1281143220748885163 : Int) * 8001610911236605000 * 32 := rfl
  have hBridge7 : (q11EdgeS000G018082X - pinnedEdge 7) = N3.frac (1281143220748885163) (1000201363904575625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G018082P07U = N3.frac (1281143220748885163) (1000201363904575625) := rfl
  have hInt9 : (1000201363904575625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1000201363904575625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1281143220748885163 : Int) * 1000201363904575625 = (1281143220748885163 : Int) * 1000201363904575625 := rfl
  have hBridge12 : (q11EdgeS000G018082X - pinnedEdge 7) = q11EdgeS000G018082P07U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G018082P07LogArgument_exact : q11EdgeS000G018082P07U ^ 2 + q11EdgeS000G018082Y ^ 2 = q11EdgeS000G018082P07LogArgument := by
  have hBridge1 : q11EdgeS000G018082P07U = N3.frac (1281143220748885163) (1000201363904575625) := rfl
  have hInt2 : (1000201363904575625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1000201363904575625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1000402768356573315941410811344140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1281143220748885163 : Int) * (1281143220748885163 : Int) * (1000402768356573315941410811344140625 : Int) = (1641327952070826698832918707361536569 : Int) * 1000201363904575625 * 1000201363904575625 := rfl
  have hBridge6 : (q11EdgeS000G018082P07U * q11EdgeS000G018082P07U) = N3.frac (1641327952070826698832918707361536569) (1000402768356573315941410811344140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G018082P07U ^ 2) = (q11EdgeS000G018082P07U * q11EdgeS000G018082P07U) := pow_two q11EdgeS000G018082P07U
  have hBridge8 : (q11EdgeS000G018082P07U ^ 2) = N3.frac (1641327952070826698832918707361536569) (1000402768356573315941410811344140625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G018082Y = N3.frac (51993167600000) (1600322182247321) := rfl
  have hInt10 : (1600322182247321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1600322182247321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2561031086992827688810011677041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (51993167600000 : Int) * (51993167600000 : Int) * (2561031086992827688810011677041 : Int) = (2703289477081689760000000000 : Int) * 1600322182247321 * 1600322182247321 := rfl
  have hBridge14 : (q11EdgeS000G018082Y * q11EdgeS000G018082Y) = N3.frac (2703289477081689760000000000) (2561031086992827688810011677041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS000G018082Y ^ 2) = (q11EdgeS000G018082Y * q11EdgeS000G018082Y) := pow_two q11EdgeS000G018082Y
  have hBridge16 : (q11EdgeS000G018082Y ^ 2) = N3.frac (2703289477081689760000000000) (2561031086992827688810011677041) := hBridge15.trans hBridge14
  have hInt17 : (1000402768356573315941410811344140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2561031086992827688810011677041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1000402768356573315941410811344140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((1641327952070826698832918707361536569 : Int) * 2561031086992827688810011677041 + (2703289477081689760000000000 : Int) * 1000402768356573315941410811344140625) * (1000402768356573315941410811344140625 : Int) = (1642383924522811733895418707361536569 : Int) * 1000402768356573315941410811344140625 * 2561031086992827688810011677041 := rfl
  have hBridge21 : ((q11EdgeS000G018082P07U ^ 2) + (q11EdgeS000G018082Y ^ 2)) = N3.frac (1642383924522811733895418707361536569) (1000402768356573315941410811344140625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G018082P07LogArgument = N3.frac (1642383924522811733895418707361536569) (1000402768356573315941410811344140625) := rfl
  have hInt23 : (1000402768356573315941410811344140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1000402768356573315941410811344140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1642383924522811733895418707361536569 : Int) * 1000402768356573315941410811344140625 = (1642383924522811733895418707361536569 : Int) * 1000402768356573315941410811344140625 := rfl
  have hBridge26 : ((q11EdgeS000G018082P07U ^ 2) + (q11EdgeS000G018082Y ^ 2)) = q11EdgeS000G018082P07LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G018082P07AtanArgument_exact : q11EdgeS000G018082P07U / q11EdgeS000G018082Y = q11EdgeS000G018082P07AtanArgument := by
  have hBridge1 : q11EdgeS000G018082P07U = N3.frac (1281143220748885163) (1000201363904575625) := rfl
  have hBridge2 : q11EdgeS000G018082Y = N3.frac (51993167600000) (1600322182247321) := rfl
  have hInt3 : (1000201363904575625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1600322182247321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (32495729750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (51993167600000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1281143220748885163 : Int) * 1600322182247321 * (32495729750000000 : Int) = (1281143220748885163 : Int) * 1000201363904575625 * (51993167600000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G018082P07U / q11EdgeS000G018082Y) = N3.frac (1281143220748885163) (32495729750000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G018082P07AtanArgument = N3.frac (1281143220748885163) (32495729750000000) := rfl
  have hInt10 : (32495729750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (32495729750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1281143220748885163 : Int) * 32495729750000000 = (1281143220748885163 : Int) * 32495729750000000 := rfl
  have hBridge13 : (q11EdgeS000G018082P07U / q11EdgeS000G018082Y) = q11EdgeS000G018082P07AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G018082P07LogK : Int := 1
def q11EdgeS000G018082P07LogDown : Rat := ((451273296967 : Rat) / 549755813888)
def q11EdgeS000G018082P07LogUp : Rat := ((902546593935 : Rat) / 1099511627776)
def q11EdgeS000G018082P07LogY : Rat := ((-98482516921 : Rat) / 1001029110855)
theorem q11EdgeS000G018082P07LogK_exact : logRed q11EdgeS000G018082P07LogArgument = q11EdgeS000G018082P07LogK := by
  have hBridge1 : q11EdgeS000G018082P07LogArgument = N3.frac (1642383924522811733895418707361536569) (1000402768356573315941410811344140625) := rfl
  have hInt2 : (1000402768356573315941410811344140625 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-430362560284614466882425851626098221 : Int) * 1642383924522811733895418707361536569 + (706535980392247759085786708482799654 : Int) * 1000402768356573315941410811344140625 = 1 := rfl
  have hBridge4 : q11EdgeS000G018082P07LogArgument.num = (1642383924522811733895418707361536569 : Int) ∧ q11EdgeS000G018082P07LogArgument.den = (1000402768356573315941410811344140625 : Nat) := N3.canonical hInt2 (-430362560284614466882425851626098221) (706535980392247759085786708482799654) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 120 ≤ 1642383924522811733895418707361536569 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (1642383924522811733895418707361536569 : Nat) < 2 ^ (120 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 1642383924522811733895418707361536569 = 120 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 119 ≤ 1000402768356573315941410811344140625 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1000402768356573315941410811344140625 : Nat) < 2 ^ (119 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1000402768356573315941410811344140625 = 119 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (1000402768356573315941410811344140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2000805536713146631882821622688281250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1642383924522811733895418707361536569 : Int) * 1 * (2000805536713146631882821622688281250 : Int) = (1642383924522811733895418707361536569 : Int) * 1000402768356573315941410811344140625 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS000G018082P07LogArgument / pow2z (1 : Int)) = N3.frac (1642383924522811733895418707361536569) (2000805536713146631882821622688281250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (2000805536713146631882821622688281250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2000805536713146631882821622688281249 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (1642383924522811733895418707361536569 : Int) * 3 ≤ (4 : Int) * 2000805536713146631882821622688281250 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3076070373284151325845030368668515293 rfl
  have hBridge42 : (q11EdgeS000G018082P07LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (2000805536713146631882821622688281250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2000805536713146631882821622688281249 rfl
  have hInt45 : (2 : Int) * 2000805536713146631882821622688281250 ≤ (1642383924522811733895418707361536569 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 925540700142141937920612876708047207 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G018082P07LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (120 : Int) - 119 = 1 := rfl
  have he : (Nat.log2 q11EdgeS000G018082P07LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G018082P07LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1642383924522811733895418707361536569 : Int) - (Nat.log2 1000402768356573315941410811344140625 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS000G018082P07LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS000G018082P07LogDown_exact : rdn (q11EdgeS000G018082P07LogArgument / pow2z q11EdgeS000G018082P07LogK) = q11EdgeS000G018082P07LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G018082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS000G018082P07LogK]
  have hBridge8 : pow2z q11EdgeS000G018082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G018082P07LogArgument = N3.frac (1642383924522811733895418707361536569) (1000402768356573315941410811344140625) := rfl
  have hInt10 : (1000402768356573315941410811344140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2000805536713146631882821622688281250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1642383924522811733895418707361536569 : Int) * 1 * (2000805536713146631882821622688281250 : Int) = (1642383924522811733895418707361536569 : Int) * 1000402768356573315941410811344140625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS000G018082P07LogArgument / pow2z q11EdgeS000G018082P07LogK) = N3.frac (1642383924522811733895418707361536569) (2000805536713146631882821622688281250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (2000805536713146631882821622688281250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (902546593934 : Int) * 2000805536713146631882821622688281250 ≤ (1642383924522811733895418707361536569 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 472571374399991317569728309604203044 rfl
  have hInt18 : (1642383924522811733895418707361536569 : Int) * 1099511627776 < ((902546593934 : Int)+1) * 2000805536713146631882821622688281250 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1528234162313155314313093313084078205 rfl
  have hBridge19 : (rdn (q11EdgeS000G018082P07LogArgument / pow2z q11EdgeS000G018082P07LogK)) = N3.frac (902546593934) 1099511627776 := root129_rdn_cert (902546593934 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G018082P07LogDown = N3.frac (451273296967) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (902546593934 : Int) * 549755813888 = (451273296967 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G018082P07LogArgument / pow2z q11EdgeS000G018082P07LogK)) = q11EdgeS000G018082P07LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G018082P07LogUp_exact : rup (q11EdgeS000G018082P07LogArgument / pow2z q11EdgeS000G018082P07LogK) = q11EdgeS000G018082P07LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G018082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS000G018082P07LogK]
  have hBridge8 : pow2z q11EdgeS000G018082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G018082P07LogArgument = N3.frac (1642383924522811733895418707361536569) (1000402768356573315941410811344140625) := rfl
  have hInt10 : (1000402768356573315941410811344140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2000805536713146631882821622688281250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1642383924522811733895418707361536569 : Int) * 1 * (2000805536713146631882821622688281250 : Int) = (1642383924522811733895418707361536569 : Int) * 1000402768356573315941410811344140625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS000G018082P07LogArgument / pow2z q11EdgeS000G018082P07LogK) = N3.frac (1642383924522811733895418707361536569) (2000805536713146631882821622688281250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (2000805536713146631882821622688281250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((902546593935 : Int)-1) * 2000805536713146631882821622688281250 < (1642383924522811733895418707361536569 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 472571374399991317569728309604203043 rfl
  have hInt18 : (1642383924522811733895418707361536569 : Int) * 1099511627776 ≤ (902546593935 : Int) * 2000805536713146631882821622688281250 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1528234162313155314313093313084078206 rfl
  have hBridge19 : (rup (q11EdgeS000G018082P07LogArgument / pow2z q11EdgeS000G018082P07LogK)) = N3.frac (902546593935) 1099511627776 := root129_rup_cert (902546593935 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G018082P07LogUp = N3.frac (902546593935) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (902546593935 : Int) * 1099511627776 = (902546593935 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G018082P07LogArgument / pow2z q11EdgeS000G018082P07LogK)) = q11EdgeS000G018082P07LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G018082P07LogY_exact : logCoordinate q11EdgeS000G018082P07LogDown = q11EdgeS000G018082P07LogY := by
  have hBridge1 : q11EdgeS000G018082P07LogDown = N3.frac (451273296967) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((451273296967 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-98482516921 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS000G018082P07LogDown - (1 : Rat)) = N3.frac (-98482516921) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((451273296967 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1001029110855 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS000G018082P07LogDown + (1 : Rat)) = N3.frac (1001029110855) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1001029110855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1001029110855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-98482516921 : Int) * 549755813888 * (1001029110855 : Int) = (-98482516921 : Int) * 549755813888 * (1001029110855 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G018082P07LogDown - (1 : Rat)) / (q11EdgeS000G018082P07LogDown + (1 : Rat))) = N3.frac (-98482516921) (1001029110855) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G018082P07LogDown = ((q11EdgeS000G018082P07LogDown - (1 : Rat)) / (q11EdgeS000G018082P07LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G018082P07LogDown = N3.frac (-98482516921) (1001029110855) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G018082P07LogY = N3.frac (-98482516921) (1001029110855) := rfl
  have hInt23 : (1001029110855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1001029110855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-98482516921 : Int) * 1001029110855 = (-98482516921 : Int) * 1001029110855 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G018082P07LogDown = q11EdgeS000G018082P07LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G018082P07LogH0 : Rat := ((26016185252005273823048448502411481744605334697055038231161059454074345572210816224913055049889835880442458229182506752244 : Rat) / 25932031707264110401855675683408273483098767893107221227901929316807071770602820734068090880279871907065512669366787109375)
def q11EdgeS000G018082P07LogH1 : Rat := ((8676691082827992408234143635448334133835130610651322856177057205213722373030075559162346242712709 : Rat) / 25878740115156302349050473780764765893297720168265808954138332379066316654990994704899687655859375)
def q11EdgeS000G018082P07LogH2 : Rat := ((5201091459345154626088778609369295793523044075615829949683311304553041824 : Rat) / 25825558039873918717087303217271357039613289284751361945694867701000609375)
def q11EdgeS000G018082P07LogH3 : Rat := ((3709719614390394294306063922344580921583386578589 : Rat) / 25772485256354532645467619552987850763692898799375)
def q11EdgeS000G018082P07LogH4 : Rat := ((411479309030463930704572 : Rat) / 3674217362856890222380425)
def q11EdgeS000G018082P07LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G018082P07LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G018082P07LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G018082P07LogP1 : Rat := ((9698806139095051320241 : Rat) / 1002059280779151878831025)
def q11EdgeS000G018082P07LogP2 : Rat := ((94066840523747855977555966272477557136298081 : Rat) / 1004122802195631142031205956609916263520502550625)
def q11EdgeS000G018082P07LogP3 : Rat := ((912336050357000858225889485523642096151916547084566902782364757521 : Rat) / 1006190572982100729237167657815767157387530751353949166715384455883140625)
def q11EdgeS000G018082P07LogP4 : Rat := ((8848570486120211811479417981883792452402618921937484362364657614767077287913400884282561 : Rat) / 1008262601889206585027940536912912956881729357205161387823571391392194155389259533957130687890625)
def q11EdgeS000G018082P07LogP5 : Rat := ((85820569752997992916108163093357197900540715992605735188935007837045079014063507670764785663569333289142617201 : Rat) / 1010338897685614690981389961691231434406445502328852775113062181174301497555954054574081462868046957418136857248056640625)
def q11EdgeS000G018082P07LogP6 : Rat := ((832357068781012005808285654692365267575183159885986691519923776805442628030994032081605993029171061992367132141158953694893126065441 : Rat) / 1012419469158048173990047540923270553749570628587759966277592394750439051374906835908892691052448649277660978859896505078154675187906113525390625)
theorem q11EdgeS000G018082P07LogH6_exact : hsum (q11EdgeS000G018082P07LogY ^ 2) 6 0 = q11EdgeS000G018082P07LogH6 := by
  have hBridge1 : q11EdgeS000G018082P07LogY = N3.frac (-98482516921) (1001029110855) := rfl
  have hInt2 : (1001029110855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1001029110855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1002059280779151878831025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-98482516921 : Int) * (-98482516921 : Int) * (1002059280779151878831025 : Int) = (9698806139095051320241 : Int) * 1001029110855 * 1001029110855 := rfl
  have hBridge6 : (q11EdgeS000G018082P07LogY * q11EdgeS000G018082P07LogY) = N3.frac (9698806139095051320241) (1002059280779151878831025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G018082P07LogY ^ 2) = (q11EdgeS000G018082P07LogY * q11EdgeS000G018082P07LogY) := pow_two q11EdgeS000G018082P07LogY
  have hBridge8 : (q11EdgeS000G018082P07LogY ^ 2) = N3.frac (9698806139095051320241) (1002059280779151878831025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G018082P07LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G018082P07LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G018082P07LogH5_exact : hsum (q11EdgeS000G018082P07LogY ^ 2) 5 1 = q11EdgeS000G018082P07LogH5 := by
  have hBridge1 : q11EdgeS000G018082P07LogY = N3.frac (-98482516921) (1001029110855) := rfl
  have hInt2 : (1001029110855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1001029110855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1002059280779151878831025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-98482516921 : Int) * (-98482516921 : Int) * (1002059280779151878831025 : Int) = (9698806139095051320241 : Int) * 1001029110855 * 1001029110855 := rfl
  have hBridge6 : (q11EdgeS000G018082P07LogY * q11EdgeS000G018082P07LogY) = N3.frac (9698806139095051320241) (1002059280779151878831025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G018082P07LogY ^ 2) = (q11EdgeS000G018082P07LogY * q11EdgeS000G018082P07LogY) := pow_two q11EdgeS000G018082P07LogY
  have hBridge8 : (q11EdgeS000G018082P07LogY ^ 2) = N3.frac (9698806139095051320241) (1002059280779151878831025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G018082P07LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G018082P07LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1002059280779151878831025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9698806139095051320241 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1002059280779151878831025 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G018082P07LogY ^ 2) * q11EdgeS000G018082P07LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G018082P07LogY ^ 2) * q11EdgeS000G018082P07LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G018082P07LogY ^ 2) * q11EdgeS000G018082P07LogH6)) = q11EdgeS000G018082P07LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G018082P07LogY ^ 2) 5 0 q11EdgeS000G018082P07LogH6 q11EdgeS000G018082P07LogH5 q11EdgeS000G018082P07LogH6_exact hBridge32
theorem q11EdgeS000G018082P07LogH4_exact : hsum (q11EdgeS000G018082P07LogY ^ 2) 4 2 = q11EdgeS000G018082P07LogH4 := by
  have hBridge1 : q11EdgeS000G018082P07LogY = N3.frac (-98482516921) (1001029110855) := rfl
  have hInt2 : (1001029110855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1001029110855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1002059280779151878831025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-98482516921 : Int) * (-98482516921 : Int) * (1002059280779151878831025 : Int) = (9698806139095051320241 : Int) * 1001029110855 * 1001029110855 := rfl
  have hBridge6 : (q11EdgeS000G018082P07LogY * q11EdgeS000G018082P07LogY) = N3.frac (9698806139095051320241) (1002059280779151878831025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G018082P07LogY ^ 2) = (q11EdgeS000G018082P07LogY * q11EdgeS000G018082P07LogY) := pow_two q11EdgeS000G018082P07LogY
  have hBridge8 : (q11EdgeS000G018082P07LogY ^ 2) = N3.frac (9698806139095051320241) (1002059280779151878831025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G018082P07LogH4 = N3.frac (411479309030463930704572) (3674217362856890222380425) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G018082P07LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1002059280779151878831025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (11022652088570670667141275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9698806139095051320241 : Int) * (1 : Int) * (11022652088570670667141275 : Int) = (9698806139095051320241 : Int) * 1002059280779151878831025 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G018082P07LogY ^ 2) * q11EdgeS000G018082P07LogH5) = N3.frac (9698806139095051320241) (11022652088570670667141275) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (11022652088570670667141275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3674217362856890222380425 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 11022652088570670667141275 + (9698806139095051320241 : Int) * 9) * (3674217362856890222380425 : Int) = (411479309030463930704572 : Int) * 9 * 11022652088570670667141275 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G018082P07LogY ^ 2) * q11EdgeS000G018082P07LogH5)) = N3.frac (411479309030463930704572) (3674217362856890222380425) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3674217362856890222380425 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3674217362856890222380425 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (411479309030463930704572 : Int) * 3674217362856890222380425 = (411479309030463930704572 : Int) * 3674217362856890222380425 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G018082P07LogY ^ 2) * q11EdgeS000G018082P07LogH5)) = q11EdgeS000G018082P07LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G018082P07LogY ^ 2) 4 1 q11EdgeS000G018082P07LogH5 q11EdgeS000G018082P07LogH4 q11EdgeS000G018082P07LogH5_exact hBridge32
theorem q11EdgeS000G018082P07LogH3_exact : hsum (q11EdgeS000G018082P07LogY ^ 2) 3 3 = q11EdgeS000G018082P07LogH3 := by
  have hBridge1 : q11EdgeS000G018082P07LogY = N3.frac (-98482516921) (1001029110855) := rfl
  have hInt2 : (1001029110855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1001029110855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1002059280779151878831025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-98482516921 : Int) * (-98482516921 : Int) * (1002059280779151878831025 : Int) = (9698806139095051320241 : Int) * 1001029110855 * 1001029110855 := rfl
  have hBridge6 : (q11EdgeS000G018082P07LogY * q11EdgeS000G018082P07LogY) = N3.frac (9698806139095051320241) (1002059280779151878831025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G018082P07LogY ^ 2) = (q11EdgeS000G018082P07LogY * q11EdgeS000G018082P07LogY) := pow_two q11EdgeS000G018082P07LogY
  have hBridge8 : (q11EdgeS000G018082P07LogY ^ 2) = N3.frac (9698806139095051320241) (1002059280779151878831025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G018082P07LogH3 = N3.frac (3709719614390394294306063922344580921583386578589) (25772485256354532645467619552987850763692898799375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G018082P07LogH4 = N3.frac (411479309030463930704572) (3674217362856890222380425) := rfl
  have hInt19 : (1002059280779151878831025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3674217362856890222380425 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3681783608050647520781088507569692966241842685625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9698806139095051320241 : Int) * (411479309030463930704572 : Int) * (3681783608050647520781088507569692966241842685625 : Int) = (3990858048535253360710773539269707905934841852 : Int) * 1002059280779151878831025 * 3674217362856890222380425 := rfl
  have hBridge23 : ((q11EdgeS000G018082P07LogY ^ 2) * q11EdgeS000G018082P07LogH4) = N3.frac (3990858048535253360710773539269707905934841852) (3681783608050647520781088507569692966241842685625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3681783608050647520781088507569692966241842685625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (25772485256354532645467619552987850763692898799375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3681783608050647520781088507569692966241842685625 + (3990858048535253360710773539269707905934841852 : Int) * 7) * (25772485256354532645467619552987850763692898799375 : Int) = (3709719614390394294306063922344580921583386578589 : Int) * 7 * 3681783608050647520781088507569692966241842685625 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G018082P07LogY ^ 2) * q11EdgeS000G018082P07LogH4)) = N3.frac (3709719614390394294306063922344580921583386578589) (25772485256354532645467619552987850763692898799375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (25772485256354532645467619552987850763692898799375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (25772485256354532645467619552987850763692898799375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3709719614390394294306063922344580921583386578589 : Int) * 25772485256354532645467619552987850763692898799375 = (3709719614390394294306063922344580921583386578589 : Int) * 25772485256354532645467619552987850763692898799375 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G018082P07LogY ^ 2) * q11EdgeS000G018082P07LogH4)) = q11EdgeS000G018082P07LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G018082P07LogY ^ 2) 3 2 q11EdgeS000G018082P07LogH4 q11EdgeS000G018082P07LogH3 q11EdgeS000G018082P07LogH4_exact hBridge32
theorem q11EdgeS000G018082P07LogH2_exact : hsum (q11EdgeS000G018082P07LogY ^ 2) 2 4 = q11EdgeS000G018082P07LogH2 := by
  have hBridge1 : q11EdgeS000G018082P07LogY = N3.frac (-98482516921) (1001029110855) := rfl
  have hInt2 : (1001029110855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1001029110855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1002059280779151878831025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-98482516921 : Int) * (-98482516921 : Int) * (1002059280779151878831025 : Int) = (9698806139095051320241 : Int) * 1001029110855 * 1001029110855 := rfl
  have hBridge6 : (q11EdgeS000G018082P07LogY * q11EdgeS000G018082P07LogY) = N3.frac (9698806139095051320241) (1002059280779151878831025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G018082P07LogY ^ 2) = (q11EdgeS000G018082P07LogY * q11EdgeS000G018082P07LogY) := pow_two q11EdgeS000G018082P07LogY
  have hBridge8 : (q11EdgeS000G018082P07LogY ^ 2) = N3.frac (9698806139095051320241) (1002059280779151878831025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G018082P07LogH2 = N3.frac (5201091459345154626088778609369295793523044075615829949683311304553041824) (25825558039873918717087303217271357039613289284751361945694867701000609375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G018082P07LogH3 = N3.frac (3709719614390394294306063922344580921583386578589) (25772485256354532645467619552987850763692898799375) := rfl
  have hInt19 : (1002059280779151878831025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (25772485256354532645467619552987850763692898799375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (25825558039873918717087303217271357039613289284751361945694867701000609375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9698806139095051320241 : Int) * (3709719614390394294306063922344580921583386578589 : Int) * (25825558039873918717087303217271357039613289284751361945694867701000609375 : Int) = (35979851370370882671317965915024385600386218665557560544337764352919949 : Int) * 1002059280779151878831025 * 25772485256354532645467619552987850763692898799375 := rfl
  have hBridge23 : ((q11EdgeS000G018082P07LogY ^ 2) * q11EdgeS000G018082P07LogH3) = N3.frac (35979851370370882671317965915024385600386218665557560544337764352919949) (25825558039873918717087303217271357039613289284751361945694867701000609375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (25825558039873918717087303217271357039613289284751361945694867701000609375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (25825558039873918717087303217271357039613289284751361945694867701000609375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 25825558039873918717087303217271357039613289284751361945694867701000609375 + (35979851370370882671317965915024385600386218665557560544337764352919949 : Int) * 5) * (25825558039873918717087303217271357039613289284751361945694867701000609375 : Int) = (5201091459345154626088778609369295793523044075615829949683311304553041824 : Int) * 5 * 25825558039873918717087303217271357039613289284751361945694867701000609375 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G018082P07LogY ^ 2) * q11EdgeS000G018082P07LogH3)) = N3.frac (5201091459345154626088778609369295793523044075615829949683311304553041824) (25825558039873918717087303217271357039613289284751361945694867701000609375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (25825558039873918717087303217271357039613289284751361945694867701000609375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (25825558039873918717087303217271357039613289284751361945694867701000609375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5201091459345154626088778609369295793523044075615829949683311304553041824 : Int) * 25825558039873918717087303217271357039613289284751361945694867701000609375 = (5201091459345154626088778609369295793523044075615829949683311304553041824 : Int) * 25825558039873918717087303217271357039613289284751361945694867701000609375 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G018082P07LogY ^ 2) * q11EdgeS000G018082P07LogH3)) = q11EdgeS000G018082P07LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G018082P07LogY ^ 2) 2 3 q11EdgeS000G018082P07LogH3 q11EdgeS000G018082P07LogH2 q11EdgeS000G018082P07LogH3_exact hBridge32
theorem q11EdgeS000G018082P07LogH1_exact : hsum (q11EdgeS000G018082P07LogY ^ 2) 1 5 = q11EdgeS000G018082P07LogH1 := by
  have hBridge1 : q11EdgeS000G018082P07LogY = N3.frac (-98482516921) (1001029110855) := rfl
  have hInt2 : (1001029110855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1001029110855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1002059280779151878831025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-98482516921 : Int) * (-98482516921 : Int) * (1002059280779151878831025 : Int) = (9698806139095051320241 : Int) * 1001029110855 * 1001029110855 := rfl
  have hBridge6 : (q11EdgeS000G018082P07LogY * q11EdgeS000G018082P07LogY) = N3.frac (9698806139095051320241) (1002059280779151878831025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G018082P07LogY ^ 2) = (q11EdgeS000G018082P07LogY * q11EdgeS000G018082P07LogY) := pow_two q11EdgeS000G018082P07LogY
  have hBridge8 : (q11EdgeS000G018082P07LogY ^ 2) = N3.frac (9698806139095051320241) (1002059280779151878831025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G018082P07LogH1 = N3.frac (8676691082827992408234143635448334133835130610651322856177057205213722373030075559162346242712709) (25878740115156302349050473780764765893297720168265808954138332379066316654990994704899687655859375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G018082P07LogH2 = N3.frac (5201091459345154626088778609369295793523044075615829949683311304553041824) (25825558039873918717087303217271357039613289284751361945694867701000609375) := rfl
  have hInt19 : (1002059280779151878831025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (25825558039873918717087303217271357039613289284751361945694867701000609375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (25878740115156302349050473780764765893297720168265808954138332379066316654990994704899687655859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9698806139095051320241 : Int) * (5201091459345154626088778609369295793523044075615829949683311304553041824 : Int) * (25878740115156302349050473780764765893297720168265808954138332379066316654990994704899687655859375 : Int) = (50444377775891625217319041860078836069223887896053204797613078858283488033077324195783690759584 : Int) * 1002059280779151878831025 * 25825558039873918717087303217271357039613289284751361945694867701000609375 := rfl
  have hBridge23 : ((q11EdgeS000G018082P07LogY ^ 2) * q11EdgeS000G018082P07LogH2) = N3.frac (50444377775891625217319041860078836069223887896053204797613078858283488033077324195783690759584) (25878740115156302349050473780764765893297720168265808954138332379066316654990994704899687655859375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (25878740115156302349050473780764765893297720168265808954138332379066316654990994704899687655859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (25878740115156302349050473780764765893297720168265808954138332379066316654990994704899687655859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 25878740115156302349050473780764765893297720168265808954138332379066316654990994704899687655859375 + (50444377775891625217319041860078836069223887896053204797613078858283488033077324195783690759584 : Int) * 3) * (25878740115156302349050473780764765893297720168265808954138332379066316654990994704899687655859375 : Int) = (8676691082827992408234143635448334133835130610651322856177057205213722373030075559162346242712709 : Int) * 3 * 25878740115156302349050473780764765893297720168265808954138332379066316654990994704899687655859375 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G018082P07LogY ^ 2) * q11EdgeS000G018082P07LogH2)) = N3.frac (8676691082827992408234143635448334133835130610651322856177057205213722373030075559162346242712709) (25878740115156302349050473780764765893297720168265808954138332379066316654990994704899687655859375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (25878740115156302349050473780764765893297720168265808954138332379066316654990994704899687655859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (25878740115156302349050473780764765893297720168265808954138332379066316654990994704899687655859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8676691082827992408234143635448334133835130610651322856177057205213722373030075559162346242712709 : Int) * 25878740115156302349050473780764765893297720168265808954138332379066316654990994704899687655859375 = (8676691082827992408234143635448334133835130610651322856177057205213722373030075559162346242712709 : Int) * 25878740115156302349050473780764765893297720168265808954138332379066316654990994704899687655859375 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G018082P07LogY ^ 2) * q11EdgeS000G018082P07LogH2)) = q11EdgeS000G018082P07LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G018082P07LogY ^ 2) 1 4 q11EdgeS000G018082P07LogH2 q11EdgeS000G018082P07LogH1 q11EdgeS000G018082P07LogH2_exact hBridge32
theorem q11EdgeS000G018082P07LogH0_exact : hsum (q11EdgeS000G018082P07LogY ^ 2) 0 6 = q11EdgeS000G018082P07LogH0 := by
  have hBridge1 : q11EdgeS000G018082P07LogY = N3.frac (-98482516921) (1001029110855) := rfl
  have hInt2 : (1001029110855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1001029110855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1002059280779151878831025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-98482516921 : Int) * (-98482516921 : Int) * (1002059280779151878831025 : Int) = (9698806139095051320241 : Int) * 1001029110855 * 1001029110855 := rfl
  have hBridge6 : (q11EdgeS000G018082P07LogY * q11EdgeS000G018082P07LogY) = N3.frac (9698806139095051320241) (1002059280779151878831025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G018082P07LogY ^ 2) = (q11EdgeS000G018082P07LogY * q11EdgeS000G018082P07LogY) := pow_two q11EdgeS000G018082P07LogY
  have hBridge8 : (q11EdgeS000G018082P07LogY ^ 2) = N3.frac (9698806139095051320241) (1002059280779151878831025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G018082P07LogH0 = N3.frac (26016185252005273823048448502411481744605334697055038231161059454074345572210816224913055049889835880442458229182506752244) (25932031707264110401855675683408273483098767893107221227901929316807071770602820734068090880279871907065512669366787109375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G018082P07LogH1 = N3.frac (8676691082827992408234143635448334133835130610651322856177057205213722373030075559162346242712709) (25878740115156302349050473780764765893297720168265808954138332379066316654990994704899687655859375) := rfl
  have hInt19 : (1002059280779151878831025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (25878740115156302349050473780764765893297720168265808954138332379066316654990994704899687655859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (25932031707264110401855675683408273483098767893107221227901929316807071770602820734068090880279871907065512669366787109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9698806139095051320241 : Int) * (8676691082827992408234143635448334133835130610651322856177057205213722373030075559162346242712709 : Int) * (25932031707264110401855675683408273483098767893107221227901929316807071770602820734068090880279871907065512669366787109375 : Int) = (84153544741163421192772819003208261506566803947817003259130137267273801607995490844964169609963973376945559815719642869 : Int) * 1002059280779151878831025 * 25878740115156302349050473780764765893297720168265808954138332379066316654990994704899687655859375 := rfl
  have hBridge23 : ((q11EdgeS000G018082P07LogY ^ 2) * q11EdgeS000G018082P07LogH1) = N3.frac (84153544741163421192772819003208261506566803947817003259130137267273801607995490844964169609963973376945559815719642869) (25932031707264110401855675683408273483098767893107221227901929316807071770602820734068090880279871907065512669366787109375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (25932031707264110401855675683408273483098767893107221227901929316807071770602820734068090880279871907065512669366787109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (25932031707264110401855675683408273483098767893107221227901929316807071770602820734068090880279871907065512669366787109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 25932031707264110401855675683408273483098767893107221227901929316807071770602820734068090880279871907065512669366787109375 + (84153544741163421192772819003208261506566803947817003259130137267273801607995490844964169609963973376945559815719642869 : Int) * 1) * (25932031707264110401855675683408273483098767893107221227901929316807071770602820734068090880279871907065512669366787109375 : Int) = (26016185252005273823048448502411481744605334697055038231161059454074345572210816224913055049889835880442458229182506752244 : Int) * 1 * 25932031707264110401855675683408273483098767893107221227901929316807071770602820734068090880279871907065512669366787109375 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G018082P07LogY ^ 2) * q11EdgeS000G018082P07LogH1)) = N3.frac (26016185252005273823048448502411481744605334697055038231161059454074345572210816224913055049889835880442458229182506752244) (25932031707264110401855675683408273483098767893107221227901929316807071770602820734068090880279871907065512669366787109375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (25932031707264110401855675683408273483098767893107221227901929316807071770602820734068090880279871907065512669366787109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (25932031707264110401855675683408273483098767893107221227901929316807071770602820734068090880279871907065512669366787109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (26016185252005273823048448502411481744605334697055038231161059454074345572210816224913055049889835880442458229182506752244 : Int) * 25932031707264110401855675683408273483098767893107221227901929316807071770602820734068090880279871907065512669366787109375 = (26016185252005273823048448502411481744605334697055038231161059454074345572210816224913055049889835880442458229182506752244 : Int) * 25932031707264110401855675683408273483098767893107221227901929316807071770602820734068090880279871907065512669366787109375 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G018082P07LogY ^ 2) * q11EdgeS000G018082P07LogH1)) = q11EdgeS000G018082P07LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G018082P07LogY ^ 2) 0 5 q11EdgeS000G018082P07LogH1 q11EdgeS000G018082P07LogH0 q11EdgeS000G018082P07LogH1_exact hBridge32
theorem q11EdgeS000G018082P07LogP0_exact : (q11EdgeS000G018082P07LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G018082P07LogP0 := by
  have hBridge1 : q11EdgeS000G018082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G018082P07LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G018082P07LogP1_exact : (q11EdgeS000G018082P07LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G018082P07LogP1 := by
  have hBridge1 : q11EdgeS000G018082P07LogP1 = N3.frac (9698806139095051320241) (1002059280779151878831025) := rfl
  have hBridge2 : q11EdgeS000G018082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G018082P07LogY = N3.frac (-98482516921) (1001029110855) := rfl
  have hInt4 : (1001029110855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1001029110855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1002059280779151878831025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-98482516921 : Int) * (-98482516921 : Int) * (1002059280779151878831025 : Int) = (9698806139095051320241 : Int) * 1001029110855 * 1001029110855 := rfl
  have hBridge8 : (q11EdgeS000G018082P07LogY * q11EdgeS000G018082P07LogY) = N3.frac (9698806139095051320241) (1002059280779151878831025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G018082P07LogY ^ 2) = (q11EdgeS000G018082P07LogY * q11EdgeS000G018082P07LogY) := pow_two q11EdgeS000G018082P07LogY
  have hBridge10 : (q11EdgeS000G018082P07LogY ^ 2) = N3.frac (9698806139095051320241) (1002059280779151878831025) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1002059280779151878831025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1002059280779151878831025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (9698806139095051320241 : Int) * (1002059280779151878831025 : Int) = (9698806139095051320241 : Int) * 1 * 1002059280779151878831025 := rfl
  have hBridge15 : (q11EdgeS000G018082P07LogP0 * (q11EdgeS000G018082P07LogY ^ 2)) = N3.frac (9698806139095051320241) (1002059280779151878831025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1002059280779151878831025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1002059280779151878831025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (9698806139095051320241 : Int) * 1002059280779151878831025 = (9698806139095051320241 : Int) * 1002059280779151878831025 := rfl
  have hBridge19 : (q11EdgeS000G018082P07LogP0 * (q11EdgeS000G018082P07LogY ^ 2)) = q11EdgeS000G018082P07LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G018082P07LogY ^ 2) 0 q11EdgeS000G018082P07LogP0 q11EdgeS000G018082P07LogP1 q11EdgeS000G018082P07LogP0_exact hBridge19
theorem q11EdgeS000G018082P07LogP2_exact : (q11EdgeS000G018082P07LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G018082P07LogP2 := by
  have hBridge1 : q11EdgeS000G018082P07LogP2 = N3.frac (94066840523747855977555966272477557136298081) (1004122802195631142031205956609916263520502550625) := rfl
  have hBridge2 : q11EdgeS000G018082P07LogP1 = N3.frac (9698806139095051320241) (1002059280779151878831025) := rfl
  have hBridge3 : q11EdgeS000G018082P07LogY = N3.frac (-98482516921) (1001029110855) := rfl
  have hInt4 : (1001029110855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1001029110855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1002059280779151878831025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-98482516921 : Int) * (-98482516921 : Int) * (1002059280779151878831025 : Int) = (9698806139095051320241 : Int) * 1001029110855 * 1001029110855 := rfl
  have hBridge8 : (q11EdgeS000G018082P07LogY * q11EdgeS000G018082P07LogY) = N3.frac (9698806139095051320241) (1002059280779151878831025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G018082P07LogY ^ 2) = (q11EdgeS000G018082P07LogY * q11EdgeS000G018082P07LogY) := pow_two q11EdgeS000G018082P07LogY
  have hBridge10 : (q11EdgeS000G018082P07LogY ^ 2) = N3.frac (9698806139095051320241) (1002059280779151878831025) := hBridge9.trans hBridge8
  have hInt11 : (1002059280779151878831025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1002059280779151878831025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1004122802195631142031205956609916263520502550625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9698806139095051320241 : Int) * (9698806139095051320241 : Int) * (1004122802195631142031205956609916263520502550625 : Int) = (94066840523747855977555966272477557136298081 : Int) * 1002059280779151878831025 * 1002059280779151878831025 := rfl
  have hBridge15 : (q11EdgeS000G018082P07LogP1 * (q11EdgeS000G018082P07LogY ^ 2)) = N3.frac (94066840523747855977555966272477557136298081) (1004122802195631142031205956609916263520502550625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1004122802195631142031205956609916263520502550625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1004122802195631142031205956609916263520502550625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (94066840523747855977555966272477557136298081 : Int) * 1004122802195631142031205956609916263520502550625 = (94066840523747855977555966272477557136298081 : Int) * 1004122802195631142031205956609916263520502550625 := rfl
  have hBridge19 : (q11EdgeS000G018082P07LogP1 * (q11EdgeS000G018082P07LogY ^ 2)) = q11EdgeS000G018082P07LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G018082P07LogY ^ 2) 1 q11EdgeS000G018082P07LogP1 q11EdgeS000G018082P07LogP2 q11EdgeS000G018082P07LogP1_exact hBridge19
theorem q11EdgeS000G018082P07LogP3_exact : (q11EdgeS000G018082P07LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G018082P07LogP3 := by
  have hBridge1 : q11EdgeS000G018082P07LogP3 = N3.frac (912336050357000858225889485523642096151916547084566902782364757521) (1006190572982100729237167657815767157387530751353949166715384455883140625) := rfl
  have hBridge2 : q11EdgeS000G018082P07LogP2 = N3.frac (94066840523747855977555966272477557136298081) (1004122802195631142031205956609916263520502550625) := rfl
  have hBridge3 : q11EdgeS000G018082P07LogY = N3.frac (-98482516921) (1001029110855) := rfl
  have hInt4 : (1001029110855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1001029110855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1002059280779151878831025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-98482516921 : Int) * (-98482516921 : Int) * (1002059280779151878831025 : Int) = (9698806139095051320241 : Int) * 1001029110855 * 1001029110855 := rfl
  have hBridge8 : (q11EdgeS000G018082P07LogY * q11EdgeS000G018082P07LogY) = N3.frac (9698806139095051320241) (1002059280779151878831025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G018082P07LogY ^ 2) = (q11EdgeS000G018082P07LogY * q11EdgeS000G018082P07LogY) := pow_two q11EdgeS000G018082P07LogY
  have hBridge10 : (q11EdgeS000G018082P07LogY ^ 2) = N3.frac (9698806139095051320241) (1002059280779151878831025) := hBridge9.trans hBridge8
  have hInt11 : (1004122802195631142031205956609916263520502550625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1002059280779151878831025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1006190572982100729237167657815767157387530751353949166715384455883140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (94066840523747855977555966272477557136298081 : Int) * (9698806139095051320241 : Int) * (1006190572982100729237167657815767157387530751353949166715384455883140625 : Int) = (912336050357000858225889485523642096151916547084566902782364757521 : Int) * 1004122802195631142031205956609916263520502550625 * 1002059280779151878831025 := rfl
  have hBridge15 : (q11EdgeS000G018082P07LogP2 * (q11EdgeS000G018082P07LogY ^ 2)) = N3.frac (912336050357000858225889485523642096151916547084566902782364757521) (1006190572982100729237167657815767157387530751353949166715384455883140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1006190572982100729237167657815767157387530751353949166715384455883140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1006190572982100729237167657815767157387530751353949166715384455883140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (912336050357000858225889485523642096151916547084566902782364757521 : Int) * 1006190572982100729237167657815767157387530751353949166715384455883140625 = (912336050357000858225889485523642096151916547084566902782364757521 : Int) * 1006190572982100729237167657815767157387530751353949166715384455883140625 := rfl
  have hBridge19 : (q11EdgeS000G018082P07LogP2 * (q11EdgeS000G018082P07LogY ^ 2)) = q11EdgeS000G018082P07LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G018082P07LogY ^ 2) 2 q11EdgeS000G018082P07LogP2 q11EdgeS000G018082P07LogP3 q11EdgeS000G018082P07LogP2_exact hBridge19
theorem q11EdgeS000G018082P07LogP4_exact : (q11EdgeS000G018082P07LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G018082P07LogP4 := by
  have hBridge1 : q11EdgeS000G018082P07LogP4 = N3.frac (8848570486120211811479417981883792452402618921937484362364657614767077287913400884282561) (1008262601889206585027940536912912956881729357205161387823571391392194155389259533957130687890625) := rfl
  have hBridge2 : q11EdgeS000G018082P07LogP3 = N3.frac (912336050357000858225889485523642096151916547084566902782364757521) (1006190572982100729237167657815767157387530751353949166715384455883140625) := rfl
  have hBridge3 : q11EdgeS000G018082P07LogY = N3.frac (-98482516921) (1001029110855) := rfl
  have hInt4 : (1001029110855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1001029110855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1002059280779151878831025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-98482516921 : Int) * (-98482516921 : Int) * (1002059280779151878831025 : Int) = (9698806139095051320241 : Int) * 1001029110855 * 1001029110855 := rfl
  have hBridge8 : (q11EdgeS000G018082P07LogY * q11EdgeS000G018082P07LogY) = N3.frac (9698806139095051320241) (1002059280779151878831025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G018082P07LogY ^ 2) = (q11EdgeS000G018082P07LogY * q11EdgeS000G018082P07LogY) := pow_two q11EdgeS000G018082P07LogY
  have hBridge10 : (q11EdgeS000G018082P07LogY ^ 2) = N3.frac (9698806139095051320241) (1002059280779151878831025) := hBridge9.trans hBridge8
  have hInt11 : (1006190572982100729237167657815767157387530751353949166715384455883140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1002059280779151878831025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1008262601889206585027940536912912956881729357205161387823571391392194155389259533957130687890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (912336050357000858225889485523642096151916547084566902782364757521 : Int) * (9698806139095051320241 : Int) * (1008262601889206585027940536912912956881729357205161387823571391392194155389259533957130687890625 : Int) = (8848570486120211811479417981883792452402618921937484362364657614767077287913400884282561 : Int) * 1006190572982100729237167657815767157387530751353949166715384455883140625 * 1002059280779151878831025 := rfl
  have hBridge15 : (q11EdgeS000G018082P07LogP3 * (q11EdgeS000G018082P07LogY ^ 2)) = N3.frac (8848570486120211811479417981883792452402618921937484362364657614767077287913400884282561) (1008262601889206585027940536912912956881729357205161387823571391392194155389259533957130687890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1008262601889206585027940536912912956881729357205161387823571391392194155389259533957130687890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1008262601889206585027940536912912956881729357205161387823571391392194155389259533957130687890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8848570486120211811479417981883792452402618921937484362364657614767077287913400884282561 : Int) * 1008262601889206585027940536912912956881729357205161387823571391392194155389259533957130687890625 = (8848570486120211811479417981883792452402618921937484362364657614767077287913400884282561 : Int) * 1008262601889206585027940536912912956881729357205161387823571391392194155389259533957130687890625 := rfl
  have hBridge19 : (q11EdgeS000G018082P07LogP3 * (q11EdgeS000G018082P07LogY ^ 2)) = q11EdgeS000G018082P07LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G018082P07LogY ^ 2) 3 q11EdgeS000G018082P07LogP3 q11EdgeS000G018082P07LogP4 q11EdgeS000G018082P07LogP3_exact hBridge19
theorem q11EdgeS000G018082P07LogP5_exact : (q11EdgeS000G018082P07LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G018082P07LogP5 := by
  have hBridge1 : q11EdgeS000G018082P07LogP5 = N3.frac (85820569752997992916108163093357197900540715992605735188935007837045079014063507670764785663569333289142617201) (1010338897685614690981389961691231434406445502328852775113062181174301497555954054574081462868046957418136857248056640625) := rfl
  have hBridge2 : q11EdgeS000G018082P07LogP4 = N3.frac (8848570486120211811479417981883792452402618921937484362364657614767077287913400884282561) (1008262601889206585027940536912912956881729357205161387823571391392194155389259533957130687890625) := rfl
  have hBridge3 : q11EdgeS000G018082P07LogY = N3.frac (-98482516921) (1001029110855) := rfl
  have hInt4 : (1001029110855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1001029110855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1002059280779151878831025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-98482516921 : Int) * (-98482516921 : Int) * (1002059280779151878831025 : Int) = (9698806139095051320241 : Int) * 1001029110855 * 1001029110855 := rfl
  have hBridge8 : (q11EdgeS000G018082P07LogY * q11EdgeS000G018082P07LogY) = N3.frac (9698806139095051320241) (1002059280779151878831025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G018082P07LogY ^ 2) = (q11EdgeS000G018082P07LogY * q11EdgeS000G018082P07LogY) := pow_two q11EdgeS000G018082P07LogY
  have hBridge10 : (q11EdgeS000G018082P07LogY ^ 2) = N3.frac (9698806139095051320241) (1002059280779151878831025) := hBridge9.trans hBridge8
  have hInt11 : (1008262601889206585027940536912912956881729357205161387823571391392194155389259533957130687890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1002059280779151878831025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1010338897685614690981389961691231434406445502328852775113062181174301497555954054574081462868046957418136857248056640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8848570486120211811479417981883792452402618921937484362364657614767077287913400884282561 : Int) * (9698806139095051320241 : Int) * (1010338897685614690981389961691231434406445502328852775113062181174301497555954054574081462868046957418136857248056640625 : Int) = (85820569752997992916108163093357197900540715992605735188935007837045079014063507670764785663569333289142617201 : Int) * 1008262601889206585027940536912912956881729357205161387823571391392194155389259533957130687890625 * 1002059280779151878831025 := rfl
  have hBridge15 : (q11EdgeS000G018082P07LogP4 * (q11EdgeS000G018082P07LogY ^ 2)) = N3.frac (85820569752997992916108163093357197900540715992605735188935007837045079014063507670764785663569333289142617201) (1010338897685614690981389961691231434406445502328852775113062181174301497555954054574081462868046957418136857248056640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1010338897685614690981389961691231434406445502328852775113062181174301497555954054574081462868046957418136857248056640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1010338897685614690981389961691231434406445502328852775113062181174301497555954054574081462868046957418136857248056640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (85820569752997992916108163093357197900540715992605735188935007837045079014063507670764785663569333289142617201 : Int) * 1010338897685614690981389961691231434406445502328852775113062181174301497555954054574081462868046957418136857248056640625 = (85820569752997992916108163093357197900540715992605735188935007837045079014063507670764785663569333289142617201 : Int) * 1010338897685614690981389961691231434406445502328852775113062181174301497555954054574081462868046957418136857248056640625 := rfl
  have hBridge19 : (q11EdgeS000G018082P07LogP4 * (q11EdgeS000G018082P07LogY ^ 2)) = q11EdgeS000G018082P07LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G018082P07LogY ^ 2) 4 q11EdgeS000G018082P07LogP4 q11EdgeS000G018082P07LogP5 q11EdgeS000G018082P07LogP4_exact hBridge19
theorem q11EdgeS000G018082P07LogP6_exact : (q11EdgeS000G018082P07LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G018082P07LogP6 := by
  have hBridge1 : q11EdgeS000G018082P07LogP6 = N3.frac (832357068781012005808285654692365267575183159885986691519923776805442628030994032081605993029171061992367132141158953694893126065441) (1012419469158048173990047540923270553749570628587759966277592394750439051374906835908892691052448649277660978859896505078154675187906113525390625) := rfl
  have hBridge2 : q11EdgeS000G018082P07LogP5 = N3.frac (85820569752997992916108163093357197900540715992605735188935007837045079014063507670764785663569333289142617201) (1010338897685614690981389961691231434406445502328852775113062181174301497555954054574081462868046957418136857248056640625) := rfl
  have hBridge3 : q11EdgeS000G018082P07LogY = N3.frac (-98482516921) (1001029110855) := rfl
  have hInt4 : (1001029110855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1001029110855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1002059280779151878831025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-98482516921 : Int) * (-98482516921 : Int) * (1002059280779151878831025 : Int) = (9698806139095051320241 : Int) * 1001029110855 * 1001029110855 := rfl
  have hBridge8 : (q11EdgeS000G018082P07LogY * q11EdgeS000G018082P07LogY) = N3.frac (9698806139095051320241) (1002059280779151878831025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G018082P07LogY ^ 2) = (q11EdgeS000G018082P07LogY * q11EdgeS000G018082P07LogY) := pow_two q11EdgeS000G018082P07LogY
  have hBridge10 : (q11EdgeS000G018082P07LogY ^ 2) = N3.frac (9698806139095051320241) (1002059280779151878831025) := hBridge9.trans hBridge8
  have hInt11 : (1010338897685614690981389961691231434406445502328852775113062181174301497555954054574081462868046957418136857248056640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1002059280779151878831025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1012419469158048173990047540923270553749570628587759966277592394750439051374906835908892691052448649277660978859896505078154675187906113525390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (85820569752997992916108163093357197900540715992605735188935007837045079014063507670764785663569333289142617201 : Int) * (9698806139095051320241 : Int) * (1012419469158048173990047540923270553749570628587759966277592394750439051374906835908892691052448649277660978859896505078154675187906113525390625 : Int) = (832357068781012005808285654692365267575183159885986691519923776805442628030994032081605993029171061992367132141158953694893126065441 : Int) * 1010338897685614690981389961691231434406445502328852775113062181174301497555954054574081462868046957418136857248056640625 * 1002059280779151878831025 := rfl
  have hBridge15 : (q11EdgeS000G018082P07LogP5 * (q11EdgeS000G018082P07LogY ^ 2)) = N3.frac (832357068781012005808285654692365267575183159885986691519923776805442628030994032081605993029171061992367132141158953694893126065441) (1012419469158048173990047540923270553749570628587759966277592394750439051374906835908892691052448649277660978859896505078154675187906113525390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1012419469158048173990047540923270553749570628587759966277592394750439051374906835908892691052448649277660978859896505078154675187906113525390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1012419469158048173990047540923270553749570628587759966277592394750439051374906835908892691052448649277660978859896505078154675187906113525390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (832357068781012005808285654692365267575183159885986691519923776805442628030994032081605993029171061992367132141158953694893126065441 : Int) * 1012419469158048173990047540923270553749570628587759966277592394750439051374906835908892691052448649277660978859896505078154675187906113525390625 = (832357068781012005808285654692365267575183159885986691519923776805442628030994032081605993029171061992367132141158953694893126065441 : Int) * 1012419469158048173990047540923270553749570628587759966277592394750439051374906835908892691052448649277660978859896505078154675187906113525390625 := rfl
  have hBridge19 : (q11EdgeS000G018082P07LogP5 * (q11EdgeS000G018082P07LogY ^ 2)) = q11EdgeS000G018082P07LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G018082P07LogY ^ 2) 5 q11EdgeS000G018082P07LogP5 q11EdgeS000G018082P07LogP6 q11EdgeS000G018082P07LogP5_exact hBridge19
def q11EdgeS000G018082P07LogPositive : QI := ⟨((136269653535 : Rat) / 274877906944), ((545078614143 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G018082P07LogPositive_exact : logPos q11EdgeS000G018082P07LogArgument q11EdgeS000G018082P07LogK = q11EdgeS000G018082P07LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G018082P07LogArgument q11EdgeS000G018082P07LogK q11EdgeS000G018082P07LogDown q11EdgeS000G018082P07LogUp q11EdgeS000G018082P07LogY q11EdgeS000G018082P07LogH0 q11EdgeS000G018082P07LogP6 q11EdgeS000G018082P07LogPositive
    q11EdgeS000G018082P07LogDown_exact q11EdgeS000G018082P07LogUp_exact q11EdgeS000G018082P07LogY_exact q11EdgeS000G018082P07LogH0_exact q11EdgeS000G018082P07LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G018082P07LogDown = N3.frac (451273296967) (549755813888) := rfl
  have hBridge5 : q11EdgeS000G018082P07LogUp = N3.frac (902546593935) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G018082P07LogY = N3.frac (-98482516921) (1001029110855) := rfl
  have hBridge7 : q11EdgeS000G018082P07LogH0 = N3.frac (26016185252005273823048448502411481744605334697055038231161059454074345572210816224913055049889835880442458229182506752244) (25932031707264110401855675683408273483098767893107221227901929316807071770602820734068090880279871907065512669366787109375) := rfl
  have hBridge8 : q11EdgeS000G018082P07LogP6 = N3.frac (832357068781012005808285654692365267575183159885986691519923776805442628030994032081605993029171061992367132141158953694893126065441) (1012419469158048173990047540923270553749570628587759966277592394750439051374906835908892691052448649277660978859896505078154675187906113525390625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (451273296967 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 451273296966 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G018082P07LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1001029110855 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1001029110854 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-98482516921 : Int) * 1 < (0 : Int) * 1001029110855 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 98482516920 rfl
  have hBridge16 : q11EdgeS000G018082P07LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G018082P07LogY) = N3.frac (98482516921) (1001029110855) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-98482516921) (1001029110855))
  have hInt18 : (1001029110855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25932031707264110401855675683408273483098767893107221227901929316807071770602820734068090880279871907065512669366787109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (25958718642586260080222143771397428480737033494183143348946449621142440662102712166779139420913894428683083339650972495965731884765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-98482516921 : Int) * (26016185252005273823048448502411481744605334697055038231161059454074345572210816224913055049889835880442458229182506752244 : Int) * (25958718642586260080222143771397428480737033494183143348946449621142440662102712166779139420913894428683083339650972495965731884765625 : Int) = (-2562139404300480028459607189441535860217777474769591211468620947162163760207253136249221285704580261281587325522301917225066484720724 : Int) * 1001029110855 * 25932031707264110401855675683408273483098767893107221227901929316807071770602820734068090880279871907065512669366787109375 := rfl
  have hBridge22 : (q11EdgeS000G018082P07LogY * q11EdgeS000G018082P07LogH0) = N3.frac (-2562139404300480028459607189441535860217777474769591211468620947162163760207253136249221285704580261281587325522301917225066484720724) (25958718642586260080222143771397428480737033494183143348946449621142440662102712166779139420913894428683083339650972495965731884765625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25958718642586260080222143771397428480737033494183143348946449621142440662102712166779139420913894428683083339650972495965731884765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (25958718642586260080222143771397428480737033494183143348946449621142440662102712166779139420913894428683083339650972495965731884765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-2562139404300480028459607189441535860217777474769591211468620947162163760207253136249221285704580261281587325522301917225066484720724 : Int) * (25958718642586260080222143771397428480737033494183143348946449621142440662102712166779139420913894428683083339650972495965731884765625 : Int) = (-5124278808600960056919214378883071720435554949539182422937241894324327520414506272498442571409160522563174651044603834450132969441448 : Int) * 1 * 25958718642586260080222143771397428480737033494183143348946449621142440662102712166779139420913894428683083339650972495965731884765625 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G018082P07LogY * q11EdgeS000G018082P07LogH0)) = N3.frac (-5124278808600960056919214378883071720435554949539182422937241894324327520414506272498442571409160522563174651044603834450132969441448) (25958718642586260080222143771397428480737033494183143348946449621142440662102712166779139420913894428683083339650972495965731884765625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1001029110855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1012419469158048173990047540923270553749570628587759966277592394750439051374906835908892691052448649277660978859896505078154675187906113525390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1013461361023572059076513627509600748198536172673228803379023099027142173218692655208340236311840885556962707682251150095707166787510986871540466810302734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (98482516921 : Int) * (832357068781012005808285654692365267575183159885986691519923776805442628030994032081605993029171061992367132141158953694893126065441 : Int) * (1013461361023572059076513627509600748198536172673228803379023099027142173218692655208340236311840885556962707682251150095707166787510986871540466810302734375 : Int) = (81972619110539975705518642270242425513485668183145932778391700557872230939957078676926779061350347159266836063935929617807967759026379435827161 : Int) * 1001029110855 * 1012419469158048173990047540923270553749570628587759966277592394750439051374906835908892691052448649277660978859896505078154675187906113525390625 := rfl
  have hBridge32 : ((-q11EdgeS000G018082P07LogY) * q11EdgeS000G018082P07LogP6) = N3.frac (81972619110539975705518642270242425513485668183145932778391700557872230939957078676926779061350347159266836063935929617807967759026379435827161) (1013461361023572059076513627509600748198536172673228803379023099027142173218692655208340236311840885556962707682251150095707166787510986871540466810302734375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1001029110855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1001029110855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (1002059280779151878831025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-98482516921 : Int) * (-98482516921 : Int) * (1002059280779151878831025 : Int) = (9698806139095051320241 : Int) * 1001029110855 * 1001029110855 := rfl
  have hBridge37 : (q11EdgeS000G018082P07LogY * q11EdgeS000G018082P07LogY) = N3.frac (9698806139095051320241) (1002059280779151878831025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G018082P07LogY ^ 2) = (q11EdgeS000G018082P07LogY * q11EdgeS000G018082P07LogY) := pow_two q11EdgeS000G018082P07LogY
  have hBridge39 : (q11EdgeS000G018082P07LogY ^ 2) = N3.frac (9698806139095051320241) (1002059280779151878831025) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1002059280779151878831025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1002059280779151878831025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 1002059280779151878831025 - (9698806139095051320241 : Int) * 1) * (1002059280779151878831025 : Int) = (992360474640056827510784 : Int) * 1 * 1002059280779151878831025 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G018082P07LogY ^ 2)) = N3.frac (992360474640056827510784) (1002059280779151878831025) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (1013461361023572059076513627509600748198536172673228803379023099027142173218692655208340236311840885556962707682251150095707166787510986871540466810302734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1002059280779151878831025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1003652195579399717131766160863323279316880831471853276572265587730897163638954569779897741211608583404056536503590785330060060962934077539536076800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (992360474640056827510784 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (81972619110539975705518642270242425513485668183145932778391700557872230939957078676926779061350347159266836063935929617807967759026379435827161 : Int) * 1002059280779151878831025 * (1003652195579399717131766160863323279316880831471853276572265587730897163638954569779897741211608583404056536503590785330060060962934077539536076800000000000 : Int) = (81972619110539975705518642270242425513485668183145932778391700557872230939957078676926779061350347159266836063935929617807967759026379435827161 : Int) * 1013461361023572059076513627509600748198536172673228803379023099027142173218692655208340236311840885556962707682251150095707166787510986871540466810302734375 * (992360474640056827510784 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G018082P07LogY) * q11EdgeS000G018082P07LogP6) / ((1 : Rat) - (q11EdgeS000G018082P07LogY ^ 2))) = N3.frac (81972619110539975705518642270242425513485668183145932778391700557872230939957078676926779061350347159266836063935929617807967759026379435827161) (1003652195579399717131766160863323279316880831471853276572265587730897163638954569779897741211608583404056536503590785330060060962934077539536076800000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (1003652195579399717131766160863323279316880831471853276572265587730897163638954569779897741211608583404056536503590785330060060962934077539536076800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (501826097789699858565883080431661639658440415735926638286132793865448581819477284889948870605804291702028268251795392665030030481467038769768038400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (81972619110539975705518642270242425513485668183145932778391700557872230939957078676926779061350347159266836063935929617807967759026379435827161 : Int) * (501826097789699858565883080431661639658440415735926638286132793865448581819477284889948870605804291702028268251795392665030030481467038769768038400000000000 : Int) = (81972619110539975705518642270242425513485668183145932778391700557872230939957078676926779061350347159266836063935929617807967759026379435827161 : Int) * 1 * 1003652195579399717131766160863323279316880831471853276572265587730897163638954569779897741211608583404056536503590785330060060962934077539536076800000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G018082P07LogY) * q11EdgeS000G018082P07LogP6) / ((1 : Rat) - (q11EdgeS000G018082P07LogY ^ 2)))) = N3.frac (81972619110539975705518642270242425513485668183145932778391700557872230939957078676926779061350347159266836063935929617807967759026379435827161) (501826097789699858565883080431661639658440415735926638286132793865448581819477284889948870605804291702028268251795392665030030481467038769768038400000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS000G018082P07LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS000G018082P07LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS000G018082P07LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G018082P07LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((902546593935 : Int) * 549755813888 - (451273296967 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS000G018082P07LogUp - q11EdgeS000G018082P07LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (902546593934 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (451273296967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (902546593934 : Int) = (1 : Int) * 1099511627776 * (451273296967 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G018082P07LogUp - q11EdgeS000G018082P07LogDown) / q11EdgeS000G018082P07LogDown) = N3.frac (1) (902546593934) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (25958718642586260080222143771397428480737033494183143348946449621142440662102712166779139420913894428683083339650972495965731884765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (501826097789699858565883080431661639658440415735926638286132793865448581819477284889948870605804291702028268251795392665030030481467038769768038400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (7728121905961377821914599438647589250739982402333270229606445025527908160019950187305212607329386092211235331077649047041462469414592397054427791360000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-5124278808600960056919214378883071720435554949539182422937241894324327520414506272498442571409160522563174651044603834450132969441448 : Int) * 501826097789699858565883080431661639658440415735926638286132793865448581819477284889948870605804291702028268251795392665030030481467038769768038400000000000 - (81972619110539975705518642270242425513485668183145932778391700557872230939957078676926779061350347159266836063935929617807967759026379435827161 : Int) * 25958718642586260080222143771397428480737033494183143348946449621142440662102712166779139420913894428683083339650972495965731884765625) * (7728121905961377821914599438647589250739982402333270229606445025527908160019950187305212607329386092211235331077649047041462469414592397054427791360000000000 : Int) = (-1525539525208632469270289012894036539729418178215879403920706012859532949074608832284986804659542793608322510802906242929935048204302795398761972591914710849 : Int) * 25958718642586260080222143771397428480737033494183143348946449621142440662102712166779139420913894428683083339650972495965731884765625 * 501826097789699858565883080431661639658440415735926638286132793865448581819477284889948870605804291702028268251795392665030030481467038769768038400000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G018082P07LogY * q11EdgeS000G018082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS000G018082P07LogY) * q11EdgeS000G018082P07LogP6) / ((1 : Rat) - (q11EdgeS000G018082P07LogY ^ 2))))) = N3.frac (-1525539525208632469270289012894036539729418178215879403920706012859532949074608832284986804659542793608322510802906242929935048204302795398761972591914710849) (7728121905961377821914599438647589250739982402333270229606445025527908160019950187305212607329386092211235331077649047041462469414592397054427791360000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G018082P07LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (7728121905961377821914599438647589250739982402333270229606445025527908160019950187305212607329386092211235331077649047041462469414592397054427791360000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (377349702439520401460673800715214318883788203238929210430002198512104890625974130239512334342255180283751725150275832375071409639384394387423232000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-1525539525208632469270289012894036539729418178215879403920706012859532949074608832284986804659542793608322510802906242929935048204302795398761972591914710849 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 7728121905961377821914599438647589250739982402333270229606445025527908160019950187305212607329386092211235331077649047041462469414592397054427791360000000000) * (377349702439520401460673800715214318883788203238929210430002198512104890625974130239512334342255180283751725150275832375071409639384394387423232000000000000000000000 : Int) = (187069647701760125427255726082897210412229121495985103437333586322295903188419598741075354977285785457379767611807090636748956896719973942065517388988034324900347619 : Int) * 7728121905961377821914599438647589250739982402333270229606445025527908160019950187305212607329386092211235331077649047041462469414592397054427791360000000000 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G018082P07LogY * q11EdgeS000G018082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS000G018082P07LogY) * q11EdgeS000G018082P07LogP6) / ((1 : Rat) - (q11EdgeS000G018082P07LogY ^ 2))))) + ((q11EdgeS000G018082P07LogK : Rat) * L2.lo)) = N3.frac (187069647701760125427255726082897210412229121495985103437333586322295903188419598741075354977285785457379767611807090636748956896719973942065517388988034324900347619) (377349702439520401460673800715214318883788203238929210430002198512104890625974130239512334342255180283751725150275832375071409639384394387423232000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (25958718642586260080222143771397428480737033494183143348946449621142440662102712166779139420913894428683083339650972495965731884765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (501826097789699858565883080431661639658440415735926638286132793865448581819477284889948870605804291702028268251795392665030030481467038769768038400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (38640609529806889109572997193237946253699912011666351148032225127639540800099750936526063036646930461056176655388245235207312347072961985272138956800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-5124278808600960056919214378883071720435554949539182422937241894324327520414506272498442571409160522563174651044603834450132969441448 : Int) * 501826097789699858565883080431661639658440415735926638286132793865448581819477284889948870605804291702028268251795392665030030481467038769768038400000000000 + (81972619110539975705518642270242425513485668183145932778391700557872230939957078676926779061350347159266836063935929617807967759026379435827161 : Int) * 25958718642586260080222143771397428480737033494183143348946449621142440662102712166779139420913894428683083339650972495965731884765625) * (38640609529806889109572997193237946253699912011666351148032225127639540800099750936526063036646930461056176655388245235207312347072961985272138956800000000000 : Int) = (-7627697626030538563008421908211532827737473557550320226703325590649792423487131837860180633181467244066164600552004121895829107860371549958919800526456171451 : Int) * 25958718642586260080222143771397428480737033494183143348946449621142440662102712166779139420913894428683083339650972495965731884765625 * 501826097789699858565883080431661639658440415735926638286132793865448581819477284889948870605804291702028268251795392665030030481467038769768038400000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G018082P07LogY * q11EdgeS000G018082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS000G018082P07LogY) * q11EdgeS000G018082P07LogP6) / ((1 : Rat) - (q11EdgeS000G018082P07LogY ^ 2))))) = N3.frac (-7627697626030538563008421908211532827737473557550320226703325590649792423487131837860180633181467244066164600552004121895829107860371549958919800526456171451) (38640609529806889109572997193237946253699912011666351148032225127639540800099750936526063036646930461056176655388245235207312347072961985272138956800000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (38640609529806889109572997193237946253699912011666351148032225127639540800099750936526063036646930461056176655388245235207312347072961985272138956800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (902546593934 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (38640609529806889109572997193237946253699912011666351148032225127639540800099750936526063036646930461056176655388245235207312347072961985272138956800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-7627697626030538563008421908211532827737473557550320226703325590649792423487131837860180633181467244066164600552004121895829107860371549958919800526456171451 : Int) * 902546593934 + (1 : Int) * 38640609529806889109572997193237946253699912011666351148032225127639540800099750936526063036646930461056176655388245235207312347072961985272138956800000000000) * (38640609529806889109572997193237946253699912011666351148032225127639540800099750936526063036646930461056176655388245235207312347072961985272138956800000000000 : Int) = (-7627697625987725693523888084248587121274819328221706649167233479193201735290734382704461566807367646702510371430778990135607647281260518772319045326456171451 : Int) * 38640609529806889109572997193237946253699912011666351148032225127639540800099750936526063036646930461056176655388245235207312347072961985272138956800000000000 * 902546593934 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G018082P07LogY * q11EdgeS000G018082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS000G018082P07LogY) * q11EdgeS000G018082P07LogP6) / ((1 : Rat) - (q11EdgeS000G018082P07LogY ^ 2))))) + ((q11EdgeS000G018082P07LogUp - q11EdgeS000G018082P07LogDown) / q11EdgeS000G018082P07LogDown)) = N3.frac (-7627697625987725693523888084248587121274819328221706649167233479193201735290734382704461566807367646702510371430778990135607647281260518772319045326456171451) (38640609529806889109572997193237946253699912011666351148032225127639540800099750936526063036646930461056176655388245235207312347072961985272138956800000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G018082P07LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (38640609529806889109572997193237946253699912011666351148032225127639540800099750936526063036646930461056176655388245235207312347072961985272138956800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (377349702439520401460673800715214318883788203238929210430002198512104890625974130239512334342255180283751725150275832375071409639384394387423232000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-7627697625987725693523888084248587121274819328221706649167233479193201735290734382704461566807367646702510371430778990135607647281260518772319045326456171451 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 38640609529806889109572997193237946253699912011666351148032225127639540800099750936526063036646930461056176655388245235207312347072961985272138956800000000000) * (377349702439520401460673800715214318883788203238929210430002198512104890625974130239512334342255180283751725150275832375071409639384394387423232000000000000000000000 : Int) = (187069647702301498990402186920313250123965884777732450280009333364445603981684657372404573700825297881946449697943801134552899966989912452384835064575830660635427101 : Int) * 38640609529806889109572997193237946253699912011666351148032225127639540800099750936526063036646930461056176655388245235207312347072961985272138956800000000000 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G018082P07LogY * q11EdgeS000G018082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS000G018082P07LogY) * q11EdgeS000G018082P07LogP6) / ((1 : Rat) - (q11EdgeS000G018082P07LogY ^ 2))))) + ((q11EdgeS000G018082P07LogUp - q11EdgeS000G018082P07LogDown) / q11EdgeS000G018082P07LogDown)) + ((q11EdgeS000G018082P07LogK : Rat) * L2.hi)) = N3.frac (187069647702301498990402186920313250123965884777732450280009333364445603981684657372404573700825297881946449697943801134552899966989912452384835064575830660635427101) (377349702439520401460673800715214318883788203238929210430002198512104890625974130239512334342255180283751725150275832375071409639384394387423232000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (377349702439520401460673800715214318883788203238929210430002198512104890625974130239512334342255180283751725150275832375071409639384394387423232000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (545078614140 : Int) * 377349702439520401460673800715214318883788203238929210430002198512104890625974130239512334342255180283751725150275832375071409639384394387423232000000000000000000000 ≤ (187069647701760125427255726082897210412229121495985103437333586322295903188419598741075354977285785457379767611807090636748956896719973942065517388988034324900347619 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 169975294371363857567530384180311817964860010280352464212074079513085446255274431039735363287094653920084353171745272410757208852910999806166517957742459554935865344 rfl
  have hInt115 : (187069647701760125427255726082897210412229121495985103437333586322295903188419598741075354977285785457379767611807090636748956896719973942065517388988034324900347619 : Int) * 1099511627776 < ((545078614140 : Int)+1) * 377349702439520401460673800715214318883788203238929210430002198512104890625974130239512334342255180283751725150275832375071409639384394387423232000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 207374408068156543893143416534902500918928192958576746217928118999019444370699699199776971055160526363667371978530559964314200786473394581256714042257540445064134655 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G018082P07LogY * q11EdgeS000G018082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS000G018082P07LogY) * q11EdgeS000G018082P07LogP6) / ((1 : Rat) - (q11EdgeS000G018082P07LogY ^ 2))))) + ((q11EdgeS000G018082P07LogK : Rat) * L2.lo))) = N3.frac (545078614140) 1099511627776 := root129_rdn_cert (545078614140 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (377349702439520401460673800715214318883788203238929210430002198512104890625974130239512334342255180283751725150275832375071409639384394387423232000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((545078614143 : Int)-1) * 377349702439520401460673800715214318883788203238929210430002198512104890625974130239512334342255180283751725150275832375071409639384394387423232000000000000000000000 < (187069647702301498990402186920313250123965884777732450280009333364445603981684657372404573700825297881946449697943801134552899966989912452384835064575830660635427101 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10522417142381334286928691933029588132896640362158857022904483963098738560194119829976928791273325336254905581674326164349632774763762054506700662587898313494757375 rfl
  have hInt119 : (187069647702301498990402186920313250123965884777732450280009333364445603981684657372404573700825297881946449697943801134552899966989912452384835064575830660635427101 : Int) * 1099511627776 ≤ (545078614143 : Int) * 377349702439520401460673800715214318883788203238929210430002198512104890625974130239512334342255180283751725150275832375071409639384394387423232000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 366827285297139067173745108782184730750891562876770353407097714549006152065780010409535405550981854947496819568601506210721776864620632332916531337412101686505242624 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G018082P07LogY * q11EdgeS000G018082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS000G018082P07LogY) * q11EdgeS000G018082P07LogP6) / ((1 : Rat) - (q11EdgeS000G018082P07LogY ^ 2))))) + ((q11EdgeS000G018082P07LogUp - q11EdgeS000G018082P07LogDown) / q11EdgeS000G018082P07LogDown)) + ((q11EdgeS000G018082P07LogK : Rat) * L2.hi))) = N3.frac (545078614143) 1099511627776 := root129_rup_cert (545078614143 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G018082P07LogPositive.lo = N3.frac (136269653535) (274877906944) := rfl
  have hBridge122 : q11EdgeS000G018082P07LogPositive.hi = N3.frac (545078614143) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (545078614140 : Int) * 274877906944 = (136269653535 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G018082P07LogY * q11EdgeS000G018082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS000G018082P07LogY) * q11EdgeS000G018082P07LogP6) / ((1 : Rat) - (q11EdgeS000G018082P07LogY ^ 2))))) + ((q11EdgeS000G018082P07LogK : Rat) * L2.lo))) = q11EdgeS000G018082P07LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (545078614143 : Int) * 1099511627776 = (545078614143 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G018082P07LogY * q11EdgeS000G018082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS000G018082P07LogY) * q11EdgeS000G018082P07LogP6) / ((1 : Rat) - (q11EdgeS000G018082P07LogY ^ 2))))) + ((q11EdgeS000G018082P07LogUp - q11EdgeS000G018082P07LogDown) / q11EdgeS000G018082P07LogDown)) + ((q11EdgeS000G018082P07LogK : Rat) * L2.hi))) = q11EdgeS000G018082P07LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G018082P07LogValue : QI := ⟨((136269653535 : Rat) / 274877906944), ((545078614143 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G018082P07LogValue_exact : logI q11EdgeS000G018082P07LogArgument = q11EdgeS000G018082P07LogValue := by
  refine q11LogI082_exact q11EdgeS000G018082P07LogArgument q11EdgeS000G018082P07LogK q11EdgeS000G018082P07LogPositive q11EdgeS000G018082P07LogValue q11EdgeS000G018082P07LogK_exact q11EdgeS000G018082P07LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G018082P07LogArgument = N3.frac (1642383924522811733895418707361536569) (1000402768356573315941410811344140625) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1000402768356573315941410811344140625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1000402768356573315941410811344140624 rfl
  have hInt7 : (0 : Int) * 1000402768356573315941410811344140625 < (1642383924522811733895418707361536569 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1642383924522811733895418707361536568 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G018082P07LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G018082P07LogPositive.lo = N3.frac (136269653535) (274877906944) := rfl
  have hBridge10 : q11EdgeS000G018082P07LogPositive.hi = N3.frac (545078614143) (1099511627776) := rfl
  have hBridge11 : q11EdgeS000G018082P07LogValue.lo = N3.frac (136269653535) (274877906944) := rfl
  have hBridge12 : q11EdgeS000G018082P07LogValue.hi = N3.frac (545078614143) (1099511627776) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (136269653535 : Int) * 274877906944 = (136269653535 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS000G018082P07LogPositive.lo = q11EdgeS000G018082P07LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (545078614143 : Int) * 1099511627776 = (545078614143 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS000G018082P07LogPositive.hi = q11EdgeS000G018082P07LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G018082P07AtanMagnitude : Rat := ((1281143220748885163 : Rat) / 32495729750000000)
def q11EdgeS000G018082P07AtanReduced : Rat := ((32495729750000000 : Rat) / 1281143220748885163)
def q11EdgeS000G018082P07AtanRatio : Rat := ((32495729750000000 : Rat) / 1281143220748885163)
def q11EdgeS000G018082P07AtanDown : Rat := ((13944355375 : Rat) / 549755813888)
def q11EdgeS000G018082P07AtanUp : Rat := ((27888710751 : Rat) / 1099511627776)
def q11EdgeS000G018082P07AtanIndex : Nat := 0
theorem q11EdgeS000G018082P07AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G018082P07AtanArgument = q11EdgeS000G018082P07AtanMagnitude := by
  have hBridge1 : q11EdgeS000G018082P07AtanArgument = N3.frac (1281143220748885163) (32495729750000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (32495729750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 32495729749999999 rfl
  have hInt5 : (0 : Int) * 32495729750000000 ≤ (1281143220748885163 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1281143220748885163 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G018082P07AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G018082P07AtanMagnitude = N3.frac (1281143220748885163) (32495729750000000) := rfl
  have hInt8 : (32495729750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (32495729750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1281143220748885163 : Int) * 32495729750000000 = (1281143220748885163 : Int) * 32495729750000000 := rfl
  have hBridge11 : q11EdgeS000G018082P07AtanArgument = q11EdgeS000G018082P07AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G018082P07AtanReduced_exact : q11AtanPArg082 q11EdgeS000G018082P07AtanMagnitude = q11EdgeS000G018082P07AtanReduced := by
  have hBridge1 : q11EdgeS000G018082P07AtanMagnitude = N3.frac (1281143220748885163) (32495729750000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (32495729750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 32495729749999999 rfl
  have hInt5 : (1 : Int) * 32495729750000000 < (1281143220748885163 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1248647490998885162 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G018082P07AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (32495729750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1281143220748885163 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1281143220748885163 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 32495729750000000 * (1281143220748885163 : Int) = (32495729750000000 : Int) * 1 * (1281143220748885163 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G018082P07AtanMagnitude) = N3.frac (32495729750000000) (1281143220748885163) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G018082P07AtanReduced = N3.frac (32495729750000000) (1281143220748885163) := rfl
  have hInt14 : (1281143220748885163 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1281143220748885163 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (32495729750000000 : Int) * 1281143220748885163 = (32495729750000000 : Int) * 1281143220748885163 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G018082P07AtanMagnitude) = q11EdgeS000G018082P07AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G018082P07AtanIndex_exact : atIdx q11EdgeS000G018082P07AtanReduced = q11EdgeS000G018082P07AtanIndex := by
  have hBridge1 : q11EdgeS000G018082P07AtanReduced = N3.frac (32495729750000000) (1281143220748885163) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (1281143220748885163 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1281143220748885162 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (32495729750000000 : Int) * 8 < (1 : Int) * 1281143220748885163 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1021177382748885162 rfl
  have hBridge13 : q11EdgeS000G018082P07AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G018082P07AtanIndex]
theorem q11EdgeS000G018082P07AtanRatio_exact : (q11EdgeS000G018082P07AtanReduced - (q11EdgeS000G018082P07AtanIndex : Rat) / 4) / (1 + q11EdgeS000G018082P07AtanReduced * ((q11EdgeS000G018082P07AtanIndex : Rat) / 4)) = q11EdgeS000G018082P07AtanRatio := by
  have hBridge1 : q11EdgeS000G018082P07AtanReduced = N3.frac (32495729750000000) (1281143220748885163) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G018082P07AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G018082P07AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G018082P07AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G018082P07AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (1281143220748885163 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1281143220748885163 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((32495729750000000 : Int) * 1 - (0 : Int) * 1281143220748885163) * (1281143220748885163 : Int) = (32495729750000000 : Int) * 1281143220748885163 * 1 := rfl
  have hBridge16 : (q11EdgeS000G018082P07AtanReduced - ((q11EdgeS000G018082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (32495729750000000) (1281143220748885163) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (1281143220748885163 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (32495729750000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1281143220748885163 * 1 := rfl
  have hBridge22 : (q11EdgeS000G018082P07AtanReduced * ((q11EdgeS000G018082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G018082P07AtanReduced * ((q11EdgeS000G018082P07AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1281143220748885163 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1281143220748885163 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (32495729750000000 : Int) * 1 * (1281143220748885163 : Int) = (32495729750000000 : Int) * 1281143220748885163 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G018082P07AtanReduced - ((q11EdgeS000G018082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G018082P07AtanReduced * ((q11EdgeS000G018082P07AtanIndex : Rat) / (4 : Rat))))) = N3.frac (32495729750000000) (1281143220748885163) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G018082P07AtanRatio = N3.frac (32495729750000000) (1281143220748885163) := rfl
  have hInt35 : (1281143220748885163 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (1281143220748885163 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (32495729750000000 : Int) * 1281143220748885163 = (32495729750000000 : Int) * 1281143220748885163 := rfl
  have hBridge38 : ((q11EdgeS000G018082P07AtanReduced - ((q11EdgeS000G018082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G018082P07AtanReduced * ((q11EdgeS000G018082P07AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G018082P07AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G018082P07AtanDown_exact : rdn q11EdgeS000G018082P07AtanRatio = q11EdgeS000G018082P07AtanDown := by
  have hBridge1 : q11EdgeS000G018082P07AtanRatio = N3.frac (32495729750000000) (1281143220748885163) := rfl
  have hInt2 : 0 < (1281143220748885163 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (27888710750 : Int) * 1281143220748885163 ≤ (32495729750000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 402432840126397750 rfl
  have hInt4 : (32495729750000000 : Int) * 1099511627776 < ((27888710750 : Int)+1) * 1281143220748885163 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 878710380622487412 rfl
  have hBridge5 : (rdn q11EdgeS000G018082P07AtanRatio) = N3.frac (27888710750) 1099511627776 := root129_rdn_cert (27888710750 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G018082P07AtanDown = N3.frac (13944355375) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (27888710750 : Int) * 549755813888 = (13944355375 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G018082P07AtanRatio) = q11EdgeS000G018082P07AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G018082P07AtanUp_exact : rup q11EdgeS000G018082P07AtanRatio = q11EdgeS000G018082P07AtanUp := by
  have hBridge1 : q11EdgeS000G018082P07AtanRatio = N3.frac (32495729750000000) (1281143220748885163) := rfl
  have hInt2 : 0 < (1281143220748885163 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((27888710751 : Int)-1) * 1281143220748885163 < (32495729750000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 402432840126397749 rfl
  have hInt4 : (32495729750000000 : Int) * 1099511627776 ≤ (27888710751 : Int) * 1281143220748885163 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 878710380622487413 rfl
  have hBridge5 : (rup q11EdgeS000G018082P07AtanRatio) = N3.frac (27888710751) 1099511627776 := root129_rup_cert (27888710751 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G018082P07AtanUp = N3.frac (27888710751) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (27888710751 : Int) * 1099511627776 = (27888710751 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G018082P07AtanRatio) = q11EdgeS000G018082P07AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G018082P07AtanH0 : Rat := ((1747183151101305726854960976080335900537027709070705145586927402116267346242724239965483911153720944002383938260172293857 : Rat) / (693 * 2 ^ 390))
def q11EdgeS000G018082P07AtanH1 : Rat := ((1926650883119405532932072317079046703821570786822411223444521063037079880821994359576817319343551 : Rat) / (693 * 2 ^ 312))
def q11EdgeS000G018082P07AtanH2 : Rat := ((19122853397371037808110444289635568397183886935701944758347239409128601637 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS000G018082P07AtanH3 : Rat := ((9038518672420324897659844081925788510992161719039 : Rat) / (693 * 2 ^ 156))
def q11EdgeS000G018082P07AtanH4 : Rat := ((3322795998518811607926359 : Rat) / (99 * 2 ^ 78))
def q11EdgeS000G018082P07AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G018082P07AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G018082P07AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G018082P07AtanP1 : Rat := ((194445046824291390625 : Rat) / (1 * 2 ^ 78))
def q11EdgeS000G018082P07AtanP2 : Rat := ((37808876234500871414420484158496337890625 : Rat) / (1 * 2 ^ 156))
def q11EdgeS000G018082P07AtanP3 : Rat := ((7351748709791359898522313006508063277466850362583160400390625 : Rat) / (1 * 2 ^ 234))
def q11EdgeS000G018082P07AtanP4 : Rat := ((1429511122115804793390196088939674934084008636486244615591792249739170074462890625 : Rat) / (1 * 2 ^ 312))
def q11EdgeS000G018082P07AtanP5 : Rat := ((277961357075652991140518099897540726176532860337527802189755049093053404004357987083494663238525390625 : Rat) / (1 * 2 ^ 390))
def q11EdgeS000G018082P07AtanP6 : Rat := ((54048209091918924906257821795568371135795851346468779711695520191224136967112108413059714367549182497896254062652587890625 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS000G018082P07AtanH6_exact : hsum (-q11EdgeS000G018082P07AtanDown ^ 2) 6 0 = q11EdgeS000G018082P07AtanH6 := by
  have hBridge1 : q11EdgeS000G018082P07AtanDown = N3.frac (13944355375) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (13944355375 : Int) * (13944355375 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (194445046824291390625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G018082P07AtanDown * q11EdgeS000G018082P07AtanDown) = N3.frac (194445046824291390625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G018082P07AtanDown ^ 2) = (q11EdgeS000G018082P07AtanDown * q11EdgeS000G018082P07AtanDown) := pow_two q11EdgeS000G018082P07AtanDown
  have hBridge8 : (q11EdgeS000G018082P07AtanDown ^ 2) = N3.frac (194445046824291390625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G018082P07AtanDown ^ 2)) = N3.frac (-194445046824291390625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (194445046824291390625) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G018082P07AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G018082P07AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G018082P07AtanH5_exact : hsum (-q11EdgeS000G018082P07AtanDown ^ 2) 5 1 = q11EdgeS000G018082P07AtanH5 := by
  have hBridge1 : q11EdgeS000G018082P07AtanDown = N3.frac (13944355375) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (13944355375 : Int) * (13944355375 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (194445046824291390625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G018082P07AtanDown * q11EdgeS000G018082P07AtanDown) = N3.frac (194445046824291390625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G018082P07AtanDown ^ 2) = (q11EdgeS000G018082P07AtanDown * q11EdgeS000G018082P07AtanDown) := pow_two q11EdgeS000G018082P07AtanDown
  have hBridge8 : (q11EdgeS000G018082P07AtanDown ^ 2) = N3.frac (194445046824291390625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G018082P07AtanDown ^ 2)) = N3.frac (-194445046824291390625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (194445046824291390625) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G018082P07AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G018082P07AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-194445046824291390625 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G018082P07AtanDown ^ 2)) * q11EdgeS000G018082P07AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G018082P07AtanDown ^ 2)) * q11EdgeS000G018082P07AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G018082P07AtanDown ^ 2)) * q11EdgeS000G018082P07AtanH6)) = q11EdgeS000G018082P07AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G018082P07AtanDown ^ 2) 5 0 q11EdgeS000G018082P07AtanH6 q11EdgeS000G018082P07AtanH5 q11EdgeS000G018082P07AtanH6_exact hBridge33
private theorem root158SharedFracBridge_d0dee12d8cd4c4d5 : q11EdgeS000G018082P07AtanH4 = N3.frac (3322795998518811607926359) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS000G018082P07AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G018082P07AtanH4_exact : hsum (-q11EdgeS000G018082P07AtanDown ^ 2) 4 2 = q11EdgeS000G018082P07AtanH4 := by
  have hBridge1 : q11EdgeS000G018082P07AtanDown = N3.frac (13944355375) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (13944355375 : Int) * (13944355375 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (194445046824291390625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G018082P07AtanDown * q11EdgeS000G018082P07AtanDown) = N3.frac (194445046824291390625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G018082P07AtanDown ^ 2) = (q11EdgeS000G018082P07AtanDown * q11EdgeS000G018082P07AtanDown) := pow_two q11EdgeS000G018082P07AtanDown
  have hBridge8 : (q11EdgeS000G018082P07AtanDown ^ 2) = N3.frac (194445046824291390625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G018082P07AtanDown ^ 2)) = N3.frac (-194445046824291390625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (194445046824291390625) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G018082P07AtanH4 = N3.frac (3322795998518811607926359) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_d0dee12d8cd4c4d5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G018082P07AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-194445046824291390625 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-194445046824291390625 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G018082P07AtanDown ^ 2)) * q11EdgeS000G018082P07AtanH5) = N3.frac (-194445046824291390625) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-194445046824291390625 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3322795998518811607926359 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G018082P07AtanDown ^ 2)) * q11EdgeS000G018082P07AtanH5)) = N3.frac (3322795998518811607926359) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3322795998518811607926359 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3322795998518811607926359 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G018082P07AtanDown ^ 2)) * q11EdgeS000G018082P07AtanH5)) = q11EdgeS000G018082P07AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G018082P07AtanDown ^ 2) 4 1 q11EdgeS000G018082P07AtanH5 q11EdgeS000G018082P07AtanH4 q11EdgeS000G018082P07AtanH5_exact hBridge33
private theorem root158SharedFracBridge_85e53608bd9954b6 : q11EdgeS000G018082P07AtanH3 = N3.frac (9038518672420324897659844081925788510992161719039) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS000G018082P07AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G018082P07AtanH3_exact : hsum (-q11EdgeS000G018082P07AtanDown ^ 2) 3 3 = q11EdgeS000G018082P07AtanH3 := by
  have hBridge1 : q11EdgeS000G018082P07AtanDown = N3.frac (13944355375) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (13944355375 : Int) * (13944355375 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (194445046824291390625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G018082P07AtanDown * q11EdgeS000G018082P07AtanDown) = N3.frac (194445046824291390625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G018082P07AtanDown ^ 2) = (q11EdgeS000G018082P07AtanDown * q11EdgeS000G018082P07AtanDown) := pow_two q11EdgeS000G018082P07AtanDown
  have hBridge8 : (q11EdgeS000G018082P07AtanDown ^ 2) = N3.frac (194445046824291390625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G018082P07AtanDown ^ 2)) = N3.frac (-194445046824291390625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (194445046824291390625) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G018082P07AtanH3 = N3.frac (9038518672420324897659844081925788510992161719039) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_85e53608bd9954b6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G018082P07AtanH4 = N3.frac (3322795998518811607926359) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_d0dee12d8cd4c4d5
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-194445046824291390625 : Int) * (3322795998518811607926359 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-646101223519558389350831500887524732702984375 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G018082P07AtanDown ^ 2)) * q11EdgeS000G018082P07AtanH4) = N3.frac (-646101223519558389350831500887524732702984375) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-646101223519558389350831500887524732702984375 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9038518672420324897659844081925788510992161719039 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G018082P07AtanDown ^ 2)) * q11EdgeS000G018082P07AtanH4)) = N3.frac (9038518672420324897659844081925788510992161719039) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9038518672420324897659844081925788510992161719039 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9038518672420324897659844081925788510992161719039 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G018082P07AtanDown ^ 2)) * q11EdgeS000G018082P07AtanH4)) = q11EdgeS000G018082P07AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G018082P07AtanDown ^ 2) 3 2 q11EdgeS000G018082P07AtanH4 q11EdgeS000G018082P07AtanH3 q11EdgeS000G018082P07AtanH4_exact hBridge33
private theorem root158SharedFracBridge_bcc15c7812900d17 : q11EdgeS000G018082P07AtanH2 = N3.frac (19122853397371037808110444289635568397183886935701944758347239409128601637) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS000G018082P07AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G018082P07AtanH2_exact : hsum (-q11EdgeS000G018082P07AtanDown ^ 2) 2 4 = q11EdgeS000G018082P07AtanH2 := by
  have hBridge1 : q11EdgeS000G018082P07AtanDown = N3.frac (13944355375) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (13944355375 : Int) * (13944355375 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (194445046824291390625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G018082P07AtanDown * q11EdgeS000G018082P07AtanDown) = N3.frac (194445046824291390625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G018082P07AtanDown ^ 2) = (q11EdgeS000G018082P07AtanDown * q11EdgeS000G018082P07AtanDown) := pow_two q11EdgeS000G018082P07AtanDown
  have hBridge8 : (q11EdgeS000G018082P07AtanDown ^ 2) = N3.frac (194445046824291390625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G018082P07AtanDown ^ 2)) = N3.frac (-194445046824291390625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (194445046824291390625) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G018082P07AtanH2 = N3.frac (19122853397371037808110444289635568397183886935701944758347239409128601637) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_bcc15c7812900d17
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G018082P07AtanH3 = N3.frac (9038518672420324897659844081925788510992161719039) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_85e53608bd9954b6
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-194445046824291390625 : Int) * (9038518672420324897659844081925788510992161719039 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-1757495186481002131739792119269231402117427030873354512655547848609375 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G018082P07AtanDown ^ 2)) * q11EdgeS000G018082P07AtanH3) = N3.frac (-1757495186481002131739792119269231402117427030873354512655547848609375) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-1757495186481002131739792119269231402117427030873354512655547848609375 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19122853397371037808110444289635568397183886935701944758347239409128601637 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G018082P07AtanDown ^ 2)) * q11EdgeS000G018082P07AtanH3)) = N3.frac (19122853397371037808110444289635568397183886935701944758347239409128601637) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19122853397371037808110444289635568397183886935701944758347239409128601637 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19122853397371037808110444289635568397183886935701944758347239409128601637 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G018082P07AtanDown ^ 2)) * q11EdgeS000G018082P07AtanH3)) = q11EdgeS000G018082P07AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G018082P07AtanDown ^ 2) 2 3 q11EdgeS000G018082P07AtanH3 q11EdgeS000G018082P07AtanH2 q11EdgeS000G018082P07AtanH3_exact hBridge33
private theorem root158SharedFracBridge_a7cc30e0098443ba : q11EdgeS000G018082P07AtanH1 = N3.frac (1926650883119405532932072317079046703821570786822411223444521063037079880821994359576817319343551) (((693 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS000G018082P07AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G018082P07AtanH1_exact : hsum (-q11EdgeS000G018082P07AtanDown ^ 2) 1 5 = q11EdgeS000G018082P07AtanH1 := by
  have hBridge1 : q11EdgeS000G018082P07AtanDown = N3.frac (13944355375) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (13944355375 : Int) * (13944355375 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (194445046824291390625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G018082P07AtanDown * q11EdgeS000G018082P07AtanDown) = N3.frac (194445046824291390625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G018082P07AtanDown ^ 2) = (q11EdgeS000G018082P07AtanDown * q11EdgeS000G018082P07AtanDown) := pow_two q11EdgeS000G018082P07AtanDown
  have hBridge8 : (q11EdgeS000G018082P07AtanDown ^ 2) = N3.frac (194445046824291390625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G018082P07AtanDown ^ 2)) = N3.frac (-194445046824291390625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (194445046824291390625) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G018082P07AtanH1 = N3.frac (1926650883119405532932072317079046703821570786822411223444521063037079880821994359576817319343551) (((693 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_a7cc30e0098443ba
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G018082P07AtanH2 = N3.frac (19122853397371037808110444289635568397183886935701944758347239409128601637) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_bcc15c7812900d17
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-194445046824291390625 : Int) * (19122853397371037808110444289635568397183886935701944758347239409128601637 : Int) * (((693 * 2 ^ 312 : Nat) : Int) : Int) = (-743668824853174229060550597385087089463372022849674437379762771251199862880511732964876290625 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G018082P07AtanDown ^ 2)) * q11EdgeS000G018082P07AtanH2) = N3.frac (-743668824853174229060550597385087089463372022849674437379762771251199862880511732964876290625) (((693 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 312 : Nat) : Int) + (-743668824853174229060550597385087089463372022849674437379762771251199862880511732964876290625 : Int) * 3) * (((693 * 2 ^ 312 : Nat) : Int) : Int) = (1926650883119405532932072317079046703821570786822411223444521063037079880821994359576817319343551 : Int) * 3 * ((693 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G018082P07AtanDown ^ 2)) * q11EdgeS000G018082P07AtanH2)) = N3.frac (1926650883119405532932072317079046703821570786822411223444521063037079880821994359576817319343551) (((693 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1926650883119405532932072317079046703821570786822411223444521063037079880821994359576817319343551 : Int) * ((693 * 2 ^ 312 : Nat) : Int) = (1926650883119405532932072317079046703821570786822411223444521063037079880821994359576817319343551 : Int) * ((693 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G018082P07AtanDown ^ 2)) * q11EdgeS000G018082P07AtanH2)) = q11EdgeS000G018082P07AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G018082P07AtanDown ^ 2) 1 4 q11EdgeS000G018082P07AtanH2 q11EdgeS000G018082P07AtanH1 q11EdgeS000G018082P07AtanH2_exact hBridge33
private theorem root158SharedFracBridge_9b6e6b61a6459891 : q11EdgeS000G018082P07AtanH0 = N3.frac (1747183151101305726854960976080335900537027709070705145586927402116267346242724239965483911153720944002383938260172293857) (((693 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS000G018082P07AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G018082P07AtanH0_exact : hsum (-q11EdgeS000G018082P07AtanDown ^ 2) 0 6 = q11EdgeS000G018082P07AtanH0 := by
  have hBridge1 : q11EdgeS000G018082P07AtanDown = N3.frac (13944355375) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (13944355375 : Int) * (13944355375 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (194445046824291390625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G018082P07AtanDown * q11EdgeS000G018082P07AtanDown) = N3.frac (194445046824291390625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G018082P07AtanDown ^ 2) = (q11EdgeS000G018082P07AtanDown * q11EdgeS000G018082P07AtanDown) := pow_two q11EdgeS000G018082P07AtanDown
  have hBridge8 : (q11EdgeS000G018082P07AtanDown ^ 2) = N3.frac (194445046824291390625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G018082P07AtanDown ^ 2)) = N3.frac (-194445046824291390625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (194445046824291390625) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G018082P07AtanH0 = N3.frac (1747183151101305726854960976080335900537027709070705145586927402116267346242724239965483911153720944002383938260172293857) (((693 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_9b6e6b61a6459891
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G018082P07AtanH1 = N3.frac (1926650883119405532932072317079046703821570786822411223444521063037079880821994359576817319343551) (((693 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_a7cc30e0098443ba
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-194445046824291390625 : Int) * (1926650883119405532932072317079046703821570786822411223444521063037079880821994359576817319343551 : Int) * (((693 * 2 ^ 390 : Nat) : Int) : Int) = (-374627721182215168039010441233658945868887052978345029915306948838905766720045071961625782934834498671626365915609375 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G018082P07AtanDown ^ 2)) * q11EdgeS000G018082P07AtanH1) = N3.frac (-374627721182215168039010441233658945868887052978345029915306948838905766720045071961625782934834498671626365915609375) (((693 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 390 : Nat) : Int) + (-374627721182215168039010441233658945868887052978345029915306948838905766720045071961625782934834498671626365915609375 : Int) * 1) * (((693 * 2 ^ 390 : Nat) : Int) : Int) = (1747183151101305726854960976080335900537027709070705145586927402116267346242724239965483911153720944002383938260172293857 : Int) * 1 * ((693 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G018082P07AtanDown ^ 2)) * q11EdgeS000G018082P07AtanH1)) = N3.frac (1747183151101305726854960976080335900537027709070705145586927402116267346242724239965483911153720944002383938260172293857) (((693 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1747183151101305726854960976080335900537027709070705145586927402116267346242724239965483911153720944002383938260172293857 : Int) * ((693 * 2 ^ 390 : Nat) : Int) = (1747183151101305726854960976080335900537027709070705145586927402116267346242724239965483911153720944002383938260172293857 : Int) * ((693 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G018082P07AtanDown ^ 2)) * q11EdgeS000G018082P07AtanH1)) = q11EdgeS000G018082P07AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G018082P07AtanDown ^ 2) 0 5 q11EdgeS000G018082P07AtanH1 q11EdgeS000G018082P07AtanH0 q11EdgeS000G018082P07AtanH1_exact hBridge33
theorem q11EdgeS000G018082P07AtanP0_exact : (q11EdgeS000G018082P07AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G018082P07AtanP0 := by
  have hBridge1 : q11EdgeS000G018082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G018082P07AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_1f1eac7139010161 : q11EdgeS000G018082P07AtanP1 = N3.frac (194445046824291390625) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS000G018082P07AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G018082P07AtanP1_exact : (q11EdgeS000G018082P07AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G018082P07AtanP1 := by
  have hBridge1 : q11EdgeS000G018082P07AtanP1 = N3.frac (194445046824291390625) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_1f1eac7139010161
  have hBridge2 : q11EdgeS000G018082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G018082P07AtanDown = N3.frac (13944355375) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (13944355375 : Int) * (13944355375 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (194445046824291390625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G018082P07AtanDown * q11EdgeS000G018082P07AtanDown) = N3.frac (194445046824291390625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G018082P07AtanDown ^ 2) = (q11EdgeS000G018082P07AtanDown * q11EdgeS000G018082P07AtanDown) := pow_two q11EdgeS000G018082P07AtanDown
  have hBridge10 : (q11EdgeS000G018082P07AtanDown ^ 2) = N3.frac (194445046824291390625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (194445046824291390625 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (194445046824291390625 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G018082P07AtanP0 * (q11EdgeS000G018082P07AtanDown ^ 2)) = N3.frac (194445046824291390625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (194445046824291390625 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (194445046824291390625 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G018082P07AtanP0 * (q11EdgeS000G018082P07AtanDown ^ 2)) = q11EdgeS000G018082P07AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G018082P07AtanDown ^ 2) 0 q11EdgeS000G018082P07AtanP0 q11EdgeS000G018082P07AtanP1 q11EdgeS000G018082P07AtanP0_exact hBridge19
private theorem root158SharedFracBridge_0217c7049ecfd3b2 : q11EdgeS000G018082P07AtanP2 = N3.frac (37808876234500871414420484158496337890625) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS000G018082P07AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G018082P07AtanP2_exact : (q11EdgeS000G018082P07AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G018082P07AtanP2 := by
  have hBridge1 : q11EdgeS000G018082P07AtanP2 = N3.frac (37808876234500871414420484158496337890625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_0217c7049ecfd3b2
  have hBridge2 : q11EdgeS000G018082P07AtanP1 = N3.frac (194445046824291390625) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_1f1eac7139010161
  have hBridge3 : q11EdgeS000G018082P07AtanDown = N3.frac (13944355375) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (13944355375 : Int) * (13944355375 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (194445046824291390625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G018082P07AtanDown * q11EdgeS000G018082P07AtanDown) = N3.frac (194445046824291390625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G018082P07AtanDown ^ 2) = (q11EdgeS000G018082P07AtanDown * q11EdgeS000G018082P07AtanDown) := pow_two q11EdgeS000G018082P07AtanDown
  have hBridge10 : (q11EdgeS000G018082P07AtanDown ^ 2) = N3.frac (194445046824291390625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (194445046824291390625 : Int) * (194445046824291390625 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (37808876234500871414420484158496337890625 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G018082P07AtanP1 * (q11EdgeS000G018082P07AtanDown ^ 2)) = N3.frac (37808876234500871414420484158496337890625) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (37808876234500871414420484158496337890625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (37808876234500871414420484158496337890625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G018082P07AtanP1 * (q11EdgeS000G018082P07AtanDown ^ 2)) = q11EdgeS000G018082P07AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G018082P07AtanDown ^ 2) 1 q11EdgeS000G018082P07AtanP1 q11EdgeS000G018082P07AtanP2 q11EdgeS000G018082P07AtanP1_exact hBridge19
private theorem root158SharedFracBridge_f268c49824ba9165 : q11EdgeS000G018082P07AtanP3 = N3.frac (7351748709791359898522313006508063277466850362583160400390625) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS000G018082P07AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G018082P07AtanP3_exact : (q11EdgeS000G018082P07AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G018082P07AtanP3 := by
  have hBridge1 : q11EdgeS000G018082P07AtanP3 = N3.frac (7351748709791359898522313006508063277466850362583160400390625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_f268c49824ba9165
  have hBridge2 : q11EdgeS000G018082P07AtanP2 = N3.frac (37808876234500871414420484158496337890625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_0217c7049ecfd3b2
  have hBridge3 : q11EdgeS000G018082P07AtanDown = N3.frac (13944355375) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (13944355375 : Int) * (13944355375 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (194445046824291390625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G018082P07AtanDown * q11EdgeS000G018082P07AtanDown) = N3.frac (194445046824291390625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G018082P07AtanDown ^ 2) = (q11EdgeS000G018082P07AtanDown * q11EdgeS000G018082P07AtanDown) := pow_two q11EdgeS000G018082P07AtanDown
  have hBridge10 : (q11EdgeS000G018082P07AtanDown ^ 2) = N3.frac (194445046824291390625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (37808876234500871414420484158496337890625 : Int) * (194445046824291390625 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (7351748709791359898522313006508063277466850362583160400390625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G018082P07AtanP2 * (q11EdgeS000G018082P07AtanDown ^ 2)) = N3.frac (7351748709791359898522313006508063277466850362583160400390625) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7351748709791359898522313006508063277466850362583160400390625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (7351748709791359898522313006508063277466850362583160400390625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G018082P07AtanP2 * (q11EdgeS000G018082P07AtanDown ^ 2)) = q11EdgeS000G018082P07AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G018082P07AtanDown ^ 2) 2 q11EdgeS000G018082P07AtanP2 q11EdgeS000G018082P07AtanP3 q11EdgeS000G018082P07AtanP2_exact hBridge19
private theorem root158SharedFracBridge_9e6f16642636ef78 : q11EdgeS000G018082P07AtanP4 = N3.frac (1429511122115804793390196088939674934084008636486244615591792249739170074462890625) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS000G018082P07AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G018082P07AtanP4_exact : (q11EdgeS000G018082P07AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G018082P07AtanP4 := by
  have hBridge1 : q11EdgeS000G018082P07AtanP4 = N3.frac (1429511122115804793390196088939674934084008636486244615591792249739170074462890625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_9e6f16642636ef78
  have hBridge2 : q11EdgeS000G018082P07AtanP3 = N3.frac (7351748709791359898522313006508063277466850362583160400390625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_f268c49824ba9165
  have hBridge3 : q11EdgeS000G018082P07AtanDown = N3.frac (13944355375) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (13944355375 : Int) * (13944355375 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (194445046824291390625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G018082P07AtanDown * q11EdgeS000G018082P07AtanDown) = N3.frac (194445046824291390625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G018082P07AtanDown ^ 2) = (q11EdgeS000G018082P07AtanDown * q11EdgeS000G018082P07AtanDown) := pow_two q11EdgeS000G018082P07AtanDown
  have hBridge10 : (q11EdgeS000G018082P07AtanDown ^ 2) = N3.frac (194445046824291390625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7351748709791359898522313006508063277466850362583160400390625 : Int) * (194445046824291390625 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (1429511122115804793390196088939674934084008636486244615591792249739170074462890625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G018082P07AtanP3 * (q11EdgeS000G018082P07AtanDown ^ 2)) = N3.frac (1429511122115804793390196088939674934084008636486244615591792249739170074462890625) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1429511122115804793390196088939674934084008636486244615591792249739170074462890625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (1429511122115804793390196088939674934084008636486244615591792249739170074462890625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G018082P07AtanP3 * (q11EdgeS000G018082P07AtanDown ^ 2)) = q11EdgeS000G018082P07AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G018082P07AtanDown ^ 2) 3 q11EdgeS000G018082P07AtanP3 q11EdgeS000G018082P07AtanP4 q11EdgeS000G018082P07AtanP3_exact hBridge19
private theorem root158SharedFracBridge_db2730f617864b0a : q11EdgeS000G018082P07AtanP5 = N3.frac (277961357075652991140518099897540726176532860337527802189755049093053404004357987083494663238525390625) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS000G018082P07AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G018082P07AtanP5_exact : (q11EdgeS000G018082P07AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G018082P07AtanP5 := by
  have hBridge1 : q11EdgeS000G018082P07AtanP5 = N3.frac (277961357075652991140518099897540726176532860337527802189755049093053404004357987083494663238525390625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_db2730f617864b0a
  have hBridge2 : q11EdgeS000G018082P07AtanP4 = N3.frac (1429511122115804793390196088939674934084008636486244615591792249739170074462890625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_9e6f16642636ef78
  have hBridge3 : q11EdgeS000G018082P07AtanDown = N3.frac (13944355375) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (13944355375 : Int) * (13944355375 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (194445046824291390625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G018082P07AtanDown * q11EdgeS000G018082P07AtanDown) = N3.frac (194445046824291390625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G018082P07AtanDown ^ 2) = (q11EdgeS000G018082P07AtanDown * q11EdgeS000G018082P07AtanDown) := pow_two q11EdgeS000G018082P07AtanDown
  have hBridge10 : (q11EdgeS000G018082P07AtanDown ^ 2) = N3.frac (194445046824291390625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1429511122115804793390196088939674934084008636486244615591792249739170074462890625 : Int) * (194445046824291390625 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (277961357075652991140518099897540726176532860337527802189755049093053404004357987083494663238525390625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G018082P07AtanP4 * (q11EdgeS000G018082P07AtanDown ^ 2)) = N3.frac (277961357075652991140518099897540726176532860337527802189755049093053404004357987083494663238525390625) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (277961357075652991140518099897540726176532860337527802189755049093053404004357987083494663238525390625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (277961357075652991140518099897540726176532860337527802189755049093053404004357987083494663238525390625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G018082P07AtanP4 * (q11EdgeS000G018082P07AtanDown ^ 2)) = q11EdgeS000G018082P07AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G018082P07AtanDown ^ 2) 4 q11EdgeS000G018082P07AtanP4 q11EdgeS000G018082P07AtanP5 q11EdgeS000G018082P07AtanP4_exact hBridge19
private theorem root158SharedFracBridge_3fcb304c57a5119f : q11EdgeS000G018082P07AtanP6 = N3.frac (54048209091918924906257821795568371135795851346468779711695520191224136967112108413059714367549182497896254062652587890625) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS000G018082P07AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G018082P07AtanP6_exact : (q11EdgeS000G018082P07AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G018082P07AtanP6 := by
  have hBridge1 : q11EdgeS000G018082P07AtanP6 = N3.frac (54048209091918924906257821795568371135795851346468779711695520191224136967112108413059714367549182497896254062652587890625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_3fcb304c57a5119f
  have hBridge2 : q11EdgeS000G018082P07AtanP5 = N3.frac (277961357075652991140518099897540726176532860337527802189755049093053404004357987083494663238525390625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_db2730f617864b0a
  have hBridge3 : q11EdgeS000G018082P07AtanDown = N3.frac (13944355375) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (13944355375 : Int) * (13944355375 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (194445046824291390625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G018082P07AtanDown * q11EdgeS000G018082P07AtanDown) = N3.frac (194445046824291390625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G018082P07AtanDown ^ 2) = (q11EdgeS000G018082P07AtanDown * q11EdgeS000G018082P07AtanDown) := pow_two q11EdgeS000G018082P07AtanDown
  have hBridge10 : (q11EdgeS000G018082P07AtanDown ^ 2) = N3.frac (194445046824291390625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (277961357075652991140518099897540726176532860337527802189755049093053404004357987083494663238525390625 : Int) * (194445046824291390625 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (54048209091918924906257821795568371135795851346468779711695520191224136967112108413059714367549182497896254062652587890625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G018082P07AtanP5 * (q11EdgeS000G018082P07AtanDown ^ 2)) = N3.frac (54048209091918924906257821795568371135795851346468779711695520191224136967112108413059714367549182497896254062652587890625) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (54048209091918924906257821795568371135795851346468779711695520191224136967112108413059714367549182497896254062652587890625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (54048209091918924906257821795568371135795851346468779711695520191224136967112108413059714367549182497896254062652587890625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G018082P07AtanP5 * (q11EdgeS000G018082P07AtanDown ^ 2)) = q11EdgeS000G018082P07AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G018082P07AtanDown ^ 2) 5 q11EdgeS000G018082P07AtanP5 q11EdgeS000G018082P07AtanP6 q11EdgeS000G018082P07AtanP5_exact hBridge19
def q11EdgeS000G018082P07AtanSeries : QI := ⟨((95723790889106472384413572087254947424814033841685676731965409323980749260017681377686501390779458560482259835159331560202722784745424989804381633627637125 : Rat) / (9009 * 2 ^ 507)), ((95723790892539557430599362917309345877048204321630543635246328730372610840432251363559750907632721716401831924812787045700602917902094113859788818969967227 : Rat) / (9009 * 2 ^ 507))⟩
def q11EdgeS000G018082P07AtanShifted : QI := ⟨((95723790889106472384413572087254947424814033841685676731965409323980749260017681377686501390779458560482259835159331560202722784745424989804381633627637125 : Rat) / (9009 * 2 ^ 507)), ((95723790892539557430599362917309345877048204321630543635246328730372610840432251363559750907632721716401831924812787045700602917902094113859788818969967227 : Rat) / (9009 * 2 ^ 507))⟩
def q11EdgeS000G018082P07AtanPositive : QI := ⟨((556334275397619977630851803380606904897392901997083917158510775270253885329327714128898942156175464655321830323280106079417998908976490241084935837512536857007230706351221 : Rat) / (859165191650390625 * 2 ^ 507)), ((556334275397947382136110304000632316255337525859000036256331586107979059548557007191527422487101547220389439677030569626040482786256915301269177292060832284887628454462347 : Rat) / (859165191650390625 * 2 ^ 507))⟩
def q11EdgeS000G018082P07AtanValue : QI := ⟨((849613046995 : Rat) / 549755813888), ((212403261749 : Rat) / 137438953472)⟩
private theorem root158SharedFracBridge_0ee4a4db8ab2f1d1 : q11EdgeS000G018082P07AtanSeries.lo = N3.frac (95723790889106472384413572087254947424814033841685676731965409323980749260017681377686501390779458560482259835159331560202722784745424989804381633627637125) (((9009 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G018082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_549d1595781b5f09 : q11EdgeS000G018082P07AtanSeries.hi = N3.frac (95723790892539557430599362917309345877048204321630543635246328730372610840432251363559750907632721716401831924812787045700602917902094113859788818969967227) (((9009 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G018082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G018082P07AtanSeries_exact : atser q11EdgeS000G018082P07AtanRatio = q11EdgeS000G018082P07AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G018082P07AtanRatio q11EdgeS000G018082P07AtanDown q11EdgeS000G018082P07AtanUp q11EdgeS000G018082P07AtanH0 q11EdgeS000G018082P07AtanP6 q11EdgeS000G018082P07AtanSeries
    q11EdgeS000G018082P07AtanDown_exact q11EdgeS000G018082P07AtanUp_exact q11EdgeS000G018082P07AtanH0_exact q11EdgeS000G018082P07AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G018082P07AtanDown = N3.frac (13944355375) (549755813888) := rfl
  have hBridge5 : q11EdgeS000G018082P07AtanUp = N3.frac (27888710751) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G018082P07AtanH0 = N3.frac (1747183151101305726854960976080335900537027709070705145586927402116267346242724239965483911153720944002383938260172293857) (((693 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_9b6e6b61a6459891
  have hBridge7 : q11EdgeS000G018082P07AtanP6 = N3.frac (54048209091918924906257821795568371135795851346468779711695520191224136967112108413059714367549182497896254062652587890625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_3fcb304c57a5119f
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (13944355375 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13944355375 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G018082P07AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (13944355375 : Int) * (1747183151101305726854960976080335900537027709070705145586927402116267346242724239965483911153720944002383938260172293857 : Int) * (((693 * 2 ^ 429 : Nat) : Int) : Int) = (24363342764168929681788256932221078346458967721504023551905228649434758944516717810205485390972411096749716482291901674270937431375 : Int) * 549755813888 * ((693 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G018082P07AtanDown * q11EdgeS000G018082P07AtanH0) = N3.frac (24363342764168929681788256932221078346458967721504023551905228649434758944516717810205485390972411096749716482291901674270937431375) (((693 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (13944355375 : Int) * (54048209091918924906257821795568371135795851346468779711695520191224136967112108413059714367549182497896254062652587890625 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (753667434960023529580797628490825967227429734625832915642472377341917322147085927177231948237099168541395556530915200710296630859375 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G018082P07AtanDown * q11EdgeS000G018082P07AtanP6) = N3.frac (753667434960023529580797628490825967227429734625832915642472377341917322147085927177231948237099168541395556530915200710296630859375) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (753667434960023529580797628490825967227429734625832915642472377341917322147085927177231948237099168541395556530915200710296630859375 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (753667434960023529580797628490825967227429734625832915642472377341917322147085927177231948237099168541395556530915200710296630859375 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G018082P07AtanDown * q11EdgeS000G018082P07AtanP6) / (13 : Rat)) = N3.frac (753667434960023529580797628490825967227429734625832915642472377341917322147085927177231948237099168541395556530915200710296630859375) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((693 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : ((24363342764168929681788256932221078346458967721504023551905228649434758944516717810205485390972411096749716482291901674270937431375 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (753667434960023529580797628490825967227429734625832915642472377341917322147085927177231948237099168541395556530915200710296630859375 : Int) * ((693 * 2 ^ 429 : Nat) : Int)) * (((9009 * 2 ^ 507 : Nat) : Int) : Int) = (95723790889106472384413572087254947424814033841685676731965409323980749260017681377686501390779458560482259835159331560202722784745424989804381633627637125 : Int) * ((693 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G018082P07AtanDown * q11EdgeS000G018082P07AtanH0) - ((q11EdgeS000G018082P07AtanDown * q11EdgeS000G018082P07AtanP6) / (13 : Rat))) = N3.frac (95723790889106472384413572087254947424814033841685676731965409323980749260017681377686501390779458560482259835159331560202722784745424989804381633627637125) (((9009 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((693 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt37 : ((24363342764168929681788256932221078346458967721504023551905228649434758944516717810205485390972411096749716482291901674270937431375 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (753667434960023529580797628490825967227429734625832915642472377341917322147085927177231948237099168541395556530915200710296630859375 : Int) * ((693 * 2 ^ 429 : Nat) : Int)) * (((9009 * 2 ^ 507 : Nat) : Int) : Int) = (95723790889106472385458155152109540036813019354773961522542626936172153681098148092682398799275319655549903315415951007801097026097273457988852763998730875 : Int) * ((693 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G018082P07AtanDown * q11EdgeS000G018082P07AtanH0) + ((q11EdgeS000G018082P07AtanDown * q11EdgeS000G018082P07AtanP6) / (13 : Rat))) = N3.frac (95723790889106472385458155152109540036813019354773961522542626936172153681098148092682398799275319655549903315415951007801097026097273457988852763998730875) (((9009 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((27888710751 : Int) * 549755813888 - (13944355375 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS000G018082P07AtanUp - q11EdgeS000G018082P07AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt47 : ((95723790889106472385458155152109540036813019354773961522542626936172153681098148092682398799275319655549903315415951007801097026097273457988852763998730875 : Int) * 1099511627776 + (1 : Int) * ((9009 * 2 ^ 507 : Nat) : Int)) * (((9009 * 2 ^ 507 : Nat) : Int) : Int) = (95723790892539557430599362917309345877048204321630543635246328730372610840432251363559750907632721716401831924812787045700602917902094113859788818969967227 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G018082P07AtanDown * q11EdgeS000G018082P07AtanH0) + ((q11EdgeS000G018082P07AtanDown * q11EdgeS000G018082P07AtanP6) / (13 : Rat))) + (q11EdgeS000G018082P07AtanUp - q11EdgeS000G018082P07AtanDown)) = N3.frac (95723790892539557430599362917309345877048204321630543635246328730372610840432251363559750907632721716401831924812787045700602917902094113859788818969967227) (((9009 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G018082P07AtanSeries.lo = N3.frac (95723790889106472384413572087254947424814033841685676731965409323980749260017681377686501390779458560482259835159331560202722784745424989804381633627637125) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_0ee4a4db8ab2f1d1
  have hBridge52 : q11EdgeS000G018082P07AtanSeries.hi = N3.frac (95723790892539557430599362917309345877048204321630543635246328730372610840432251363559750907632721716401831924812787045700602917902094113859788818969967227) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_549d1595781b5f09
  have hInt53 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt54 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt55 : (95723790889106472384413572087254947424814033841685676731965409323980749260017681377686501390779458560482259835159331560202722784745424989804381633627637125 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) = (95723790889106472384413572087254947424814033841685676731965409323980749260017681377686501390779458560482259835159331560202722784745424989804381633627637125 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G018082P07AtanDown * q11EdgeS000G018082P07AtanH0) - ((q11EdgeS000G018082P07AtanDown * q11EdgeS000G018082P07AtanP6) / (13 : Rat))) = q11EdgeS000G018082P07AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt58 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt59 : (95723790892539557430599362917309345877048204321630543635246328730372610840432251363559750907632721716401831924812787045700602917902094113859788818969967227 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) = (95723790892539557430599362917309345877048204321630543635246328730372610840432251363559750907632721716401831924812787045700602917902094113859788818969967227 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G018082P07AtanDown * q11EdgeS000G018082P07AtanH0) + ((q11EdgeS000G018082P07AtanDown * q11EdgeS000G018082P07AtanP6) / (13 : Rat))) + (q11EdgeS000G018082P07AtanUp - q11EdgeS000G018082P07AtanDown)) = q11EdgeS000G018082P07AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_b2e2d8f693ccbb75 : q11EdgeS000G018082P07AtanShifted.lo = N3.frac (95723790889106472384413572087254947424814033841685676731965409323980749260017681377686501390779458560482259835159331560202722784745424989804381633627637125) (((9009 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G018082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_6007fd64822604f8 : q11EdgeS000G018082P07AtanShifted.hi = N3.frac (95723790892539557430599362917309345877048204321630543635246328730372610840432251363559750907632721716401831924812787045700602917902094113859788818969967227) (((9009 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G018082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G018082P07AtanShifted_exact : atanS q11EdgeS000G018082P07AtanReduced = q11EdgeS000G018082P07AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G018082P07AtanReduced q11EdgeS000G018082P07AtanRatio q11EdgeS000G018082P07AtanIndex q11EdgeS000G018082P07AtanSeries q11EdgeS000G018082P07AtanShifted
    q11EdgeS000G018082P07AtanIndex_exact q11EdgeS000G018082P07AtanRatio_exact q11EdgeS000G018082P07AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G018082P07AtanSeries.lo = N3.frac (95723790889106472384413572087254947424814033841685676731965409323980749260017681377686501390779458560482259835159331560202722784745424989804381633627637125) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_0ee4a4db8ab2f1d1
  have hBridge5 : q11EdgeS000G018082P07AtanSeries.hi = N3.frac (95723790892539557430599362917309345877048204321630543635246328730372610840432251363559750907632721716401831924812787045700602917902094113859788818969967227) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_549d1595781b5f09
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt8 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt9 : ((0 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) + (95723790889106472384413572087254947424814033841685676731965409323980749260017681377686501390779458560482259835159331560202722784745424989804381633627637125 : Int) * 1) * (((9009 * 2 ^ 507 : Nat) : Int) : Int) = (95723790889106472384413572087254947424814033841685676731965409323980749260017681377686501390779458560482259835159331560202722784745424989804381633627637125 : Int) * 1 * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G018082P07AtanSeries.lo) = N3.frac (95723790889106472384413572087254947424814033841685676731965409323980749260017681377686501390779458560482259835159331560202722784745424989804381633627637125) (((9009 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt13 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt14 : ((0 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) + (95723790892539557430599362917309345877048204321630543635246328730372610840432251363559750907632721716401831924812787045700602917902094113859788818969967227 : Int) * 1) * (((9009 * 2 ^ 507 : Nat) : Int) : Int) = (95723790892539557430599362917309345877048204321630543635246328730372610840432251363559750907632721716401831924812787045700602917902094113859788818969967227 : Int) * 1 * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G018082P07AtanSeries.hi) = N3.frac (95723790892539557430599362917309345877048204321630543635246328730372610840432251363559750907632721716401831924812787045700602917902094113859788818969967227) (((9009 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G018082P07AtanShifted.lo = N3.frac (95723790889106472384413572087254947424814033841685676731965409323980749260017681377686501390779458560482259835159331560202722784745424989804381633627637125) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b2e2d8f693ccbb75
  have hBridge17 : q11EdgeS000G018082P07AtanShifted.hi = N3.frac (95723790892539557430599362917309345877048204321630543635246328730372610840432251363559750907632721716401831924812787045700602917902094113859788818969967227) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_6007fd64822604f8
  have hInt18 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt19 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt20 : (95723790889106472384413572087254947424814033841685676731965409323980749260017681377686501390779458560482259835159331560202722784745424989804381633627637125 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) = (95723790889106472384413572087254947424814033841685676731965409323980749260017681377686501390779458560482259835159331560202722784745424989804381633627637125 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G018082P07AtanSeries.lo) = q11EdgeS000G018082P07AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt23 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt24 : (95723790892539557430599362917309345877048204321630543635246328730372610840432251363559750907632721716401831924812787045700602917902094113859788818969967227 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) = (95723790892539557430599362917309345877048204321630543635246328730372610840432251363559750907632721716401831924812787045700602917902094113859788818969967227 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G018082P07AtanSeries.hi) = q11EdgeS000G018082P07AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G018082P07AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_e63a62955e5319c5 : q11EdgeS000G018082P07AtanPositive.lo = N3.frac (556334275397619977630851803380606904897392901997083917158510775270253885329327714128898942156175464655321830323280106079417998908976490241084935837512536857007230706351221) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G018082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1d456d3f71e99a51 : q11EdgeS000G018082P07AtanPositive.hi = N3.frac (556334275397947382136110304000632316255337525859000036256331586107979059548557007191527422487101547220389439677030569626040482786256915301269177292060832284887628454462347) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G018082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G018082P07AtanPositive_exact : atanP q11EdgeS000G018082P07AtanMagnitude = q11EdgeS000G018082P07AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G018082P07AtanMagnitude q11EdgeS000G018082P07AtanReduced q11EdgeS000G018082P07AtanShifted q11EdgeS000G018082P07AtanPositive
    q11EdgeS000G018082P07AtanReduced_exact q11EdgeS000G018082P07AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G018082P07AtanMagnitude = N3.frac (1281143220748885163) (32495729750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (32495729750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 32495729749999999 rfl
  have hInt7 : (1 : Int) * 32495729750000000 < (1281143220748885163 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1248647490998885162 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G018082P07AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G018082P07AtanShifted.lo = N3.frac (95723790889106472384413572087254947424814033841685676731965409323980749260017681377686501390779458560482259835159331560202722784745424989804381633627637125) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b2e2d8f693ccbb75
  have hBridge24 : q11EdgeS000G018082P07AtanShifted.hi = N3.frac (95723790892539557430599362917309345877048204321630543635246328730372610840432251363559750907632721716401831924812787045700602917902094113859788818969967227) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_6007fd64822604f8
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) - (95723790892539557430599362917309345877048204321630543635246328730372610840432251363559750907632721716401831924812787045700602917902094113859788818969967227 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (556334275397619977630851803380606904897392901997083917158510775270253885329327714128898942156175464655321830323280106079417998908976490241084935837512536857007230706351221 : Int) * 100000000000000000000 * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G018082P07AtanShifted.hi) = N3.frac (556334275397619977630851803380606904897392901997083917158510775270253885329327714128898942156175464655321830323280106079417998908976490241084935837512536857007230706351221) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt42 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) - (95723790889106472384413572087254947424814033841685676731965409323980749260017681377686501390779458560482259835159331560202722784745424989804381633627637125 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (556334275397947382136110304000632316255337525859000036256331586107979059548557007191527422487101547220389439677030569626040482786256915301269177292060832284887628454462347 : Int) * 200000000000000000000 * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G018082P07AtanShifted.lo) = N3.frac (556334275397947382136110304000632316255337525859000036256331586107979059548557007191527422487101547220389439677030569626040482786256915301269177292060832284887628454462347) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G018082P07AtanPositive.lo = N3.frac (556334275397619977630851803380606904897392901997083917158510775270253885329327714128898942156175464655321830323280106079417998908976490241084935837512536857007230706351221) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e63a62955e5319c5
  have hBridge46 : q11EdgeS000G018082P07AtanPositive.hi = N3.frac (556334275397947382136110304000632316255337525859000036256331586107979059548557007191527422487101547220389439677030569626040482786256915301269177292060832284887628454462347) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_1d456d3f71e99a51
  have hInt47 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (556334275397619977630851803380606904897392901997083917158510775270253885329327714128898942156175464655321830323280106079417998908976490241084935837512536857007230706351221 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (556334275397619977630851803380606904897392901997083917158510775270253885329327714128898942156175464655321830323280106079417998908976490241084935837512536857007230706351221 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G018082P07AtanShifted.hi) = q11EdgeS000G018082P07AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (556334275397947382136110304000632316255337525859000036256331586107979059548557007191527422487101547220389439677030569626040482786256915301269177292060832284887628454462347 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (556334275397947382136110304000632316255337525859000036256331586107979059548557007191527422487101547220389439677030569626040482786256915301269177292060832284887628454462347 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G018082P07AtanShifted.lo) = q11EdgeS000G018082P07AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G018082P07AtanValue_exact : atanI q11EdgeS000G018082P07AtanArgument = q11EdgeS000G018082P07AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G018082P07AtanArgument q11EdgeS000G018082P07AtanMagnitude q11EdgeS000G018082P07AtanPositive q11EdgeS000G018082P07AtanValue
    q11EdgeS000G018082P07AtanMagnitude_exact q11EdgeS000G018082P07AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G018082P07AtanArgument = N3.frac (1281143220748885163) (32495729750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (32495729750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 32495729749999999 rfl
  have hInt7 : (0 : Int) * 32495729750000000 ≤ (1281143220748885163 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1281143220748885163 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G018082P07AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G018082P07AtanPositive.lo = N3.frac (556334275397619977630851803380606904897392901997083917158510775270253885329327714128898942156175464655321830323280106079417998908976490241084935837512536857007230706351221) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e63a62955e5319c5
  have hBridge10 : q11EdgeS000G018082P07AtanPositive.hi = N3.frac (556334275397947382136110304000632316255337525859000036256331586107979059548557007191527422487101547220389439677030569626040482786256915301269177292060832284887628454462347) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_1d456d3f71e99a51
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1699226093990 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) ≤ (556334275397619977630851803380606904897392901997083917158510775270253885329327714128898942156175464655321830323280106079417998908976490241084935837512536857007230706351221 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 269521549101102636152580986635179959646106126755120332951834880496938858966295032694256179396668291672189639413844852001859232755866255753083249621167185742201263275114496 rfl
  have hInt13 : (556334275397619977630851803380606904897392901997083917158510775270253885329327714128898942156175464655321830323280106079417998908976490241084935837512536857007230706351221 : Int) * 1099511627776 < ((1699226093990 : Int)+1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 90463509328296071207634174237864971534554617785919348303718976133652808170054003743040942939318897680500035113806376998653929649186008724668663282308014257798736724885503 rfl
  have hBridge14 : (rdn q11EdgeS000G018082P07AtanPositive.lo) = N3.frac (1699226093990) 1099511627776 := root129_rdn_cert (1699226093990 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1699226093992 : Int)-1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) < (556334275397947382136110304000632316255337525859000036256331586107979059548557007191527422487101547220389439677030569626040482786256915301269177292060832284887628454462347 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 269521551189673897177611130419827000548888945831720950251669518584337087302330718050695251713141698354555549547630937870262052295172079429545561432606527210190240871350271 rfl
  have hInt17 : (556334275397947382136110304000632316255337525859000036256331586107979059548557007191527422487101547220389439677030569626040482786256915301269177292060832284887628454462347 : Int) * 1099511627776 ≤ (1699226093992 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 90463507239724810182604030453217930631771798709318731003884338046254579834018318386601870622845490998134124980020291130251110109880185048206351470868672789809759128649728 rfl
  have hBridge18 : (rup q11EdgeS000G018082P07AtanPositive.hi) = N3.frac (1699226093992) 1099511627776 := root129_rup_cert (1699226093992 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G018082P07AtanValue.lo = N3.frac (849613046995) (549755813888) := rfl
  have hBridge20 : q11EdgeS000G018082P07AtanValue.hi = N3.frac (212403261749) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1699226093990 : Int) * 549755813888 = (849613046995 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G018082P07AtanPositive.lo) = q11EdgeS000G018082P07AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1699226093992 : Int) * 137438953472 = (212403261749 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G018082P07AtanPositive.hi) = q11EdgeS000G018082P07AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G018082P07 : EV := ⟨⟨((-1004050211015 : Rat) / 1099511627776), ((-251012552753 : Rat) / 274877906944)⟩, ⟨((136269653535 : Rat) / 549755813888), ((545078614143 : Rat) / 2199023255552)⟩, ⟨((849613046995 : Rat) / 549755813888), ((212403261749 : Rat) / 137438953472)⟩⟩
theorem q11EdgeS000G018082P07AtU_exact : edge q11EdgeS000G018082P07U q11EdgeS000G018082Y = q11EdgeS000G018082P07 := by
  refine q11Edge082_exact q11EdgeS000G018082P07U q11EdgeS000G018082Y q11EdgeS000G018082P07LogArgument q11EdgeS000G018082P07AtanArgument q11EdgeS000G018082P07LogValue q11EdgeS000G018082P07AtanValue q11EdgeS000G018082P07
    q11EdgeS000G018082P07LogArgument_exact q11EdgeS000G018082P07AtanArgument_exact q11EdgeS000G018082P07LogValue_exact q11EdgeS000G018082P07AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G018082P07U = N3.frac (1281143220748885163) (1000201363904575625) := rfl
  have hBridge5 : q11EdgeS000G018082Y = N3.frac (51993167600000) (1600322182247321) := rfl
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
  have hInt17 : 0 < (1000201363904575625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1000201363904575624 rfl
  have hInt18 : (0 : Int) * 1000201363904575625 ≤ (1281143220748885163 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1281143220748885163 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G018082P07U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1600322182247321 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1600322182247320 rfl
  have hInt22 : (0 : Int) * 1600322182247321 ≤ (51993167600000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 51993167600000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G018082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G018082P07LogValue.lo = N3.frac (136269653535) (274877906944) := rfl
  have hBridge25 : q11EdgeS000G018082P07LogValue.hi = N3.frac (545078614143) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (136269653535 : Int) * (549755813888 : Int) = (136269653535 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G018082P07LogValue.lo) = N3.frac (136269653535) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (545078614143 : Int) * (2199023255552 : Int) = (545078614143 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G018082P07LogValue.hi) = N3.frac (545078614143) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G018082P07AtanValue.lo = N3.frac (849613046995) (549755813888) := rfl
  have hBridge37 : q11EdgeS000G018082P07AtanValue.hi = N3.frac (212403261749) (137438953472) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((136269653535 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-413486160353 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G018082P07LogValue.lo) - (1 : Rat)) = N3.frac (-413486160353) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1000201363904575625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (549866514865247638289121280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1281143220748885163 : Int) * (-413486160353 : Int) * (549866514865247638289121280000 : Int) = (-529734991209732407254200542539 : Int) * 1000201363904575625 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS000G018082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G018082P07LogValue.lo) - (1 : Rat))) = N3.frac (-529734991209732407254200542539) (549866514865247638289121280000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1600322182247321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (6873331435815595478614016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (51993167600000 : Int) * (849613046995 : Int) * (6873331435815595478614016 : Int) = (345109949590294620015625 : Int) * 1600322182247321 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS000G018082Y * q11EdgeS000G018082P07AtanValue.lo) = N3.frac (345109949590294620015625) (6873331435815595478614016) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (549866514865247638289121280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (6873331435815595478614016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (549866514865247638289121280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-529734991209732407254200542539 : Int) * 6873331435815595478614016 + (345109949590294620015625 : Int) * 549866514865247638289121280000) * (549866514865247638289121280000 : Int) = (-502126195242508837652950542539 : Int) * 549866514865247638289121280000 * 6873331435815595478614016 := rfl
  have hBridge57 : ((q11EdgeS000G018082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G018082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS000G018082Y * q11EdgeS000G018082P07AtanValue.lo)) = N3.frac (-502126195242508837652950542539) (549866514865247638289121280000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((545078614143 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1653944641409 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G018082P07LogValue.hi) - (1 : Rat)) = N3.frac (-1653944641409) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1000201363904575625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2199466059460990553156485120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (1281143220748885163 : Int) * (-1653944641409 : Int) * (2199466059460990553156485120000 : Int) = (-2118939964835086199354555514667 : Int) * 1000201363904575625 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS000G018082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G018082P07LogValue.hi) - (1 : Rat))) = N3.frac (-2118939964835086199354555514667) (2199466059460990553156485120000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1600322182247321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1718332858953898869653504 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (51993167600000 : Int) * (212403261749 : Int) * (1718332858953898869653504 : Int) = (86277487397675204159375 : Int) * 1600322182247321 * 137438953472 := rfl
  have hBridge72 : (q11EdgeS000G018082Y * q11EdgeS000G018082P07AtanValue.hi) = N3.frac (86277487397675204159375) (1718332858953898869653504) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2199466059460990553156485120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1718332858953898869653504 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2199466059460990553156485120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-2118939964835086199354555514667 : Int) * 1718332858953898869653504 + (86277487397675204159375 : Int) * 2199466059460990553156485120000) * (2199466059460990553156485120000 : Int) = (-2008504780966061938030555514667 : Int) * 2199466059460990553156485120000 * 1718332858953898869653504 := rfl
  have hBridge77 : ((q11EdgeS000G018082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G018082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS000G018082Y * q11EdgeS000G018082P07AtanValue.hi)) = N3.frac (-2008504780966061938030555514667) (2199466059460990553156485120000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (549866514865247638289121280000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-1004050211015 : Int) * 549866514865247638289121280000 ≤ (-502126195242508837652950542539 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 474046356561244366648677236736 rfl
  have hInt80 : (-502126195242508837652950542539 : Int) * 1099511627776 < ((-1004050211015 : Int)+1) * 549866514865247638289121280000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 75820158304003271640444043263 rfl
  have hBridge81 : (rdn ((q11EdgeS000G018082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G018082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS000G018082Y * q11EdgeS000G018082P07AtanValue.lo))) = N3.frac (-1004050211015) 1099511627776 := root129_rdn_cert (-1004050211015 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2199466059460990553156485120000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-1004050211012 : Int)-1) * 2199466059460990553156485120000 < (-2008504780966061938030555514667 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1866066642355144388348013969407 rfl
  have hInt84 : (-2008504780966061938030555514667 : Int) * 1099511627776 ≤ (-1004050211012 : Int) * 2199466059460990553156485120000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 333399417105846164808471150592 rfl
  have hBridge85 : (rup ((q11EdgeS000G018082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G018082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS000G018082Y * q11EdgeS000G018082P07AtanValue.hi))) = N3.frac (-1004050211012) 1099511627776 := root129_rup_cert (-1004050211012 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G018082P07.g.lo = N3.frac (-1004050211015) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-1004050211015 : Int) * 1099511627776 = (-1004050211015 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G018082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G018082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS000G018082Y * q11EdgeS000G018082P07AtanValue.lo))) = q11EdgeS000G018082P07.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G018082P07.g.hi = N3.frac (-251012552753) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-1004050211012 : Int) * 274877906944 = (-251012552753 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G018082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G018082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS000G018082Y * q11EdgeS000G018082P07AtanValue.hi))) = q11EdgeS000G018082P07.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G018082P07.l.lo = N3.frac (136269653535) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (136269653535 : Int) * 549755813888 = (136269653535 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G018082P07LogValue.lo) = q11EdgeS000G018082P07.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G018082P07.l.hi = N3.frac (545078614143) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (545078614143 : Int) * 2199023255552 = (545078614143 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G018082P07LogValue.hi) = q11EdgeS000G018082P07.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G018082P07.a.lo = N3.frac (849613046995) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (849613046995 : Int) * 549755813888 = (849613046995 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS000G018082P07AtanValue.lo = q11EdgeS000G018082P07.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G018082P07.a.hi = N3.frac (212403261749) (137438953472) := rfl
  have hInt112 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (212403261749 : Int) * 137438953472 = (212403261749 : Int) * 137438953472 := rfl
  have hBridge115 : q11EdgeS000G018082P07AtanValue.hi = q11EdgeS000G018082P07.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G018082P07_exact : edge (q11EdgeS000G018082X - pinnedEdge 7) q11EdgeS000G018082Y = q11EdgeS000G018082P07 := by
  rw [q11EdgeS000G018082P07U_exact]
  exact q11EdgeS000G018082P07AtU_exact

end Li2Lean.P0.Q11Data
end
