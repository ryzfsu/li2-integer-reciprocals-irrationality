/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S002G012.Coordinates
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
def q11EdgeS002G012082F00U : Rat := ((3635208269976883944501 : Rat) / 1256312950191206245000)
def q11EdgeS002G012082F00LogArgument : Rat := ((13256121343730460384516671798561832848139001 : Rat) / 1578322228818132263465305328127000025000000)
def q11EdgeS002G012082F00AtanArgument : Rat := ((3635208269976883944501 : Rat) / 203426098675000000000)
theorem q11EdgeS002G012082F00U_exact : q11EdgeS002G012082X + frequencyEdge 0 = q11EdgeS002G012082F00U := by
  have hBridge1 : q11EdgeS002G012082X = N3.frac (3007051794881280822001) (1256312950191206245000) := rfl
  have hBridge2 : frequencyEdge 0 = N3.frac (1) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, Nat.cast_one, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1256312950191206245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1256312950191206245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3007051794881280822001 : Int) * 2 + (1 : Int) * 1256312950191206245000) * (1256312950191206245000 : Int) = (3635208269976883944501 : Int) * 1256312950191206245000 * 2 := rfl
  have hBridge7 : (q11EdgeS002G012082X + frequencyEdge 0) = N3.frac (3635208269976883944501) (1256312950191206245000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G012082F00U = N3.frac (3635208269976883944501) (1256312950191206245000) := rfl
  have hInt9 : (1256312950191206245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1256312950191206245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (3635208269976883944501 : Int) * 1256312950191206245000 = (3635208269976883944501 : Int) * 1256312950191206245000 := rfl
  have hBridge12 : (q11EdgeS002G012082X + frequencyEdge 0) = q11EdgeS002G012082F00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G012082F00LogArgument_exact : q11EdgeS002G012082F00U ^ 2 + q11EdgeS002G012082Y ^ 2 = q11EdgeS002G012082F00LogArgument := by
  have hBridge1 : q11EdgeS002G012082F00U = N3.frac (3635208269976883944501) (1256312950191206245000) := rfl
  have hInt2 : (1256312950191206245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1256312950191206245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1578322228818132263465305328127000025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3635208269976883944501 : Int) * (3635208269976883944501 : Int) * (1578322228818132263465305328127000025000000 : Int) = (13214739166108329547761046798561832848139001 : Int) * 1256312950191206245000 * 1256312950191206245000 := rfl
  have hBridge6 : (q11EdgeS002G012082F00U * q11EdgeS002G012082F00U) = N3.frac (13214739166108329547761046798561832848139001) (1578322228818132263465305328127000025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G012082F00U ^ 2) = (q11EdgeS002G012082F00U * q11EdgeS002G012082F00U) := pow_two q11EdgeS002G012082F00U
  have hBridge8 : (q11EdgeS002G012082F00U ^ 2) = N3.frac (13214739166108329547761046798561832848139001) (1578322228818132263465305328127000025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G012082Y = N3.frac (40685219735000000) (251262590038241249) := rfl
  have hInt10 : (251262590038241249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (251262590038241249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (63132889152725290538612213125080001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (40685219735000000 : Int) * (40685219735000000 : Int) * (63132889152725290538612213125080001 : Int) = (1655287104885233470225000000000000 : Int) * 251262590038241249 * 251262590038241249 := rfl
  have hBridge14 : (q11EdgeS002G012082Y * q11EdgeS002G012082Y) = N3.frac (1655287104885233470225000000000000) (63132889152725290538612213125080001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G012082Y ^ 2) = (q11EdgeS002G012082Y * q11EdgeS002G012082Y) := pow_two q11EdgeS002G012082Y
  have hBridge16 : (q11EdgeS002G012082Y ^ 2) = N3.frac (1655287104885233470225000000000000) (63132889152725290538612213125080001) := hBridge15.trans hBridge14
  have hInt17 : (1578322228818132263465305328127000025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (63132889152725290538612213125080001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1578322228818132263465305328127000025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((13214739166108329547761046798561832848139001 : Int) * 63132889152725290538612213125080001 + (1655287104885233470225000000000000 : Int) * 1578322228818132263465305328127000025000000) * (1578322228818132263465305328127000025000000 : Int) = (13256121343730460384516671798561832848139001 : Int) * 1578322228818132263465305328127000025000000 * 63132889152725290538612213125080001 := rfl
  have hBridge21 : ((q11EdgeS002G012082F00U ^ 2) + (q11EdgeS002G012082Y ^ 2)) = N3.frac (13256121343730460384516671798561832848139001) (1578322228818132263465305328127000025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G012082F00LogArgument = N3.frac (13256121343730460384516671798561832848139001) (1578322228818132263465305328127000025000000) := rfl
  have hInt23 : (1578322228818132263465305328127000025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1578322228818132263465305328127000025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (13256121343730460384516671798561832848139001 : Int) * 1578322228818132263465305328127000025000000 = (13256121343730460384516671798561832848139001 : Int) * 1578322228818132263465305328127000025000000 := rfl
  have hBridge26 : ((q11EdgeS002G012082F00U ^ 2) + (q11EdgeS002G012082Y ^ 2)) = q11EdgeS002G012082F00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G012082F00AtanArgument_exact : q11EdgeS002G012082F00U / q11EdgeS002G012082Y = q11EdgeS002G012082F00AtanArgument := by
  have hBridge1 : q11EdgeS002G012082F00U = N3.frac (3635208269976883944501) (1256312950191206245000) := rfl
  have hBridge2 : q11EdgeS002G012082Y = N3.frac (40685219735000000) (251262590038241249) := rfl
  have hInt3 : (1256312950191206245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (251262590038241249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (203426098675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (40685219735000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (3635208269976883944501 : Int) * 251262590038241249 * (203426098675000000000 : Int) = (3635208269976883944501 : Int) * 1256312950191206245000 * (40685219735000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G012082F00U / q11EdgeS002G012082Y) = N3.frac (3635208269976883944501) (203426098675000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G012082F00AtanArgument = N3.frac (3635208269976883944501) (203426098675000000000) := rfl
  have hInt10 : (203426098675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (203426098675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3635208269976883944501 : Int) * 203426098675000000000 = (3635208269976883944501 : Int) * 203426098675000000000 := rfl
  have hBridge13 : (q11EdgeS002G012082F00U / q11EdgeS002G012082Y) = q11EdgeS002G012082F00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G012082F00LogK : Int := 3
def q11EdgeS002G012082F00LogDown : Rat := ((1154331739941 : Rat) / 1099511627776)
def q11EdgeS002G012082F00LogUp : Rat := ((577165869971 : Rat) / 549755813888)
def q11EdgeS002G012082F00LogY : Rat := ((54820112165 : Rat) / 2253843367717)
theorem q11EdgeS002G012082F00LogK_exact : logRed q11EdgeS002G012082F00LogArgument = q11EdgeS002G012082F00LogK := by
  have hBridge1 : q11EdgeS002G012082F00LogArgument = N3.frac (13256121343730460384516671798561832848139001) (1578322228818132263465305328127000025000000) := rfl
  have hInt2 : (1578322228818132263465305328127000025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-452413489872083970977899075539632202138999 : Int) * 13256121343730460384516671798561832848139001 + (3799761550450779865366046077115678041870747 : Int) * 1578322228818132263465305328127000025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G012082F00LogArgument.num = (13256121343730460384516671798561832848139001 : Int) ∧ q11EdgeS002G012082F00LogArgument.den = (1578322228818132263465305328127000025000000 : Nat) := N3.canonical hInt2 (-452413489872083970977899075539632202138999) (3799761550450779865366046077115678041870747) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 143 ≤ 13256121343730460384516671798561832848139001 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (13256121343730460384516671798561832848139001 : Nat) < 2 ^ (143 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 13256121343730460384516671798561832848139001 = 143 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1578322228818132263465305328127000025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1578322228818132263465305328127000025000000 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1578322228818132263465305328127000025000000 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt12 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt13 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge14 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (3 : Int) = (8 : Rat) := hBridge14
  have hBridge16 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge15.trans hBridge11
  have hInt17 : (1578322228818132263465305328127000025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (12626577830545058107722442625016000200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (13256121343730460384516671798561832848139001 : Int) * 1 * (12626577830545058107722442625016000200000000 : Int) = (13256121343730460384516671798561832848139001 : Int) * 1578322228818132263465305328127000025000000 * (8 : Int) := rfl
  have hBridge22 : (q11EdgeS002G012082F00LogArgument / pow2z (3 : Int)) = N3.frac (13256121343730460384516671798561832848139001) (12626577830545058107722442625016000200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (12626577830545058107722442625016000200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12626577830545058107722442625016000199999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (13256121343730460384516671798561832848139001 : Int) * 3 ≤ (4 : Int) * 12626577830545058107722442625016000200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10737947290988851277339755104378502255582997 rfl
  have hBridge42 : (q11EdgeS002G012082F00LogArgument / pow2z (3 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (12626577830545058107722442625016000200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12626577830545058107722442625016000199999999 rfl
  have hInt45 : (2 : Int) * 12626577830545058107722442625016000200000000 ≤ (13256121343730460384516671798561832848139001 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14515208370101264938105130145653498144417003 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G012082F00LogArgument / pow2z (3 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (143 : Int) - 140 = 3 := rfl
  have he : (Nat.log2 q11EdgeS002G012082F00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G012082F00LogArgument.den : Int) = 3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 13256121343730460384516671798561832848139001 : Int) - (Nat.log2 1578322228818132263465305328127000025000000 : Int)) = 3
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G012082F00LogArgument (3) he hBridge42 hBridge46
theorem q11EdgeS002G012082F00LogDown_exact : rdn (q11EdgeS002G012082F00LogArgument / pow2z q11EdgeS002G012082F00LogK) = q11EdgeS002G012082F00LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G012082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS002G012082F00LogK]
  have hBridge8 : pow2z q11EdgeS002G012082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G012082F00LogArgument = N3.frac (13256121343730460384516671798561832848139001) (1578322228818132263465305328127000025000000) := rfl
  have hInt10 : (1578322228818132263465305328127000025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12626577830545058107722442625016000200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (13256121343730460384516671798561832848139001 : Int) * 1 * (12626577830545058107722442625016000200000000 : Int) = (13256121343730460384516671798561832848139001 : Int) * 1578322228818132263465305328127000025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS002G012082F00LogArgument / pow2z q11EdgeS002G012082F00LogK) = N3.frac (13256121343730460384516671798561832848139001) (12626577830545058107722442625016000200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (12626577830545058107722442625016000200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1154331739941 : Int) * 12626577830545058107722442625016000200000000 ≤ (13256121343730460384516671798561832848139001 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7720927687612472217411486812935213620491776 rfl
  have hInt18 : (13256121343730460384516671798561832848139001 : Int) * 1099511627776 < ((1154331739941 : Int)+1) * 12626577830545058107722442625016000200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4905650142932585890310955812080786579508223 rfl
  have hBridge19 : (rdn (q11EdgeS002G012082F00LogArgument / pow2z q11EdgeS002G012082F00LogK)) = N3.frac (1154331739941) 1099511627776 := root129_rdn_cert (1154331739941 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G012082F00LogDown = N3.frac (1154331739941) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1154331739941 : Int) * 1099511627776 = (1154331739941 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G012082F00LogArgument / pow2z q11EdgeS002G012082F00LogK)) = q11EdgeS002G012082F00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G012082F00LogUp_exact : rup (q11EdgeS002G012082F00LogArgument / pow2z q11EdgeS002G012082F00LogK) = q11EdgeS002G012082F00LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G012082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS002G012082F00LogK]
  have hBridge8 : pow2z q11EdgeS002G012082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G012082F00LogArgument = N3.frac (13256121343730460384516671798561832848139001) (1578322228818132263465305328127000025000000) := rfl
  have hInt10 : (1578322228818132263465305328127000025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12626577830545058107722442625016000200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (13256121343730460384516671798561832848139001 : Int) * 1 * (12626577830545058107722442625016000200000000 : Int) = (13256121343730460384516671798561832848139001 : Int) * 1578322228818132263465305328127000025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS002G012082F00LogArgument / pow2z q11EdgeS002G012082F00LogK) = N3.frac (13256121343730460384516671798561832848139001) (12626577830545058107722442625016000200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (12626577830545058107722442625016000200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1154331739942 : Int)-1) * 12626577830545058107722442625016000200000000 < (13256121343730460384516671798561832848139001 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7720927687612472217411486812935213620491775 rfl
  have hInt18 : (13256121343730460384516671798561832848139001 : Int) * 1099511627776 ≤ (1154331739942 : Int) * 12626577830545058107722442625016000200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4905650142932585890310955812080786579508224 rfl
  have hBridge19 : (rup (q11EdgeS002G012082F00LogArgument / pow2z q11EdgeS002G012082F00LogK)) = N3.frac (1154331739942) 1099511627776 := root129_rup_cert (1154331739942 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G012082F00LogUp = N3.frac (577165869971) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1154331739942 : Int) * 549755813888 = (577165869971 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G012082F00LogArgument / pow2z q11EdgeS002G012082F00LogK)) = q11EdgeS002G012082F00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G012082F00LogY_exact : logCoordinate q11EdgeS002G012082F00LogDown = q11EdgeS002G012082F00LogY := by
  have hBridge1 : q11EdgeS002G012082F00LogDown = N3.frac (1154331739941) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1154331739941 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (54820112165 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS002G012082F00LogDown - (1 : Rat)) = N3.frac (54820112165) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1154331739941 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2253843367717 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS002G012082F00LogDown + (1 : Rat)) = N3.frac (2253843367717) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2253843367717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2253843367717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (54820112165 : Int) * 1099511627776 * (2253843367717 : Int) = (54820112165 : Int) * 1099511627776 * (2253843367717 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G012082F00LogDown - (1 : Rat)) / (q11EdgeS002G012082F00LogDown + (1 : Rat))) = N3.frac (54820112165) (2253843367717) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G012082F00LogDown = ((q11EdgeS002G012082F00LogDown - (1 : Rat)) / (q11EdgeS002G012082F00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G012082F00LogDown = N3.frac (54820112165) (2253843367717) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G012082F00LogY = N3.frac (54820112165) (2253843367717) := rfl
  have hInt23 : (2253843367717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2253843367717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (54820112165 : Int) * 2253843367717 = (54820112165 : Int) * 2253843367717 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G012082F00LogDown = q11EdgeS002G012082F00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G012082F00LogH0 : Rat := ((334933179443112040447888220101456410516135682756189869794471623003804166993088760571960522883756502819217127239882886454847876 : Rat) / 334867119556270710135524342893020250641111127636153050026628790385445725130627763345971224892785429339354584811511064538525451)
def q11EdgeS002G012082F00LogH1 : Rat := ((21981533447196294411423981682733201652574720250898523413534772505792702977039712863201446036139811873 : Rat) / 65921190836099935052578172527976145475556449649293255796398991494916547305206381304645791055332889859)
def q11EdgeS002G012082F00LogH2 : Rat := ((12982584250247689455656155673694367197429669470245952706636022312869758225056 : Rat) / 64885489608651701898227566156420206160659403492679277286256173744649700479655)
def q11EdgeS002G012082F00LogH3 : Rat := ((2555818476264010516775258912698955414944612878900479 : Rat) / 17882496938233228310479309181146167314420545911857253)
def q11EdgeS002G012082F00LogH4 : Rat := ((55904956390501037484598004 : Rat) / 502901182693988899701416811)
def q11EdgeS002G012082F00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G012082F00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G012082F00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G012082F00LogP1 : Rat := ((3005244697783180987225 : Rat) / 5079809926201908077792089)
def q11EdgeS002G012082F00LogP2 : Rat := ((9031495693553922826911684450400725613200625 : Rat) / 25804468886339434791456434604828524263233110983921)
def q11EdgeS002G012082F00LogP3 : Rat := ((27141854546104559372519485930256295999775773310938433979487015625 : Rat) / 131081797189195357370156699305899406385170512106422782396477118676060000969)
def q11EdgeS002G012082F00LogP4 : Rat := ((81567914462683053500321355708512282930596079330148069330636530102637516921256500390625 : Rat) / 665870614506059950026042146747233792682388380295891472690898903989056033385923043481270616720534241)
def q11EdgeS002G012082F00LogP5 : Rat := ((245131542448210290698376511301516387255080525537541551148183553369227926024285945454416518329003285634765625 : Rat) / 3382496157134047577126508514070911622637486137738919697238674650358037627582098619656274998917024538781359442540515803419449)
def q11EdgeS002G012082F00LogP6 : Rat := ((736680268201896736676700766001801441682802109489619194892596500773180935262014032828256033024122855510711773962845027968994140625 : Rat) / 17182437554349343892069551883633200659661412591939166284998260441455705167221559252047035805997370302046554354795482093757917531589779594204280938961)
theorem q11EdgeS002G012082F00LogH6_exact : hsum (q11EdgeS002G012082F00LogY ^ 2) 6 0 = q11EdgeS002G012082F00LogH6 := by
  have hBridge1 : q11EdgeS002G012082F00LogY = N3.frac (54820112165) (2253843367717) := rfl
  have hInt2 : (2253843367717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2253843367717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5079809926201908077792089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (54820112165 : Int) * (54820112165 : Int) * (5079809926201908077792089 : Int) = (3005244697783180987225 : Int) * 2253843367717 * 2253843367717 := rfl
  have hBridge6 : (q11EdgeS002G012082F00LogY * q11EdgeS002G012082F00LogY) = N3.frac (3005244697783180987225) (5079809926201908077792089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G012082F00LogY ^ 2) = (q11EdgeS002G012082F00LogY * q11EdgeS002G012082F00LogY) := pow_two q11EdgeS002G012082F00LogY
  have hBridge8 : (q11EdgeS002G012082F00LogY ^ 2) = N3.frac (3005244697783180987225) (5079809926201908077792089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G012082F00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G012082F00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G012082F00LogH5_exact : hsum (q11EdgeS002G012082F00LogY ^ 2) 5 1 = q11EdgeS002G012082F00LogH5 := by
  have hBridge1 : q11EdgeS002G012082F00LogY = N3.frac (54820112165) (2253843367717) := rfl
  have hInt2 : (2253843367717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2253843367717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5079809926201908077792089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (54820112165 : Int) * (54820112165 : Int) * (5079809926201908077792089 : Int) = (3005244697783180987225 : Int) * 2253843367717 * 2253843367717 := rfl
  have hBridge6 : (q11EdgeS002G012082F00LogY * q11EdgeS002G012082F00LogY) = N3.frac (3005244697783180987225) (5079809926201908077792089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G012082F00LogY ^ 2) = (q11EdgeS002G012082F00LogY * q11EdgeS002G012082F00LogY) := pow_two q11EdgeS002G012082F00LogY
  have hBridge8 : (q11EdgeS002G012082F00LogY ^ 2) = N3.frac (3005244697783180987225) (5079809926201908077792089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G012082F00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G012082F00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5079809926201908077792089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3005244697783180987225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5079809926201908077792089 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G012082F00LogY ^ 2) * q11EdgeS002G012082F00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G012082F00LogY ^ 2) * q11EdgeS002G012082F00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G012082F00LogY ^ 2) * q11EdgeS002G012082F00LogH6)) = q11EdgeS002G012082F00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G012082F00LogY ^ 2) 5 0 q11EdgeS002G012082F00LogH6 q11EdgeS002G012082F00LogH5 q11EdgeS002G012082F00LogH6_exact hBridge32
theorem q11EdgeS002G012082F00LogH4_exact : hsum (q11EdgeS002G012082F00LogY ^ 2) 4 2 = q11EdgeS002G012082F00LogH4 := by
  have hBridge1 : q11EdgeS002G012082F00LogY = N3.frac (54820112165) (2253843367717) := rfl
  have hInt2 : (2253843367717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2253843367717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5079809926201908077792089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (54820112165 : Int) * (54820112165 : Int) * (5079809926201908077792089 : Int) = (3005244697783180987225 : Int) * 2253843367717 * 2253843367717 := rfl
  have hBridge6 : (q11EdgeS002G012082F00LogY * q11EdgeS002G012082F00LogY) = N3.frac (3005244697783180987225) (5079809926201908077792089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G012082F00LogY ^ 2) = (q11EdgeS002G012082F00LogY * q11EdgeS002G012082F00LogY) := pow_two q11EdgeS002G012082F00LogY
  have hBridge8 : (q11EdgeS002G012082F00LogY ^ 2) = N3.frac (3005244697783180987225) (5079809926201908077792089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G012082F00LogH4 = N3.frac (55904956390501037484598004) (502901182693988899701416811) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G012082F00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5079809926201908077792089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (55877909188220988855712979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3005244697783180987225 : Int) * (1 : Int) * (55877909188220988855712979 : Int) = (3005244697783180987225 : Int) * 5079809926201908077792089 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G012082F00LogY ^ 2) * q11EdgeS002G012082F00LogH5) = N3.frac (3005244697783180987225) (55877909188220988855712979) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (55877909188220988855712979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (502901182693988899701416811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 55877909188220988855712979 + (3005244697783180987225 : Int) * 9) * (502901182693988899701416811 : Int) = (55904956390501037484598004 : Int) * 9 * 55877909188220988855712979 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G012082F00LogY ^ 2) * q11EdgeS002G012082F00LogH5)) = N3.frac (55904956390501037484598004) (502901182693988899701416811) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (502901182693988899701416811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (502901182693988899701416811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (55904956390501037484598004 : Int) * 502901182693988899701416811 = (55904956390501037484598004 : Int) * 502901182693988899701416811 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G012082F00LogY ^ 2) * q11EdgeS002G012082F00LogH5)) = q11EdgeS002G012082F00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G012082F00LogY ^ 2) 4 1 q11EdgeS002G012082F00LogH5 q11EdgeS002G012082F00LogH4 q11EdgeS002G012082F00LogH5_exact hBridge32
theorem q11EdgeS002G012082F00LogH3_exact : hsum (q11EdgeS002G012082F00LogY ^ 2) 3 3 = q11EdgeS002G012082F00LogH3 := by
  have hBridge1 : q11EdgeS002G012082F00LogY = N3.frac (54820112165) (2253843367717) := rfl
  have hInt2 : (2253843367717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2253843367717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5079809926201908077792089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (54820112165 : Int) * (54820112165 : Int) * (5079809926201908077792089 : Int) = (3005244697783180987225 : Int) * 2253843367717 * 2253843367717 := rfl
  have hBridge6 : (q11EdgeS002G012082F00LogY * q11EdgeS002G012082F00LogY) = N3.frac (3005244697783180987225) (5079809926201908077792089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G012082F00LogY ^ 2) = (q11EdgeS002G012082F00LogY * q11EdgeS002G012082F00LogY) := pow_two q11EdgeS002G012082F00LogY
  have hBridge8 : (q11EdgeS002G012082F00LogY ^ 2) = N3.frac (3005244697783180987225) (5079809926201908077792089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G012082F00LogH3 = N3.frac (2555818476264010516775258912698955414944612878900479) (17882496938233228310479309181146167314420545911857253) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G012082F00LogH4 = N3.frac (55904956390501037484598004) (502901182693988899701416811) := rfl
  have hInt19 : (5079809926201908077792089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (502901182693988899701416811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2554642419747604044354187025878023902060077987408179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3005244697783180987225 : Int) * (55904956390501037484598004 : Int) * (2554642419747604044354187025878023902060077987408179 : Int) = (168008073772353203010269545847358983504984498900 : Int) * 5079809926201908077792089 * 502901182693988899701416811 := rfl
  have hBridge23 : ((q11EdgeS002G012082F00LogY ^ 2) * q11EdgeS002G012082F00LogH4) = N3.frac (168008073772353203010269545847358983504984498900) (2554642419747604044354187025878023902060077987408179) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2554642419747604044354187025878023902060077987408179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (17882496938233228310479309181146167314420545911857253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2554642419747604044354187025878023902060077987408179 + (168008073772353203010269545847358983504984498900 : Int) * 7) * (17882496938233228310479309181146167314420545911857253 : Int) = (2555818476264010516775258912698955414944612878900479 : Int) * 7 * 2554642419747604044354187025878023902060077987408179 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G012082F00LogY ^ 2) * q11EdgeS002G012082F00LogH4)) = N3.frac (2555818476264010516775258912698955414944612878900479) (17882496938233228310479309181146167314420545911857253) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (17882496938233228310479309181146167314420545911857253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (17882496938233228310479309181146167314420545911857253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2555818476264010516775258912698955414944612878900479 : Int) * 17882496938233228310479309181146167314420545911857253 = (2555818476264010516775258912698955414944612878900479 : Int) * 17882496938233228310479309181146167314420545911857253 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G012082F00LogY ^ 2) * q11EdgeS002G012082F00LogH4)) = q11EdgeS002G012082F00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G012082F00LogY ^ 2) 3 2 q11EdgeS002G012082F00LogH4 q11EdgeS002G012082F00LogH3 q11EdgeS002G012082F00LogH4_exact hBridge32
theorem q11EdgeS002G012082F00LogH2_exact : hsum (q11EdgeS002G012082F00LogY ^ 2) 2 4 = q11EdgeS002G012082F00LogH2 := by
  have hBridge1 : q11EdgeS002G012082F00LogY = N3.frac (54820112165) (2253843367717) := rfl
  have hInt2 : (2253843367717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2253843367717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5079809926201908077792089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (54820112165 : Int) * (54820112165 : Int) * (5079809926201908077792089 : Int) = (3005244697783180987225 : Int) * 2253843367717 * 2253843367717 := rfl
  have hBridge6 : (q11EdgeS002G012082F00LogY * q11EdgeS002G012082F00LogY) = N3.frac (3005244697783180987225) (5079809926201908077792089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G012082F00LogY ^ 2) = (q11EdgeS002G012082F00LogY * q11EdgeS002G012082F00LogY) := pow_two q11EdgeS002G012082F00LogY
  have hBridge8 : (q11EdgeS002G012082F00LogY ^ 2) = N3.frac (3005244697783180987225) (5079809926201908077792089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G012082F00LogH2 = N3.frac (12982584250247689455656155673694367197429669470245952706636022312869758225056) (64885489608651701898227566156420206160659403492679277286256173744649700479655) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G012082F00LogH3 = N3.frac (2555818476264010516775258912698955414944612878900479) (17882496938233228310479309181146167314420545911857253) := rfl
  have hInt19 : (5079809926201908077792089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (17882496938233228310479309181146167314420545911857253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (12977097921730340379645513231284041232131880698535855457251234748929940095931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3005244697783180987225 : Int) * (2555818476264010516775258912698955414944612878900479 : Int) * (12977097921730340379645513231284041232131880698535855457251234748929940095931 : Int) = (1097265703469815202128488482065193059557754342019449876957512787963625825 : Int) * 5079809926201908077792089 * 17882496938233228310479309181146167314420545911857253 := rfl
  have hBridge23 : ((q11EdgeS002G012082F00LogY ^ 2) * q11EdgeS002G012082F00LogH3) = N3.frac (1097265703469815202128488482065193059557754342019449876957512787963625825) (12977097921730340379645513231284041232131880698535855457251234748929940095931) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (12977097921730340379645513231284041232131880698535855457251234748929940095931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (64885489608651701898227566156420206160659403492679277286256173744649700479655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 12977097921730340379645513231284041232131880698535855457251234748929940095931 + (1097265703469815202128488482065193059557754342019449876957512787963625825 : Int) * 5) * (64885489608651701898227566156420206160659403492679277286256173744649700479655 : Int) = (12982584250247689455656155673694367197429669470245952706636022312869758225056 : Int) * 5 * 12977097921730340379645513231284041232131880698535855457251234748929940095931 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G012082F00LogY ^ 2) * q11EdgeS002G012082F00LogH3)) = N3.frac (12982584250247689455656155673694367197429669470245952706636022312869758225056) (64885489608651701898227566156420206160659403492679277286256173744649700479655) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (64885489608651701898227566156420206160659403492679277286256173744649700479655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (64885489608651701898227566156420206160659403492679277286256173744649700479655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (12982584250247689455656155673694367197429669470245952706636022312869758225056 : Int) * 64885489608651701898227566156420206160659403492679277286256173744649700479655 = (12982584250247689455656155673694367197429669470245952706636022312869758225056 : Int) * 64885489608651701898227566156420206160659403492679277286256173744649700479655 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G012082F00LogY ^ 2) * q11EdgeS002G012082F00LogH3)) = q11EdgeS002G012082F00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G012082F00LogY ^ 2) 2 3 q11EdgeS002G012082F00LogH3 q11EdgeS002G012082F00LogH2 q11EdgeS002G012082F00LogH3_exact hBridge32
theorem q11EdgeS002G012082F00LogH1_exact : hsum (q11EdgeS002G012082F00LogY ^ 2) 1 5 = q11EdgeS002G012082F00LogH1 := by
  have hBridge1 : q11EdgeS002G012082F00LogY = N3.frac (54820112165) (2253843367717) := rfl
  have hInt2 : (2253843367717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2253843367717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5079809926201908077792089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (54820112165 : Int) * (54820112165 : Int) * (5079809926201908077792089 : Int) = (3005244697783180987225 : Int) * 2253843367717 * 2253843367717 := rfl
  have hBridge6 : (q11EdgeS002G012082F00LogY * q11EdgeS002G012082F00LogY) = N3.frac (3005244697783180987225) (5079809926201908077792089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G012082F00LogY ^ 2) = (q11EdgeS002G012082F00LogY * q11EdgeS002G012082F00LogY) := pow_two q11EdgeS002G012082F00LogY
  have hBridge8 : (q11EdgeS002G012082F00LogY ^ 2) = N3.frac (3005244697783180987225) (5079809926201908077792089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G012082F00LogH1 = N3.frac (21981533447196294411423981682733201652574720250898523413534772505792702977039712863201446036139811873) (65921190836099935052578172527976145475556449649293255796398991494916547305206381304645791055332889859) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G012082F00LogH2 = N3.frac (12982584250247689455656155673694367197429669470245952706636022312869758225056) (64885489608651701898227566156420206160659403492679277286256173744649700479655) := rfl
  have hInt19 : (5079809926201908077792089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (64885489608651701898227566156420206160659403492679277286256173744649700479655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (65921190836099935052578172527976145475556449649293255796398991494916547305206381304645791055332889859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3005244697783180987225 : Int) * (12982584250247689455656155673694367197429669470245952706636022312869758225056 : Int) * (65921190836099935052578172527976145475556449649293255796398991494916547305206381304645791055332889859 : Int) = (7803168496316060564590840074486494055903701134104814735108674153853875304252428319515684362181920 : Int) * 5079809926201908077792089 * 64885489608651701898227566156420206160659403492679277286256173744649700479655 := rfl
  have hBridge23 : ((q11EdgeS002G012082F00LogY ^ 2) * q11EdgeS002G012082F00LogH2) = N3.frac (7803168496316060564590840074486494055903701134104814735108674153853875304252428319515684362181920) (65921190836099935052578172527976145475556449649293255796398991494916547305206381304645791055332889859) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (65921190836099935052578172527976145475556449649293255796398991494916547305206381304645791055332889859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (65921190836099935052578172527976145475556449649293255796398991494916547305206381304645791055332889859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 65921190836099935052578172527976145475556449649293255796398991494916547305206381304645791055332889859 + (7803168496316060564590840074486494055903701134104814735108674153853875304252428319515684362181920 : Int) * 3) * (65921190836099935052578172527976145475556449649293255796398991494916547305206381304645791055332889859 : Int) = (21981533447196294411423981682733201652574720250898523413534772505792702977039712863201446036139811873 : Int) * 3 * 65921190836099935052578172527976145475556449649293255796398991494916547305206381304645791055332889859 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G012082F00LogY ^ 2) * q11EdgeS002G012082F00LogH2)) = N3.frac (21981533447196294411423981682733201652574720250898523413534772505792702977039712863201446036139811873) (65921190836099935052578172527976145475556449649293255796398991494916547305206381304645791055332889859) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (65921190836099935052578172527976145475556449649293255796398991494916547305206381304645791055332889859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (65921190836099935052578172527976145475556449649293255796398991494916547305206381304645791055332889859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (21981533447196294411423981682733201652574720250898523413534772505792702977039712863201446036139811873 : Int) * 65921190836099935052578172527976145475556449649293255796398991494916547305206381304645791055332889859 = (21981533447196294411423981682733201652574720250898523413534772505792702977039712863201446036139811873 : Int) * 65921190836099935052578172527976145475556449649293255796398991494916547305206381304645791055332889859 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G012082F00LogY ^ 2) * q11EdgeS002G012082F00LogH2)) = q11EdgeS002G012082F00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G012082F00LogY ^ 2) 1 4 q11EdgeS002G012082F00LogH2 q11EdgeS002G012082F00LogH1 q11EdgeS002G012082F00LogH2_exact hBridge32
theorem q11EdgeS002G012082F00LogH0_exact : hsum (q11EdgeS002G012082F00LogY ^ 2) 0 6 = q11EdgeS002G012082F00LogH0 := by
  have hBridge1 : q11EdgeS002G012082F00LogY = N3.frac (54820112165) (2253843367717) := rfl
  have hInt2 : (2253843367717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2253843367717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5079809926201908077792089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (54820112165 : Int) * (54820112165 : Int) * (5079809926201908077792089 : Int) = (3005244697783180987225 : Int) * 2253843367717 * 2253843367717 := rfl
  have hBridge6 : (q11EdgeS002G012082F00LogY * q11EdgeS002G012082F00LogY) = N3.frac (3005244697783180987225) (5079809926201908077792089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G012082F00LogY ^ 2) = (q11EdgeS002G012082F00LogY * q11EdgeS002G012082F00LogY) := pow_two q11EdgeS002G012082F00LogY
  have hBridge8 : (q11EdgeS002G012082F00LogY ^ 2) = N3.frac (3005244697783180987225) (5079809926201908077792089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G012082F00LogH0 = N3.frac (334933179443112040447888220101456410516135682756189869794471623003804166993088760571960522883756502819217127239882886454847876) (334867119556270710135524342893020250641111127636153050026628790385445725130627763345971224892785429339354584811511064538525451) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G012082F00LogH1 = N3.frac (21981533447196294411423981682733201652574720250898523413534772505792702977039712863201446036139811873) (65921190836099935052578172527976145475556449649293255796398991494916547305206381304645791055332889859) := rfl
  have hInt19 : (5079809926201908077792089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (65921190836099935052578172527976145475556449649293255796398991494916547305206381304645791055332889859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (334867119556270710135524342893020250641111127636153050026628790385445725130627763345971224892785429339354584811511064538525451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3005244697783180987225 : Int) * (21981533447196294411423981682733201652574720250898523413534772505792702977039712863201446036139811873 : Int) * (334867119556270710135524342893020250641111127636153050026628790385445725130627763345971224892785429339354584811511064538525451 : Int) = (66059886841330312363877208436159875024555120036819767842832618358441862460997225989297990971073479862542428371821916322425 : Int) * 5079809926201908077792089 * 65921190836099935052578172527976145475556449649293255796398991494916547305206381304645791055332889859 := rfl
  have hBridge23 : ((q11EdgeS002G012082F00LogY ^ 2) * q11EdgeS002G012082F00LogH1) = N3.frac (66059886841330312363877208436159875024555120036819767842832618358441862460997225989297990971073479862542428371821916322425) (334867119556270710135524342893020250641111127636153050026628790385445725130627763345971224892785429339354584811511064538525451) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (334867119556270710135524342893020250641111127636153050026628790385445725130627763345971224892785429339354584811511064538525451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (334867119556270710135524342893020250641111127636153050026628790385445725130627763345971224892785429339354584811511064538525451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 334867119556270710135524342893020250641111127636153050026628790385445725130627763345971224892785429339354584811511064538525451 + (66059886841330312363877208436159875024555120036819767842832618358441862460997225989297990971073479862542428371821916322425 : Int) * 1) * (334867119556270710135524342893020250641111127636153050026628790385445725130627763345971224892785429339354584811511064538525451 : Int) = (334933179443112040447888220101456410516135682756189869794471623003804166993088760571960522883756502819217127239882886454847876 : Int) * 1 * 334867119556270710135524342893020250641111127636153050026628790385445725130627763345971224892785429339354584811511064538525451 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G012082F00LogY ^ 2) * q11EdgeS002G012082F00LogH1)) = N3.frac (334933179443112040447888220101456410516135682756189869794471623003804166993088760571960522883756502819217127239882886454847876) (334867119556270710135524342893020250641111127636153050026628790385445725130627763345971224892785429339354584811511064538525451) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (334867119556270710135524342893020250641111127636153050026628790385445725130627763345971224892785429339354584811511064538525451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (334867119556270710135524342893020250641111127636153050026628790385445725130627763345971224892785429339354584811511064538525451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (334933179443112040447888220101456410516135682756189869794471623003804166993088760571960522883756502819217127239882886454847876 : Int) * 334867119556270710135524342893020250641111127636153050026628790385445725130627763345971224892785429339354584811511064538525451 = (334933179443112040447888220101456410516135682756189869794471623003804166993088760571960522883756502819217127239882886454847876 : Int) * 334867119556270710135524342893020250641111127636153050026628790385445725130627763345971224892785429339354584811511064538525451 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G012082F00LogY ^ 2) * q11EdgeS002G012082F00LogH1)) = q11EdgeS002G012082F00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G012082F00LogY ^ 2) 0 5 q11EdgeS002G012082F00LogH1 q11EdgeS002G012082F00LogH0 q11EdgeS002G012082F00LogH1_exact hBridge32
theorem q11EdgeS002G012082F00LogP0_exact : (q11EdgeS002G012082F00LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G012082F00LogP0 := by
  have hBridge1 : q11EdgeS002G012082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G012082F00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G012082F00LogP1_exact : (q11EdgeS002G012082F00LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G012082F00LogP1 := by
  have hBridge1 : q11EdgeS002G012082F00LogP1 = N3.frac (3005244697783180987225) (5079809926201908077792089) := rfl
  have hBridge2 : q11EdgeS002G012082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G012082F00LogY = N3.frac (54820112165) (2253843367717) := rfl
  have hInt4 : (2253843367717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2253843367717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5079809926201908077792089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (54820112165 : Int) * (54820112165 : Int) * (5079809926201908077792089 : Int) = (3005244697783180987225 : Int) * 2253843367717 * 2253843367717 := rfl
  have hBridge8 : (q11EdgeS002G012082F00LogY * q11EdgeS002G012082F00LogY) = N3.frac (3005244697783180987225) (5079809926201908077792089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G012082F00LogY ^ 2) = (q11EdgeS002G012082F00LogY * q11EdgeS002G012082F00LogY) := pow_two q11EdgeS002G012082F00LogY
  have hBridge10 : (q11EdgeS002G012082F00LogY ^ 2) = N3.frac (3005244697783180987225) (5079809926201908077792089) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5079809926201908077792089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5079809926201908077792089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (3005244697783180987225 : Int) * (5079809926201908077792089 : Int) = (3005244697783180987225 : Int) * 1 * 5079809926201908077792089 := rfl
  have hBridge15 : (q11EdgeS002G012082F00LogP0 * (q11EdgeS002G012082F00LogY ^ 2)) = N3.frac (3005244697783180987225) (5079809926201908077792089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5079809926201908077792089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5079809926201908077792089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3005244697783180987225 : Int) * 5079809926201908077792089 = (3005244697783180987225 : Int) * 5079809926201908077792089 := rfl
  have hBridge19 : (q11EdgeS002G012082F00LogP0 * (q11EdgeS002G012082F00LogY ^ 2)) = q11EdgeS002G012082F00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G012082F00LogY ^ 2) 0 q11EdgeS002G012082F00LogP0 q11EdgeS002G012082F00LogP1 q11EdgeS002G012082F00LogP0_exact hBridge19
theorem q11EdgeS002G012082F00LogP2_exact : (q11EdgeS002G012082F00LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G012082F00LogP2 := by
  have hBridge1 : q11EdgeS002G012082F00LogP2 = N3.frac (9031495693553922826911684450400725613200625) (25804468886339434791456434604828524263233110983921) := rfl
  have hBridge2 : q11EdgeS002G012082F00LogP1 = N3.frac (3005244697783180987225) (5079809926201908077792089) := rfl
  have hBridge3 : q11EdgeS002G012082F00LogY = N3.frac (54820112165) (2253843367717) := rfl
  have hInt4 : (2253843367717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2253843367717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5079809926201908077792089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (54820112165 : Int) * (54820112165 : Int) * (5079809926201908077792089 : Int) = (3005244697783180987225 : Int) * 2253843367717 * 2253843367717 := rfl
  have hBridge8 : (q11EdgeS002G012082F00LogY * q11EdgeS002G012082F00LogY) = N3.frac (3005244697783180987225) (5079809926201908077792089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G012082F00LogY ^ 2) = (q11EdgeS002G012082F00LogY * q11EdgeS002G012082F00LogY) := pow_two q11EdgeS002G012082F00LogY
  have hBridge10 : (q11EdgeS002G012082F00LogY ^ 2) = N3.frac (3005244697783180987225) (5079809926201908077792089) := hBridge9.trans hBridge8
  have hInt11 : (5079809926201908077792089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5079809926201908077792089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (25804468886339434791456434604828524263233110983921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3005244697783180987225 : Int) * (3005244697783180987225 : Int) * (25804468886339434791456434604828524263233110983921 : Int) = (9031495693553922826911684450400725613200625 : Int) * 5079809926201908077792089 * 5079809926201908077792089 := rfl
  have hBridge15 : (q11EdgeS002G012082F00LogP1 * (q11EdgeS002G012082F00LogY ^ 2)) = N3.frac (9031495693553922826911684450400725613200625) (25804468886339434791456434604828524263233110983921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (25804468886339434791456434604828524263233110983921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (25804468886339434791456434604828524263233110983921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (9031495693553922826911684450400725613200625 : Int) * 25804468886339434791456434604828524263233110983921 = (9031495693553922826911684450400725613200625 : Int) * 25804468886339434791456434604828524263233110983921 := rfl
  have hBridge19 : (q11EdgeS002G012082F00LogP1 * (q11EdgeS002G012082F00LogY ^ 2)) = q11EdgeS002G012082F00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G012082F00LogY ^ 2) 1 q11EdgeS002G012082F00LogP1 q11EdgeS002G012082F00LogP2 q11EdgeS002G012082F00LogP1_exact hBridge19
theorem q11EdgeS002G012082F00LogP3_exact : (q11EdgeS002G012082F00LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G012082F00LogP3 := by
  have hBridge1 : q11EdgeS002G012082F00LogP3 = N3.frac (27141854546104559372519485930256295999775773310938433979487015625) (131081797189195357370156699305899406385170512106422782396477118676060000969) := rfl
  have hBridge2 : q11EdgeS002G012082F00LogP2 = N3.frac (9031495693553922826911684450400725613200625) (25804468886339434791456434604828524263233110983921) := rfl
  have hBridge3 : q11EdgeS002G012082F00LogY = N3.frac (54820112165) (2253843367717) := rfl
  have hInt4 : (2253843367717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2253843367717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5079809926201908077792089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (54820112165 : Int) * (54820112165 : Int) * (5079809926201908077792089 : Int) = (3005244697783180987225 : Int) * 2253843367717 * 2253843367717 := rfl
  have hBridge8 : (q11EdgeS002G012082F00LogY * q11EdgeS002G012082F00LogY) = N3.frac (3005244697783180987225) (5079809926201908077792089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G012082F00LogY ^ 2) = (q11EdgeS002G012082F00LogY * q11EdgeS002G012082F00LogY) := pow_two q11EdgeS002G012082F00LogY
  have hBridge10 : (q11EdgeS002G012082F00LogY ^ 2) = N3.frac (3005244697783180987225) (5079809926201908077792089) := hBridge9.trans hBridge8
  have hInt11 : (25804468886339434791456434604828524263233110983921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5079809926201908077792089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (131081797189195357370156699305899406385170512106422782396477118676060000969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9031495693553922826911684450400725613200625 : Int) * (3005244697783180987225 : Int) * (131081797189195357370156699305899406385170512106422782396477118676060000969 : Int) = (27141854546104559372519485930256295999775773310938433979487015625 : Int) * 25804468886339434791456434604828524263233110983921 * 5079809926201908077792089 := rfl
  have hBridge15 : (q11EdgeS002G012082F00LogP2 * (q11EdgeS002G012082F00LogY ^ 2)) = N3.frac (27141854546104559372519485930256295999775773310938433979487015625) (131081797189195357370156699305899406385170512106422782396477118676060000969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (131081797189195357370156699305899406385170512106422782396477118676060000969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (131081797189195357370156699305899406385170512106422782396477118676060000969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (27141854546104559372519485930256295999775773310938433979487015625 : Int) * 131081797189195357370156699305899406385170512106422782396477118676060000969 = (27141854546104559372519485930256295999775773310938433979487015625 : Int) * 131081797189195357370156699305899406385170512106422782396477118676060000969 := rfl
  have hBridge19 : (q11EdgeS002G012082F00LogP2 * (q11EdgeS002G012082F00LogY ^ 2)) = q11EdgeS002G012082F00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G012082F00LogY ^ 2) 2 q11EdgeS002G012082F00LogP2 q11EdgeS002G012082F00LogP3 q11EdgeS002G012082F00LogP2_exact hBridge19
theorem q11EdgeS002G012082F00LogP4_exact : (q11EdgeS002G012082F00LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G012082F00LogP4 := by
  have hBridge1 : q11EdgeS002G012082F00LogP4 = N3.frac (81567914462683053500321355708512282930596079330148069330636530102637516921256500390625) (665870614506059950026042146747233792682388380295891472690898903989056033385923043481270616720534241) := rfl
  have hBridge2 : q11EdgeS002G012082F00LogP3 = N3.frac (27141854546104559372519485930256295999775773310938433979487015625) (131081797189195357370156699305899406385170512106422782396477118676060000969) := rfl
  have hBridge3 : q11EdgeS002G012082F00LogY = N3.frac (54820112165) (2253843367717) := rfl
  have hInt4 : (2253843367717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2253843367717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5079809926201908077792089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (54820112165 : Int) * (54820112165 : Int) * (5079809926201908077792089 : Int) = (3005244697783180987225 : Int) * 2253843367717 * 2253843367717 := rfl
  have hBridge8 : (q11EdgeS002G012082F00LogY * q11EdgeS002G012082F00LogY) = N3.frac (3005244697783180987225) (5079809926201908077792089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G012082F00LogY ^ 2) = (q11EdgeS002G012082F00LogY * q11EdgeS002G012082F00LogY) := pow_two q11EdgeS002G012082F00LogY
  have hBridge10 : (q11EdgeS002G012082F00LogY ^ 2) = N3.frac (3005244697783180987225) (5079809926201908077792089) := hBridge9.trans hBridge8
  have hInt11 : (131081797189195357370156699305899406385170512106422782396477118676060000969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5079809926201908077792089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (665870614506059950026042146747233792682388380295891472690898903989056033385923043481270616720534241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (27141854546104559372519485930256295999775773310938433979487015625 : Int) * (3005244697783180987225 : Int) * (665870614506059950026042146747233792682388380295891472690898903989056033385923043481270616720534241 : Int) = (81567914462683053500321355708512282930596079330148069330636530102637516921256500390625 : Int) * 131081797189195357370156699305899406385170512106422782396477118676060000969 * 5079809926201908077792089 := rfl
  have hBridge15 : (q11EdgeS002G012082F00LogP3 * (q11EdgeS002G012082F00LogY ^ 2)) = N3.frac (81567914462683053500321355708512282930596079330148069330636530102637516921256500390625) (665870614506059950026042146747233792682388380295891472690898903989056033385923043481270616720534241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (665870614506059950026042146747233792682388380295891472690898903989056033385923043481270616720534241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (665870614506059950026042146747233792682388380295891472690898903989056033385923043481270616720534241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (81567914462683053500321355708512282930596079330148069330636530102637516921256500390625 : Int) * 665870614506059950026042146747233792682388380295891472690898903989056033385923043481270616720534241 = (81567914462683053500321355708512282930596079330148069330636530102637516921256500390625 : Int) * 665870614506059950026042146747233792682388380295891472690898903989056033385923043481270616720534241 := rfl
  have hBridge19 : (q11EdgeS002G012082F00LogP3 * (q11EdgeS002G012082F00LogY ^ 2)) = q11EdgeS002G012082F00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G012082F00LogY ^ 2) 3 q11EdgeS002G012082F00LogP3 q11EdgeS002G012082F00LogP4 q11EdgeS002G012082F00LogP3_exact hBridge19
theorem q11EdgeS002G012082F00LogP5_exact : (q11EdgeS002G012082F00LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G012082F00LogP5 := by
  have hBridge1 : q11EdgeS002G012082F00LogP5 = N3.frac (245131542448210290698376511301516387255080525537541551148183553369227926024285945454416518329003285634765625) (3382496157134047577126508514070911622637486137738919697238674650358037627582098619656274998917024538781359442540515803419449) := rfl
  have hBridge2 : q11EdgeS002G012082F00LogP4 = N3.frac (81567914462683053500321355708512282930596079330148069330636530102637516921256500390625) (665870614506059950026042146747233792682388380295891472690898903989056033385923043481270616720534241) := rfl
  have hBridge3 : q11EdgeS002G012082F00LogY = N3.frac (54820112165) (2253843367717) := rfl
  have hInt4 : (2253843367717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2253843367717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5079809926201908077792089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (54820112165 : Int) * (54820112165 : Int) * (5079809926201908077792089 : Int) = (3005244697783180987225 : Int) * 2253843367717 * 2253843367717 := rfl
  have hBridge8 : (q11EdgeS002G012082F00LogY * q11EdgeS002G012082F00LogY) = N3.frac (3005244697783180987225) (5079809926201908077792089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G012082F00LogY ^ 2) = (q11EdgeS002G012082F00LogY * q11EdgeS002G012082F00LogY) := pow_two q11EdgeS002G012082F00LogY
  have hBridge10 : (q11EdgeS002G012082F00LogY ^ 2) = N3.frac (3005244697783180987225) (5079809926201908077792089) := hBridge9.trans hBridge8
  have hInt11 : (665870614506059950026042146747233792682388380295891472690898903989056033385923043481270616720534241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5079809926201908077792089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3382496157134047577126508514070911622637486137738919697238674650358037627582098619656274998917024538781359442540515803419449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (81567914462683053500321355708512282930596079330148069330636530102637516921256500390625 : Int) * (3005244697783180987225 : Int) * (3382496157134047577126508514070911622637486137738919697238674650358037627582098619656274998917024538781359442540515803419449 : Int) = (245131542448210290698376511301516387255080525537541551148183553369227926024285945454416518329003285634765625 : Int) * 665870614506059950026042146747233792682388380295891472690898903989056033385923043481270616720534241 * 5079809926201908077792089 := rfl
  have hBridge15 : (q11EdgeS002G012082F00LogP4 * (q11EdgeS002G012082F00LogY ^ 2)) = N3.frac (245131542448210290698376511301516387255080525537541551148183553369227926024285945454416518329003285634765625) (3382496157134047577126508514070911622637486137738919697238674650358037627582098619656274998917024538781359442540515803419449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3382496157134047577126508514070911622637486137738919697238674650358037627582098619656274998917024538781359442540515803419449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3382496157134047577126508514070911622637486137738919697238674650358037627582098619656274998917024538781359442540515803419449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (245131542448210290698376511301516387255080525537541551148183553369227926024285945454416518329003285634765625 : Int) * 3382496157134047577126508514070911622637486137738919697238674650358037627582098619656274998917024538781359442540515803419449 = (245131542448210290698376511301516387255080525537541551148183553369227926024285945454416518329003285634765625 : Int) * 3382496157134047577126508514070911622637486137738919697238674650358037627582098619656274998917024538781359442540515803419449 := rfl
  have hBridge19 : (q11EdgeS002G012082F00LogP4 * (q11EdgeS002G012082F00LogY ^ 2)) = q11EdgeS002G012082F00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G012082F00LogY ^ 2) 4 q11EdgeS002G012082F00LogP4 q11EdgeS002G012082F00LogP5 q11EdgeS002G012082F00LogP4_exact hBridge19
theorem q11EdgeS002G012082F00LogP6_exact : (q11EdgeS002G012082F00LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G012082F00LogP6 := by
  have hBridge1 : q11EdgeS002G012082F00LogP6 = N3.frac (736680268201896736676700766001801441682802109489619194892596500773180935262014032828256033024122855510711773962845027968994140625) (17182437554349343892069551883633200659661412591939166284998260441455705167221559252047035805997370302046554354795482093757917531589779594204280938961) := rfl
  have hBridge2 : q11EdgeS002G012082F00LogP5 = N3.frac (245131542448210290698376511301516387255080525537541551148183553369227926024285945454416518329003285634765625) (3382496157134047577126508514070911622637486137738919697238674650358037627582098619656274998917024538781359442540515803419449) := rfl
  have hBridge3 : q11EdgeS002G012082F00LogY = N3.frac (54820112165) (2253843367717) := rfl
  have hInt4 : (2253843367717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2253843367717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5079809926201908077792089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (54820112165 : Int) * (54820112165 : Int) * (5079809926201908077792089 : Int) = (3005244697783180987225 : Int) * 2253843367717 * 2253843367717 := rfl
  have hBridge8 : (q11EdgeS002G012082F00LogY * q11EdgeS002G012082F00LogY) = N3.frac (3005244697783180987225) (5079809926201908077792089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G012082F00LogY ^ 2) = (q11EdgeS002G012082F00LogY * q11EdgeS002G012082F00LogY) := pow_two q11EdgeS002G012082F00LogY
  have hBridge10 : (q11EdgeS002G012082F00LogY ^ 2) = N3.frac (3005244697783180987225) (5079809926201908077792089) := hBridge9.trans hBridge8
  have hInt11 : (3382496157134047577126508514070911622637486137738919697238674650358037627582098619656274998917024538781359442540515803419449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5079809926201908077792089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (17182437554349343892069551883633200659661412591939166284998260441455705167221559252047035805997370302046554354795482093757917531589779594204280938961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (245131542448210290698376511301516387255080525537541551148183553369227926024285945454416518329003285634765625 : Int) * (3005244697783180987225 : Int) * (17182437554349343892069551883633200659661412591939166284998260441455705167221559252047035805997370302046554354795482093757917531589779594204280938961 : Int) = (736680268201896736676700766001801441682802109489619194892596500773180935262014032828256033024122855510711773962845027968994140625 : Int) * 3382496157134047577126508514070911622637486137738919697238674650358037627582098619656274998917024538781359442540515803419449 * 5079809926201908077792089 := rfl
  have hBridge15 : (q11EdgeS002G012082F00LogP5 * (q11EdgeS002G012082F00LogY ^ 2)) = N3.frac (736680268201896736676700766001801441682802109489619194892596500773180935262014032828256033024122855510711773962845027968994140625) (17182437554349343892069551883633200659661412591939166284998260441455705167221559252047035805997370302046554354795482093757917531589779594204280938961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (17182437554349343892069551883633200659661412591939166284998260441455705167221559252047035805997370302046554354795482093757917531589779594204280938961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (17182437554349343892069551883633200659661412591939166284998260441455705167221559252047035805997370302046554354795482093757917531589779594204280938961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (736680268201896736676700766001801441682802109489619194892596500773180935262014032828256033024122855510711773962845027968994140625 : Int) * 17182437554349343892069551883633200659661412591939166284998260441455705167221559252047035805997370302046554354795482093757917531589779594204280938961 = (736680268201896736676700766001801441682802109489619194892596500773180935262014032828256033024122855510711773962845027968994140625 : Int) * 17182437554349343892069551883633200659661412591939166284998260441455705167221559252047035805997370302046554354795482093757917531589779594204280938961 := rfl
  have hBridge19 : (q11EdgeS002G012082F00LogP5 * (q11EdgeS002G012082F00LogY ^ 2)) = q11EdgeS002G012082F00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G012082F00LogY ^ 2) 5 q11EdgeS002G012082F00LogP5 q11EdgeS002G012082F00LogP6 q11EdgeS002G012082F00LogP5_exact hBridge19
def q11EdgeS002G012082F00LogPositive : QI := ⟨((584966857821 : Rat) / 274877906944), ((1169933715643 : Rat) / 549755813888)⟩
theorem q11EdgeS002G012082F00LogPositive_exact : logPos q11EdgeS002G012082F00LogArgument q11EdgeS002G012082F00LogK = q11EdgeS002G012082F00LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G012082F00LogArgument q11EdgeS002G012082F00LogK q11EdgeS002G012082F00LogDown q11EdgeS002G012082F00LogUp q11EdgeS002G012082F00LogY q11EdgeS002G012082F00LogH0 q11EdgeS002G012082F00LogP6 q11EdgeS002G012082F00LogPositive
    q11EdgeS002G012082F00LogDown_exact q11EdgeS002G012082F00LogUp_exact q11EdgeS002G012082F00LogY_exact q11EdgeS002G012082F00LogH0_exact q11EdgeS002G012082F00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G012082F00LogDown = N3.frac (1154331739941) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G012082F00LogUp = N3.frac (577165869971) (549755813888) := rfl
  have hBridge6 : q11EdgeS002G012082F00LogY = N3.frac (54820112165) (2253843367717) := rfl
  have hBridge7 : q11EdgeS002G012082F00LogH0 = N3.frac (334933179443112040447888220101456410516135682756189869794471623003804166993088760571960522883756502819217127239882886454847876) (334867119556270710135524342893020250641111127636153050026628790385445725130627763345971224892785429339354584811511064538525451) := rfl
  have hBridge8 : q11EdgeS002G012082F00LogP6 = N3.frac (736680268201896736676700766001801441682802109489619194892596500773180935262014032828256033024122855510711773962845027968994140625) (17182437554349343892069551883633200659661412591939166284998260441455705167221559252047035805997370302046554354795482093757917531589779594204280938961) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1154331739941 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1154331739940 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G012082F00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2253843367717 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2253843367716 rfl
  have hInt15 : (0 : Int) * 2253843367717 ≤ (54820112165 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 54820112165 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS002G012082F00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2253843367717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (334867119556270710135524342893020250641111127636153050026628790385445725130627763345971224892785429339354584811511064538525451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (754738036478396448017177310463638236358441332242310619714458209450563063630535177882023077716531094318878675874780395367117936971156265367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (54820112165 : Int) * (334933179443112040447888220101456410516135682756189869794471623003804166993088760571960522883756502819217127239882886454847876 : Int) * (754738036478396448017177310463638236358441332242310619714458209450563063630535177882023077716531094318878675874780395367117936971156265367 : Int) = (18361074464851474294015249063344048104352843671053185010169679869978138656255516634355705418439580741097621632779456696918719770332011540 : Int) * 2253843367717 * 334867119556270710135524342893020250641111127636153050026628790385445725130627763345971224892785429339354584811511064538525451 := rfl
  have hBridge21 : (q11EdgeS002G012082F00LogY * q11EdgeS002G012082F00LogH0) = N3.frac (18361074464851474294015249063344048104352843671053185010169679869978138656255516634355705418439580741097621632779456696918719770332011540) (754738036478396448017177310463638236358441332242310619714458209450563063630535177882023077716531094318878675874780395367117936971156265367) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (754738036478396448017177310463638236358441332242310619714458209450563063630535177882023077716531094318878675874780395367117936971156265367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (754738036478396448017177310463638236358441332242310619714458209450563063630535177882023077716531094318878675874780395367117936971156265367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (18361074464851474294015249063344048104352843671053185010169679869978138656255516634355705418439580741097621632779456696918719770332011540 : Int) * (754738036478396448017177310463638236358441332242310619714458209450563063630535177882023077716531094318878675874780395367117936971156265367 : Int) = (36722148929702948588030498126688096208705687342106370020339359739956277312511033268711410836879161482195243265558913393837439540664023080 : Int) * 1 * 754738036478396448017177310463638236358441332242310619714458209450563063630535177882023077716531094318878675874780395367117936971156265367 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS002G012082F00LogY * q11EdgeS002G012082F00LogH0)) = N3.frac (36722148929702948588030498126688096208705687342106370020339359739956277312511033268711410836879161482195243265558913393837439540664023080) (754738036478396448017177310463638236358441332242310619714458209450563063630535177882023077716531094318878675874780395367117936971156265367) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2253843367717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (17182437554349343892069551883633200659661412591939166284998260441455705167221559252047035805997370302046554354795482093757917531589779594204280938961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (38726522923081778458411402986202913868322904109169600427373743128857185651973677744521550807076396547610527564328141430971915193531064573539142206326251154922037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (54820112165 : Int) * (736680268201896736676700766001801441682802109489619194892596500773180935262014032828256033024122855510711773962845027968994140625 : Int) * (38726522923081778458411402986202913868322904109169600427373743128857185651973677744521550807076396547610527564328141430971915193531064573539142206326251154922037 : Int) = (40384894932570261970364205334360173625109917993719535167149135300472288094903212943448987911720359089837307807629290975772820931290283203125 : Int) * 2253843367717 * 17182437554349343892069551883633200659661412591939166284998260441455705167221559252047035805997370302046554354795482093757917531589779594204280938961 := rfl
  have hBridge31 : (q11EdgeS002G012082F00LogY * q11EdgeS002G012082F00LogP6) = N3.frac (40384894932570261970364205334360173625109917993719535167149135300472288094903212943448987911720359089837307807629290975772820931290283203125) (38726522923081778458411402986202913868322904109169600427373743128857185651973677744521550807076396547610527564328141430971915193531064573539142206326251154922037) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2253843367717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2253843367717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5079809926201908077792089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (54820112165 : Int) * (54820112165 : Int) * (5079809926201908077792089 : Int) = (3005244697783180987225 : Int) * 2253843367717 * 2253843367717 := rfl
  have hBridge36 : (q11EdgeS002G012082F00LogY * q11EdgeS002G012082F00LogY) = N3.frac (3005244697783180987225) (5079809926201908077792089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS002G012082F00LogY ^ 2) = (q11EdgeS002G012082F00LogY * q11EdgeS002G012082F00LogY) := pow_two q11EdgeS002G012082F00LogY
  have hBridge38 : (q11EdgeS002G012082F00LogY ^ 2) = N3.frac (3005244697783180987225) (5079809926201908077792089) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5079809926201908077792089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5079809926201908077792089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5079809926201908077792089 - (3005244697783180987225 : Int) * 1) * (5079809926201908077792089 : Int) = (5076804681504124896804864 : Int) * 1 * 5079809926201908077792089 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS002G012082F00LogY ^ 2)) = N3.frac (5076804681504124896804864) (5079809926201908077792089) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (38726522923081778458411402986202913868322904109169600427373743128857185651973677744521550807076396547610527564328141430971915193531064573539142206326251154922037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5079809926201908077792089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (38703612089926808862846022512771372477000586726125930921510395288026453421077483429212377225468235358125439860400766333905822205159551009391338398254949426266112 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5076804681504124896804864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (40384894932570261970364205334360173625109917993719535167149135300472288094903212943448987911720359089837307807629290975772820931290283203125 : Int) * 5079809926201908077792089 * (38703612089926808862846022512771372477000586726125930921510395288026453421077483429212377225468235358125439860400766333905822205159551009391338398254949426266112 : Int) = (40384894932570261970364205334360173625109917993719535167149135300472288094903212943448987911720359089837307807629290975772820931290283203125 : Int) * 38726522923081778458411402986202913868322904109169600427373743128857185651973677744521550807076396547610527564328141430971915193531064573539142206326251154922037 * (5076804681504124896804864 : Int) := rfl
  have hBridge49 : ((q11EdgeS002G012082F00LogY * q11EdgeS002G012082F00LogP6) / ((1 : Rat) - (q11EdgeS002G012082F00LogY ^ 2))) = N3.frac (40384894932570261970364205334360173625109917993719535167149135300472288094903212943448987911720359089837307807629290975772820931290283203125) (38703612089926808862846022512771372477000586726125930921510395288026453421077483429212377225468235358125439860400766333905822205159551009391338398254949426266112) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (38703612089926808862846022512771372477000586726125930921510395288026453421077483429212377225468235358125439860400766333905822205159551009391338398254949426266112 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (19351806044963404431423011256385686238500293363062965460755197644013226710538741714606188612734117679062719930200383166952911102579775504695669199127474713133056 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (40384894932570261970364205334360173625109917993719535167149135300472288094903212943448987911720359089837307807629290975772820931290283203125 : Int) * (19351806044963404431423011256385686238500293363062965460755197644013226710538741714606188612734117679062719930200383166952911102579775504695669199127474713133056 : Int) = (40384894932570261970364205334360173625109917993719535167149135300472288094903212943448987911720359089837307807629290975772820931290283203125 : Int) * 1 * 38703612089926808862846022512771372477000586726125930921510395288026453421077483429212377225468235358125439860400766333905822205159551009391338398254949426266112 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS002G012082F00LogY * q11EdgeS002G012082F00LogP6) / ((1 : Rat) - (q11EdgeS002G012082F00LogY ^ 2)))) = N3.frac (40384894932570261970364205334360173625109917993719535167149135300472288094903212943448987911720359089837307807629290975772820931290283203125) (19351806044963404431423011256385686238500293363062965460755197644013226710538741714606188612734117679062719930200383166952911102579775504695669199127474713133056) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge60 : (q11EdgeS002G012082F00LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS002G012082F00LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS002G012082F00LogK : Rat) = N3.frac (3) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (3 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS002G012082F00LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((577165869971 : Int) * 1099511627776 - (1154331739941 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS002G012082F00LogUp - q11EdgeS002G012082F00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1154331739941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1154331739941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1154331739941 : Int) = (1 : Int) * 1099511627776 * (1154331739941 : Int) := rfl
  have hBridge76 : ((q11EdgeS002G012082F00LogUp - q11EdgeS002G012082F00LogDown) / q11EdgeS002G012082F00LogDown) = N3.frac (1) (1154331739941) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (754738036478396448017177310463638236358441332242310619714458209450563063630535177882023077716531094318878675874780395367117936971156265367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (19351806044963404431423011256385686238500293363062965460755197644013226710538741714606188612734117679062719930200383166952911102579775504695669199127474713133056 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (638609599483792346236959371460727645870509680981077860204921522252436481447778476582004224220225883409069757696612644509446066385132591654957083571206665533390848 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((36722148929702948588030498126688096208705687342106370020339359739956277312511033268711410836879161482195243265558913393837439540664023080 : Int) * 19351806044963404431423011256385686238500293363062965460755197644013226710538741714606188612734117679062719930200383166952911102579775504695669199127474713133056 - (40384894932570261970364205334360173625109917993719535167149135300472288094903212943448987911720359089837307807629290975772820931290283203125 : Int) * 754738036478396448017177310463638236358441332242310619714458209450563063630535177882023077716531094318878675874780395367117936971156265367) * (638609599483792346236959371460727645870509680981077860204921522252436481447778476582004224220225883409069757696612644509446066385132591654957083571206665533390848 : Int) = (31071862933534603143809785034612266952417447327235865022379457919659117074342841425950710276714996434050655129765896464911650423236519687799022380034688646340395 : Int) * 754738036478396448017177310463638236358441332242310619714458209450563063630535177882023077716531094318878675874780395367117936971156265367 * 19351806044963404431423011256385686238500293363062965460755197644013226710538741714606188612734117679062719930200383166952911102579775504695669199127474713133056 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS002G012082F00LogY * q11EdgeS002G012082F00LogH0)) - ((2 : Rat) * ((q11EdgeS002G012082F00LogY * q11EdgeS002G012082F00LogP6) / ((1 : Rat) - (q11EdgeS002G012082F00LogY ^ 2))))) = N3.frac (31071862933534603143809785034612266952417447327235865022379457919659117074342841425950710276714996434050655129765896464911650423236519687799022380034688646340395) (638609599483792346236959371460727645870509680981077860204921522252436481447778476582004224220225883409069757696612644509446066385132591654957083571206665533390848) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS002G012082F00LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (638609599483792346236959371460727645870509680981077860204921522252436481447778476582004224220225883409069757696612644509446066385132591654957083571206665533390848 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (304512786619087384336929021578182051596884575357951097586117516638010254596604574481012451276886884407553557251268694166873009865347190692404310021975834624000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((31071862933534603143809785034612266952417447327235865022379457919659117074342841425950710276714996434050655129765896464911650423236519687799022380034688646340395 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 638609599483792346236959371460727645870509680981077860204921522252436481447778476582004224220225883409069757696612644509446066385132591654957083571206665533390848) * (304512786619087384336929021578182051596884575357951097586117516638010254596604574481012451276886884407553557251268694166873009865347190692404310021975834624000000000000000000000 : Int) = (648032757289721638670855251175418684465155449735747698976582046220421343431388061288706211169565457483793928884128638992217863360399284671241714498363278230555206508382808296999 : Int) * 638609599483792346236959371460727645870509680981077860204921522252436481447778476582004224220225883409069757696612644509446066385132591654957083571206665533390848 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS002G012082F00LogY * q11EdgeS002G012082F00LogH0)) - ((2 : Rat) * ((q11EdgeS002G012082F00LogY * q11EdgeS002G012082F00LogP6) / ((1 : Rat) - (q11EdgeS002G012082F00LogY ^ 2))))) + ((q11EdgeS002G012082F00LogK : Rat) * L2.lo)) = N3.frac (648032757289721638670855251175418684465155449735747698976582046220421343431388061288706211169565457483793928884128638992217863360399284671241714498363278230555206508382808296999) (304512786619087384336929021578182051596884575357951097586117516638010254596604574481012451276886884407553557251268694166873009865347190692404310021975834624000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (754738036478396448017177310463638236358441332242310619714458209450563063630535177882023077716531094318878675874780395367117936971156265367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (19351806044963404431423011256385686238500293363062965460755197644013226710538741714606188612734117679062719930200383166952911102579775504695669199127474713133056 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (638609599483792346236959371460727645870509680981077860204921522252436481447778476582004224220225883409069757696612644509446066385132591654957083571206665533390848 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((36722148929702948588030498126688096208705687342106370020339359739956277312511033268711410836879161482195243265558913393837439540664023080 : Int) * 19351806044963404431423011256385686238500293363062965460755197644013226710538741714606188612734117679062719930200383166952911102579775504695669199127474713133056 + (40384894932570261970364205334360173625109917993719535167149135300472288094903212943448987911720359089837307807629290975772820931290283203125 : Int) * 754738036478396448017177310463638236358441332242310619714458209450563063630535177882023077716531094318878675874780395367117936971156265367) * (638609599483792346236959371460727645870509680981077860204921522252436481447778476582004224220225883409069757696612644509446066385132591654957083571206665533390848 : Int) = (31071862933534603146475188100161904242461484879303636481636712507244606395374684355781881290978608488318288331939440164840912738540052892200028561499847337746645 : Int) * 754738036478396448017177310463638236358441332242310619714458209450563063630535177882023077716531094318878675874780395367117936971156265367 * 19351806044963404431423011256385686238500293363062965460755197644013226710538741714606188612734117679062719930200383166952911102579775504695669199127474713133056 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS002G012082F00LogY * q11EdgeS002G012082F00LogH0)) + ((2 : Rat) * ((q11EdgeS002G012082F00LogY * q11EdgeS002G012082F00LogP6) / ((1 : Rat) - (q11EdgeS002G012082F00LogY ^ 2))))) = N3.frac (31071862933534603146475188100161904242461484879303636481636712507244606395374684355781881290978608488318288331939440164840912738540052892200028561499847337746645) (638609599483792346236959371460727645870509680981077860204921522252436481447778476582004224220225883409069757696612644509446066385132591654957083571206665533390848) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (638609599483792346236959371460727645870509680981077860204921522252436481447778476582004224220225883409069757696612644509446066385132591654957083571206665533390848 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1154331739941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (638609599483792346236959371460727645870509680981077860204921522252436481447778476582004224220225883409069757696612644509446066385132591654957083571206665533390848 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((31071862933534603146475188100161904242461484879303636481636712507244606395374684355781881290978608488318288331939440164840912738540052892200028561499847337746645 : Int) * 1154331739941 + (1 : Int) * 638609599483792346236959371460727645870509680981077860204921522252436481447778476582004224220225883409069757696612644509446066385132591654957083571206665533390848) * (638609599483792346236959371460727645870509680981077860204921522252436481447778476582004224220225883409069757696612644509446066385132591654957083571206665533390848 : Int) = (31071862934087831977830403930306986370619277275648745585511339828272376570171294316243315422772670425830355303018552750786336267377808020189977225829534793769173 : Int) * 638609599483792346236959371460727645870509680981077860204921522252436481447778476582004224220225883409069757696612644509446066385132591654957083571206665533390848 * 1154331739941 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS002G012082F00LogY * q11EdgeS002G012082F00LogH0)) + ((2 : Rat) * ((q11EdgeS002G012082F00LogY * q11EdgeS002G012082F00LogP6) / ((1 : Rat) - (q11EdgeS002G012082F00LogY ^ 2))))) + ((q11EdgeS002G012082F00LogUp - q11EdgeS002G012082F00LogDown) / q11EdgeS002G012082F00LogDown)) = N3.frac (31071862934087831977830403930306986370619277275648745585511339828272376570171294316243315422772670425830355303018552750786336267377808020189977225829534793769173) (638609599483792346236959371460727645870509680981077860204921522252436481447778476582004224220225883409069757696612644509446066385132591654957083571206665533390848) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS002G012082F00LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (638609599483792346236959371460727645870509680981077860204921522252436481447778476582004224220225883409069757696612644509446066385132591654957083571206665533390848 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (304512786619087384336929021578182051596884575357951097586117516638010254596604574481012451276886884407553557251268694166873009865347190692404310021975834624000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((31071862934087831977830403930306986370619277275648745585511339828272376570171294316243315422772670425830355303018552750786336267377808020189977225829534793769173 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 638609599483792346236959371460727645870509680981077860204921522252436481447778476582004224220225883409069757696612644509446066385132591654957083571206665533390848) * (304512786619087384336929021578182051596884575357951097586117516638010254596604574481012451276886884407553557251268694166873009865347190692404310021975834624000000000000000000000 : Int) = (648032757289985438736819209769810553274337000745304976417961312459376122615940834505454408052958272797860678860245455482439790582284549194709394974051375193671685071078130332121 : Int) * 638609599483792346236959371460727645870509680981077860204921522252436481447778476582004224220225883409069757696612644509446066385132591654957083571206665533390848 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS002G012082F00LogY * q11EdgeS002G012082F00LogH0)) + ((2 : Rat) * ((q11EdgeS002G012082F00LogY * q11EdgeS002G012082F00LogP6) / ((1 : Rat) - (q11EdgeS002G012082F00LogY ^ 2))))) + ((q11EdgeS002G012082F00LogUp - q11EdgeS002G012082F00LogDown) / q11EdgeS002G012082F00LogDown)) + ((q11EdgeS002G012082F00LogK : Rat) * L2.hi)) = N3.frac (648032757289985438736819209769810553274337000745304976417961312459376122615940834505454408052958272797860678860245455482439790582284549194709394974051375193671685071078130332121) (304512786619087384336929021578182051596884575357951097586117516638010254596604574481012451276886884407553557251268694166873009865347190692404310021975834624000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (304512786619087384336929021578182051596884575357951097586117516638010254596604574481012451276886884407553557251268694166873009865347190692404310021975834624000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (2339867431284 : Int) * 304512786619087384336929021578182051596884575357951097586117516638010254596604574481012451276886884407553557251268694166873009865347190692404310021975834624000000000000000000000 ≤ (648032757289721638670855251175418684465155449735747698976582046220421343431388061288706211169565457483793928884128638992217863360399284671241714498363278230555206508382808296999 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 254564016141601008789690226092130891979142024070968310294153709010213319507756727220988849656209715351951979386783099557845015921196262157493583080472151047810939967528945844224 rfl
  have hInt114 : (648032757289721638670855251175418684465155449735747698976582046220421343431388061288706211169565457483793928884128638992217863360399284671241714498363278230555206508382808296999 : Int) * 1099511627776 < ((2339867431284 : Int)+1) * 304512786619087384336929021578182051596884575357951097586117516638010254596604574481012451276886884407553557251268694166873009865347190692404310021975834624000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 49948770477486375547238795486051159617742551286982787291963807627796935088847847260023601620677169055601577864485594609027993944150928534910726941503683576189060032471054155775 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS002G012082F00LogY * q11EdgeS002G012082F00LogH0)) - ((2 : Rat) * ((q11EdgeS002G012082F00LogY * q11EdgeS002G012082F00LogP6) / ((1 : Rat) - (q11EdgeS002G012082F00LogY ^ 2))))) + ((q11EdgeS002G012082F00LogK : Rat) * L2.lo))) = N3.frac (2339867431284) 1099511627776 := root129_rdn_cert (2339867431284 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (304512786619087384336929021578182051596884575357951097586117516638010254596604574481012451276886884407553557251268694166873009865347190692404310021975834624000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((2339867431286 : Int)-1) * 304512786619087384336929021578182051596884575357951097586117516638010254596604574481012451276886884407553557251268694166873009865347190692404310021975834624000000000000000000000 < (648032757289985438736819209769810553274337000745304976417961312459376122615940834505454408052958272797860678860245455482439790582284549194709394974051375193671685071078130332121 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 240102469457961913121229823715798725208955701390778653677686834434464659032937773512140825972195767502608444826504792613844733762143383415962758642417894781953340745040208592895 rfl
  have hInt118 : (648032757289985438736819209769810553274337000745304976417961312459376122615940834505454408052958272797860678860245455482439790582284549194709394974051375193671685071078130332121 : Int) * 1099511627776 ≤ (2339867431286 : Int) * 304512786619087384336929021578182051596884575357951097586117516638010254596604574481012451276886884407553557251268694166873009865347190692404310021975834624000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 64410317161125471215699197862383326387928873967172443908430682203545595563666800968871625304691116904945112424763901553028276103203807276441551379557939842046659254959791407104 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS002G012082F00LogY * q11EdgeS002G012082F00LogH0)) + ((2 : Rat) * ((q11EdgeS002G012082F00LogY * q11EdgeS002G012082F00LogP6) / ((1 : Rat) - (q11EdgeS002G012082F00LogY ^ 2))))) + ((q11EdgeS002G012082F00LogUp - q11EdgeS002G012082F00LogDown) / q11EdgeS002G012082F00LogDown)) + ((q11EdgeS002G012082F00LogK : Rat) * L2.hi))) = N3.frac (2339867431286) 1099511627776 := root129_rup_cert (2339867431286 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS002G012082F00LogPositive.lo = N3.frac (584966857821) (274877906944) := rfl
  have hBridge121 : q11EdgeS002G012082F00LogPositive.hi = N3.frac (1169933715643) (549755813888) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (2339867431284 : Int) * 274877906944 = (584966857821 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS002G012082F00LogY * q11EdgeS002G012082F00LogH0)) - ((2 : Rat) * ((q11EdgeS002G012082F00LogY * q11EdgeS002G012082F00LogP6) / ((1 : Rat) - (q11EdgeS002G012082F00LogY ^ 2))))) + ((q11EdgeS002G012082F00LogK : Rat) * L2.lo))) = q11EdgeS002G012082F00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (2339867431286 : Int) * 549755813888 = (1169933715643 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS002G012082F00LogY * q11EdgeS002G012082F00LogH0)) + ((2 : Rat) * ((q11EdgeS002G012082F00LogY * q11EdgeS002G012082F00LogP6) / ((1 : Rat) - (q11EdgeS002G012082F00LogY ^ 2))))) + ((q11EdgeS002G012082F00LogUp - q11EdgeS002G012082F00LogDown) / q11EdgeS002G012082F00LogDown)) + ((q11EdgeS002G012082F00LogK : Rat) * L2.hi))) = q11EdgeS002G012082F00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS002G012082F00LogValue : QI := ⟨((584966857821 : Rat) / 274877906944), ((1169933715643 : Rat) / 549755813888)⟩
theorem q11EdgeS002G012082F00LogValue_exact : logI q11EdgeS002G012082F00LogArgument = q11EdgeS002G012082F00LogValue := by
  refine q11LogI082_exact q11EdgeS002G012082F00LogArgument q11EdgeS002G012082F00LogK q11EdgeS002G012082F00LogPositive q11EdgeS002G012082F00LogValue q11EdgeS002G012082F00LogK_exact q11EdgeS002G012082F00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G012082F00LogArgument = N3.frac (13256121343730460384516671798561832848139001) (1578322228818132263465305328127000025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1578322228818132263465305328127000025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1578322228818132263465305328127000024999999 rfl
  have hInt7 : (0 : Int) * 1578322228818132263465305328127000025000000 < (13256121343730460384516671798561832848139001 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13256121343730460384516671798561832848139000 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G012082F00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G012082F00LogPositive.lo = N3.frac (584966857821) (274877906944) := rfl
  have hBridge10 : q11EdgeS002G012082F00LogPositive.hi = N3.frac (1169933715643) (549755813888) := rfl
  have hBridge11 : q11EdgeS002G012082F00LogValue.lo = N3.frac (584966857821) (274877906944) := rfl
  have hBridge12 : q11EdgeS002G012082F00LogValue.hi = N3.frac (1169933715643) (549755813888) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (584966857821 : Int) * 274877906944 = (584966857821 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS002G012082F00LogPositive.lo = q11EdgeS002G012082F00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1169933715643 : Int) * 549755813888 = (1169933715643 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS002G012082F00LogPositive.hi = q11EdgeS002G012082F00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G012082F00AtanMagnitude : Rat := ((3635208269976883944501 : Rat) / 203426098675000000000)
def q11EdgeS002G012082F00AtanReduced : Rat := ((203426098675000000000 : Rat) / 3635208269976883944501)
def q11EdgeS002G012082F00AtanRatio : Rat := ((203426098675000000000 : Rat) / 3635208269976883944501)
def q11EdgeS002G012082F00AtanDown : Rat := ((3845538967 : Rat) / 68719476736)
def q11EdgeS002G012082F00AtanUp : Rat := ((61528623473 : Rat) / 1099511627776)
def q11EdgeS002G012082F00AtanIndex : Nat := 0
theorem q11EdgeS002G012082F00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G012082F00AtanArgument = q11EdgeS002G012082F00AtanMagnitude := by
  have hBridge1 : q11EdgeS002G012082F00AtanArgument = N3.frac (3635208269976883944501) (203426098675000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (203426098675000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 203426098674999999999 rfl
  have hInt5 : (0 : Int) * 203426098675000000000 ≤ (3635208269976883944501 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3635208269976883944501 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G012082F00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G012082F00AtanMagnitude = N3.frac (3635208269976883944501) (203426098675000000000) := rfl
  have hInt8 : (203426098675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (203426098675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3635208269976883944501 : Int) * 203426098675000000000 = (3635208269976883944501 : Int) * 203426098675000000000 := rfl
  have hBridge11 : q11EdgeS002G012082F00AtanArgument = q11EdgeS002G012082F00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G012082F00AtanReduced_exact : q11AtanPArg082 q11EdgeS002G012082F00AtanMagnitude = q11EdgeS002G012082F00AtanReduced := by
  have hBridge1 : q11EdgeS002G012082F00AtanMagnitude = N3.frac (3635208269976883944501) (203426098675000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (203426098675000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 203426098674999999999 rfl
  have hInt5 : (1 : Int) * 203426098675000000000 < (3635208269976883944501 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3431782171301883944500 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G012082F00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (203426098675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3635208269976883944501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3635208269976883944501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 203426098675000000000 * (3635208269976883944501 : Int) = (203426098675000000000 : Int) * 1 * (3635208269976883944501 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G012082F00AtanMagnitude) = N3.frac (203426098675000000000) (3635208269976883944501) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G012082F00AtanReduced = N3.frac (203426098675000000000) (3635208269976883944501) := rfl
  have hInt14 : (3635208269976883944501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3635208269976883944501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (203426098675000000000 : Int) * 3635208269976883944501 = (203426098675000000000 : Int) * 3635208269976883944501 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G012082F00AtanMagnitude) = q11EdgeS002G012082F00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G012082F00AtanIndex_exact : atIdx q11EdgeS002G012082F00AtanReduced = q11EdgeS002G012082F00AtanIndex := by
  have hBridge1 : q11EdgeS002G012082F00AtanReduced = N3.frac (203426098675000000000) (3635208269976883944501) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (3635208269976883944501 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3635208269976883944500 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (203426098675000000000 : Int) * 8 < (1 : Int) * 3635208269976883944501 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2007799480576883944500 rfl
  have hBridge13 : q11EdgeS002G012082F00AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G012082F00AtanIndex]
theorem q11EdgeS002G012082F00AtanRatio_exact : (q11EdgeS002G012082F00AtanReduced - (q11EdgeS002G012082F00AtanIndex : Rat) / 4) / (1 + q11EdgeS002G012082F00AtanReduced * ((q11EdgeS002G012082F00AtanIndex : Rat) / 4)) = q11EdgeS002G012082F00AtanRatio := by
  have hBridge1 : q11EdgeS002G012082F00AtanReduced = N3.frac (203426098675000000000) (3635208269976883944501) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G012082F00AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G012082F00AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G012082F00AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G012082F00AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (3635208269976883944501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3635208269976883944501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((203426098675000000000 : Int) * 1 - (0 : Int) * 3635208269976883944501) * (3635208269976883944501 : Int) = (203426098675000000000 : Int) * 3635208269976883944501 * 1 := rfl
  have hBridge16 : (q11EdgeS002G012082F00AtanReduced - ((q11EdgeS002G012082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (203426098675000000000) (3635208269976883944501) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (3635208269976883944501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (203426098675000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3635208269976883944501 * 1 := rfl
  have hBridge22 : (q11EdgeS002G012082F00AtanReduced * ((q11EdgeS002G012082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G012082F00AtanReduced * ((q11EdgeS002G012082F00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (3635208269976883944501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3635208269976883944501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (203426098675000000000 : Int) * 1 * (3635208269976883944501 : Int) = (203426098675000000000 : Int) * 3635208269976883944501 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G012082F00AtanReduced - ((q11EdgeS002G012082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G012082F00AtanReduced * ((q11EdgeS002G012082F00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (203426098675000000000) (3635208269976883944501) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G012082F00AtanRatio = N3.frac (203426098675000000000) (3635208269976883944501) := rfl
  have hInt35 : (3635208269976883944501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (3635208269976883944501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (203426098675000000000 : Int) * 3635208269976883944501 = (203426098675000000000 : Int) * 3635208269976883944501 := rfl
  have hBridge38 : ((q11EdgeS002G012082F00AtanReduced - ((q11EdgeS002G012082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G012082F00AtanReduced * ((q11EdgeS002G012082F00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G012082F00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G012082F00AtanDown_exact : rdn q11EdgeS002G012082F00AtanRatio = q11EdgeS002G012082F00AtanDown := by
  have hBridge1 : q11EdgeS002G012082F00AtanRatio = N3.frac (203426098675000000000) (3635208269976883944501) := rfl
  have hInt2 : 0 < (3635208269976883944501 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (61528623472 : Int) * 3635208269976883944501 ≤ (203426098675000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 562232431755826072528 rfl
  have hInt4 : (203426098675000000000 : Int) * 1099511627776 < ((61528623472 : Int)+1) * 3635208269976883944501 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3072975838221057871972 rfl
  have hBridge5 : (rdn q11EdgeS002G012082F00AtanRatio) = N3.frac (61528623472) 1099511627776 := root129_rdn_cert (61528623472 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G012082F00AtanDown = N3.frac (3845538967) (68719476736) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (61528623472 : Int) * 68719476736 = (3845538967 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G012082F00AtanRatio) = q11EdgeS002G012082F00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G012082F00AtanUp_exact : rup q11EdgeS002G012082F00AtanRatio = q11EdgeS002G012082F00AtanUp := by
  have hBridge1 : q11EdgeS002G012082F00AtanRatio = N3.frac (203426098675000000000) (3635208269976883944501) := rfl
  have hInt2 : 0 < (3635208269976883944501 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((61528623473 : Int)-1) * 3635208269976883944501 < (203426098675000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 562232431755826072527 rfl
  have hInt4 : (203426098675000000000 : Int) * 1099511627776 ≤ (61528623473 : Int) * 3635208269976883944501 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3072975838221057871973 rfl
  have hBridge5 : (rup q11EdgeS002G012082F00AtanRatio) = N3.frac (61528623473) 1099511627776 := root129_rup_cert (61528623473 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G012082F00AtanUp = N3.frac (61528623473) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (61528623473 : Int) * 1099511627776 = (61528623473 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G012082F00AtanRatio) = q11EdgeS002G012082F00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G012082F00AtanH0 : Rat := ((8129221525880314454905991326978417085001484535405434034648424735053147006606402963174546129893111646582232684373 : Rat) / (3465 * 2 ^ 360))
def q11EdgeS002G012082F00AtanH1 : Rat := ((573331484664255484473287811445516766179436332788670372040546443521900156262723915725495803 : Rat) / (3465 * 2 ^ 288))
def q11EdgeS002G012082F00AtanH2 : Rat := ((72818570041336664429814435712416862837600591429653342470335074861493 : Rat) / (3465 * 2 ^ 216))
def q11EdgeS002G012082F00AtanH3 : Rat := ((2202410244949015303818570513276814447577695519 : Rat) / (693 * 2 ^ 144))
def q11EdgeS002G012082F00AtanH4 : Rat := ((51812937782045658506855 : Rat) / (99 * 2 ^ 72))
def q11EdgeS002G012082F00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G012082F00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G012082F00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G012082F00AtanP1 : Rat := ((14788169946715427089 : Rat) / (1 * 2 ^ 72))
def q11EdgeS002G012082F00AtanP2 : Rat := ((218689970372937357668719970307675013921 : Rat) / (1 * 2 ^ 144))
def q11EdgeS002G012082F00AtanP3 : Rat := ((3234024447517159373314624107370256168715050187833535505969 : Rat) / (1 * 2 ^ 216))
def q11EdgeS002G012082F00AtanP4 : Rat := ((47825303141716219259985553234899445174778136441569645846665318931287543794241 : Rat) / (1 * 2 ^ 288))
def q11EdgeS002G012082F00AtanP5 : Rat := ((707248710612882689928485307951780251998627397812214240150756784059012003702421202559659853594449 : Rat) / (1 * 2 ^ 360))
def q11EdgeS002G012082F00AtanP6 : Rat := ((10458914127138667921856841389109097401849618815633837209123085385652496050771726517150820542107327572116996834628961 : Rat) / (1 * 2 ^ 432))
theorem q11EdgeS002G012082F00AtanH6_exact : hsum (-q11EdgeS002G012082F00AtanDown ^ 2) 6 0 = q11EdgeS002G012082F00AtanH6 := by
  have hBridge1 : q11EdgeS002G012082F00AtanDown = N3.frac (3845538967) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3845538967 : Int) * (3845538967 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (14788169946715427089 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS002G012082F00AtanDown * q11EdgeS002G012082F00AtanDown) = N3.frac (14788169946715427089) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G012082F00AtanDown ^ 2) = (q11EdgeS002G012082F00AtanDown * q11EdgeS002G012082F00AtanDown) := pow_two q11EdgeS002G012082F00AtanDown
  have hBridge8 : (q11EdgeS002G012082F00AtanDown ^ 2) = N3.frac (14788169946715427089) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G012082F00AtanDown ^ 2)) = N3.frac (-14788169946715427089) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14788169946715427089) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G012082F00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G012082F00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G012082F00AtanH5_exact : hsum (-q11EdgeS002G012082F00AtanDown ^ 2) 5 1 = q11EdgeS002G012082F00AtanH5 := by
  have hBridge1 : q11EdgeS002G012082F00AtanDown = N3.frac (3845538967) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3845538967 : Int) * (3845538967 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (14788169946715427089 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS002G012082F00AtanDown * q11EdgeS002G012082F00AtanDown) = N3.frac (14788169946715427089) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G012082F00AtanDown ^ 2) = (q11EdgeS002G012082F00AtanDown * q11EdgeS002G012082F00AtanDown) := pow_two q11EdgeS002G012082F00AtanDown
  have hBridge8 : (q11EdgeS002G012082F00AtanDown ^ 2) = N3.frac (14788169946715427089) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G012082F00AtanDown ^ 2)) = N3.frac (-14788169946715427089) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14788169946715427089) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G012082F00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G012082F00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-14788169946715427089 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G012082F00AtanDown ^ 2)) * q11EdgeS002G012082F00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G012082F00AtanDown ^ 2)) * q11EdgeS002G012082F00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G012082F00AtanDown ^ 2)) * q11EdgeS002G012082F00AtanH6)) = q11EdgeS002G012082F00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G012082F00AtanDown ^ 2) 5 0 q11EdgeS002G012082F00AtanH6 q11EdgeS002G012082F00AtanH5 q11EdgeS002G012082F00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_6c71379f3b087581 : q11EdgeS002G012082F00AtanH4 = N3.frac (51812937782045658506855) (((99 * 2 ^ 72 : Nat) : Int)) := by simp only [q11EdgeS002G012082F00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G012082F00AtanH4_exact : hsum (-q11EdgeS002G012082F00AtanDown ^ 2) 4 2 = q11EdgeS002G012082F00AtanH4 := by
  have hBridge1 : q11EdgeS002G012082F00AtanDown = N3.frac (3845538967) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3845538967 : Int) * (3845538967 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (14788169946715427089 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS002G012082F00AtanDown * q11EdgeS002G012082F00AtanDown) = N3.frac (14788169946715427089) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G012082F00AtanDown ^ 2) = (q11EdgeS002G012082F00AtanDown * q11EdgeS002G012082F00AtanDown) := pow_two q11EdgeS002G012082F00AtanDown
  have hBridge8 : (q11EdgeS002G012082F00AtanDown ^ 2) = N3.frac (14788169946715427089) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G012082F00AtanDown ^ 2)) = N3.frac (-14788169946715427089) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14788169946715427089) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G012082F00AtanH4 = N3.frac (51812937782045658506855) (((99 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_6c71379f3b087581
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G012082F00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-14788169946715427089 : Int) * (1 : Int) * (((11 * 2 ^ 72 : Nat) : Int) : Int) = (-14788169946715427089 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G012082F00AtanDown ^ 2)) * q11EdgeS002G012082F00AtanH5) = N3.frac (-14788169946715427089) (((11 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 72 : Nat) : Int) + (-14788169946715427089 : Int) * 9) * (((99 * 2 ^ 72 : Nat) : Int) : Int) = (51812937782045658506855 : Int) * 9 * ((11 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G012082F00AtanDown ^ 2)) * q11EdgeS002G012082F00AtanH5)) = N3.frac (51812937782045658506855) (((99 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (51812937782045658506855 : Int) * ((99 * 2 ^ 72 : Nat) : Int) = (51812937782045658506855 : Int) * ((99 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G012082F00AtanDown ^ 2)) * q11EdgeS002G012082F00AtanH5)) = q11EdgeS002G012082F00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G012082F00AtanDown ^ 2) 4 1 q11EdgeS002G012082F00AtanH5 q11EdgeS002G012082F00AtanH4 q11EdgeS002G012082F00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_5c9f0c820b7753e5 : q11EdgeS002G012082F00AtanH3 = N3.frac (2202410244949015303818570513276814447577695519) (((693 * 2 ^ 144 : Nat) : Int)) := by simp only [q11EdgeS002G012082F00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G012082F00AtanH3_exact : hsum (-q11EdgeS002G012082F00AtanDown ^ 2) 3 3 = q11EdgeS002G012082F00AtanH3 := by
  have hBridge1 : q11EdgeS002G012082F00AtanDown = N3.frac (3845538967) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3845538967 : Int) * (3845538967 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (14788169946715427089 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS002G012082F00AtanDown * q11EdgeS002G012082F00AtanDown) = N3.frac (14788169946715427089) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G012082F00AtanDown ^ 2) = (q11EdgeS002G012082F00AtanDown * q11EdgeS002G012082F00AtanDown) := pow_two q11EdgeS002G012082F00AtanDown
  have hBridge8 : (q11EdgeS002G012082F00AtanDown ^ 2) = N3.frac (14788169946715427089) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G012082F00AtanDown ^ 2)) = N3.frac (-14788169946715427089) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14788169946715427089) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G012082F00AtanH3 = N3.frac (2202410244949015303818570513276814447577695519) (((693 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_5c9f0c820b7753e5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G012082F00AtanH4 = N3.frac (51812937782045658506855) (((99 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_6c71379f3b087581
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-14788169946715427089 : Int) * (51812937782045658506855 : Int) * (((99 * 2 ^ 144 : Nat) : Int) : Int) = (-766218529359483884780799387910477359195095 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((99 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G012082F00AtanDown ^ 2)) * q11EdgeS002G012082F00AtanH4) = N3.frac (-766218529359483884780799387910477359195095) (((99 * 2 ^ 144 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 144 : Nat) : Int) + (-766218529359483884780799387910477359195095 : Int) * 7) * (((693 * 2 ^ 144 : Nat) : Int) : Int) = (2202410244949015303818570513276814447577695519 : Int) * 7 * ((99 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G012082F00AtanDown ^ 2)) * q11EdgeS002G012082F00AtanH4)) = N3.frac (2202410244949015303818570513276814447577695519) (((693 * 2 ^ 144 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (2202410244949015303818570513276814447577695519 : Int) * ((693 * 2 ^ 144 : Nat) : Int) = (2202410244949015303818570513276814447577695519 : Int) * ((693 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G012082F00AtanDown ^ 2)) * q11EdgeS002G012082F00AtanH4)) = q11EdgeS002G012082F00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G012082F00AtanDown ^ 2) 3 2 q11EdgeS002G012082F00AtanH4 q11EdgeS002G012082F00AtanH3 q11EdgeS002G012082F00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_0d3b152622f7e973 : q11EdgeS002G012082F00AtanH2 = N3.frac (72818570041336664429814435712416862837600591429653342470335074861493) (((3465 * 2 ^ 216 : Nat) : Int)) := by simp only [q11EdgeS002G012082F00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G012082F00AtanH2_exact : hsum (-q11EdgeS002G012082F00AtanDown ^ 2) 2 4 = q11EdgeS002G012082F00AtanH2 := by
  have hBridge1 : q11EdgeS002G012082F00AtanDown = N3.frac (3845538967) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3845538967 : Int) * (3845538967 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (14788169946715427089 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS002G012082F00AtanDown * q11EdgeS002G012082F00AtanDown) = N3.frac (14788169946715427089) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G012082F00AtanDown ^ 2) = (q11EdgeS002G012082F00AtanDown * q11EdgeS002G012082F00AtanDown) := pow_two q11EdgeS002G012082F00AtanDown
  have hBridge8 : (q11EdgeS002G012082F00AtanDown ^ 2) = N3.frac (14788169946715427089) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G012082F00AtanDown ^ 2)) = N3.frac (-14788169946715427089) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14788169946715427089) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G012082F00AtanH2 = N3.frac (72818570041336664429814435712416862837600591429653342470335074861493) (((3465 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_0d3b152622f7e973
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G012082F00AtanH3 = N3.frac (2202410244949015303818570513276814447577695519) (((693 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_5c9f0c820b7753e5
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-14788169946715427089 : Int) * (2202410244949015303818570513276814447577695519 : Int) * (((693 * 2 ^ 216 : Nat) : Int) : Int) = (-32569616994693190368551494473349351878741936585438325780486514191 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((693 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G012082F00AtanDown ^ 2)) * q11EdgeS002G012082F00AtanH3) = N3.frac (-32569616994693190368551494473349351878741936585438325780486514191) (((693 * 2 ^ 216 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 216 : Nat) : Int) + (-32569616994693190368551494473349351878741936585438325780486514191 : Int) * 5) * (((3465 * 2 ^ 216 : Nat) : Int) : Int) = (72818570041336664429814435712416862837600591429653342470335074861493 : Int) * 5 * ((693 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G012082F00AtanDown ^ 2)) * q11EdgeS002G012082F00AtanH3)) = N3.frac (72818570041336664429814435712416862837600591429653342470335074861493) (((3465 * 2 ^ 216 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (72818570041336664429814435712416862837600591429653342470335074861493 : Int) * ((3465 * 2 ^ 216 : Nat) : Int) = (72818570041336664429814435712416862837600591429653342470335074861493 : Int) * ((3465 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G012082F00AtanDown ^ 2)) * q11EdgeS002G012082F00AtanH3)) = q11EdgeS002G012082F00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G012082F00AtanDown ^ 2) 2 3 q11EdgeS002G012082F00AtanH3 q11EdgeS002G012082F00AtanH2 q11EdgeS002G012082F00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_87c0da3820309696 : q11EdgeS002G012082F00AtanH1 = N3.frac (573331484664255484473287811445516766179436332788670372040546443521900156262723915725495803) (((3465 * 2 ^ 288 : Nat) : Int)) := by simp only [q11EdgeS002G012082F00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G012082F00AtanH1_exact : hsum (-q11EdgeS002G012082F00AtanDown ^ 2) 1 5 = q11EdgeS002G012082F00AtanH1 := by
  have hBridge1 : q11EdgeS002G012082F00AtanDown = N3.frac (3845538967) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3845538967 : Int) * (3845538967 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (14788169946715427089 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS002G012082F00AtanDown * q11EdgeS002G012082F00AtanDown) = N3.frac (14788169946715427089) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G012082F00AtanDown ^ 2) = (q11EdgeS002G012082F00AtanDown * q11EdgeS002G012082F00AtanDown) := pow_two q11EdgeS002G012082F00AtanDown
  have hBridge8 : (q11EdgeS002G012082F00AtanDown ^ 2) = N3.frac (14788169946715427089) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G012082F00AtanDown ^ 2)) = N3.frac (-14788169946715427089) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14788169946715427089) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G012082F00AtanH1 = N3.frac (573331484664255484473287811445516766179436332788670372040546443521900156262723915725495803) (((3465 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_87c0da3820309696
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G012082F00AtanH2 = N3.frac (72818570041336664429814435712416862837600591429653342470335074861493) (((3465 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_0d3b152622f7e973
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-14788169946715427089 : Int) * (72818570041336664429814435712416862837600591429653342470335074861493 : Int) * (((3465 * 2 ^ 288 : Nat) : Int) : Int) = (-1076853389048087216178685164061304136590521382266241603189449789699062786752133015183877 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((3465 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G012082F00AtanDown ^ 2)) * q11EdgeS002G012082F00AtanH2) = N3.frac (-1076853389048087216178685164061304136590521382266241603189449789699062786752133015183877) (((3465 * 2 ^ 288 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 288 : Nat) : Int) + (-1076853389048087216178685164061304136590521382266241603189449789699062786752133015183877 : Int) * 3) * (((3465 * 2 ^ 288 : Nat) : Int) : Int) = (573331484664255484473287811445516766179436332788670372040546443521900156262723915725495803 : Int) * 3 * ((3465 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G012082F00AtanDown ^ 2)) * q11EdgeS002G012082F00AtanH2)) = N3.frac (573331484664255484473287811445516766179436332788670372040546443521900156262723915725495803) (((3465 * 2 ^ 288 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (573331484664255484473287811445516766179436332788670372040546443521900156262723915725495803 : Int) * ((3465 * 2 ^ 288 : Nat) : Int) = (573331484664255484473287811445516766179436332788670372040546443521900156262723915725495803 : Int) * ((3465 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G012082F00AtanDown ^ 2)) * q11EdgeS002G012082F00AtanH2)) = q11EdgeS002G012082F00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G012082F00AtanDown ^ 2) 1 4 q11EdgeS002G012082F00AtanH2 q11EdgeS002G012082F00AtanH1 q11EdgeS002G012082F00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_afb350617b7d3cda : q11EdgeS002G012082F00AtanH0 = N3.frac (8129221525880314454905991326978417085001484535405434034648424735053147006606402963174546129893111646582232684373) (((3465 * 2 ^ 360 : Nat) : Int)) := by simp only [q11EdgeS002G012082F00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G012082F00AtanH0_exact : hsum (-q11EdgeS002G012082F00AtanDown ^ 2) 0 6 = q11EdgeS002G012082F00AtanH0 := by
  have hBridge1 : q11EdgeS002G012082F00AtanDown = N3.frac (3845538967) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3845538967 : Int) * (3845538967 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (14788169946715427089 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS002G012082F00AtanDown * q11EdgeS002G012082F00AtanDown) = N3.frac (14788169946715427089) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G012082F00AtanDown ^ 2) = (q11EdgeS002G012082F00AtanDown * q11EdgeS002G012082F00AtanDown) := pow_two q11EdgeS002G012082F00AtanDown
  have hBridge8 : (q11EdgeS002G012082F00AtanDown ^ 2) = N3.frac (14788169946715427089) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G012082F00AtanDown ^ 2)) = N3.frac (-14788169946715427089) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14788169946715427089) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G012082F00AtanH0 = N3.frac (8129221525880314454905991326978417085001484535405434034648424735053147006606402963174546129893111646582232684373) (((3465 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_afb350617b7d3cda
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G012082F00AtanH1 = N3.frac (573331484664255484473287811445516766179436332788670372040546443521900156262723915725495803) (((3465 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_87c0da3820309696
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-14788169946715427089 : Int) * (573331484664255484473287811445516766179436332788670372040546443521900156262723915725495803 : Int) * (((3465 * 2 ^ 360 : Nat) : Int) : Int) = (-8478523431017679731058940896635714855255496561894317352338481305957265415715293427170899510111909423422007467 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((3465 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G012082F00AtanDown ^ 2)) * q11EdgeS002G012082F00AtanH1) = N3.frac (-8478523431017679731058940896635714855255496561894317352338481305957265415715293427170899510111909423422007467) (((3465 * 2 ^ 360 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 360 : Nat) : Int) + (-8478523431017679731058940896635714855255496561894317352338481305957265415715293427170899510111909423422007467 : Int) * 1) * (((3465 * 2 ^ 360 : Nat) : Int) : Int) = (8129221525880314454905991326978417085001484535405434034648424735053147006606402963174546129893111646582232684373 : Int) * 1 * ((3465 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G012082F00AtanDown ^ 2)) * q11EdgeS002G012082F00AtanH1)) = N3.frac (8129221525880314454905991326978417085001484535405434034648424735053147006606402963174546129893111646582232684373) (((3465 * 2 ^ 360 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8129221525880314454905991326978417085001484535405434034648424735053147006606402963174546129893111646582232684373 : Int) * ((3465 * 2 ^ 360 : Nat) : Int) = (8129221525880314454905991326978417085001484535405434034648424735053147006606402963174546129893111646582232684373 : Int) * ((3465 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G012082F00AtanDown ^ 2)) * q11EdgeS002G012082F00AtanH1)) = q11EdgeS002G012082F00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G012082F00AtanDown ^ 2) 0 5 q11EdgeS002G012082F00AtanH1 q11EdgeS002G012082F00AtanH0 q11EdgeS002G012082F00AtanH1_exact hBridge33
theorem q11EdgeS002G012082F00AtanP0_exact : (q11EdgeS002G012082F00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G012082F00AtanP0 := by
  have hBridge1 : q11EdgeS002G012082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G012082F00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_5f3513be63e694ae : q11EdgeS002G012082F00AtanP1 = N3.frac (14788169946715427089) (((1 * 2 ^ 72 : Nat) : Int)) := by simp only [q11EdgeS002G012082F00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G012082F00AtanP1_exact : (q11EdgeS002G012082F00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G012082F00AtanP1 := by
  have hBridge1 : q11EdgeS002G012082F00AtanP1 = N3.frac (14788169946715427089) (((1 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_5f3513be63e694ae
  have hBridge2 : q11EdgeS002G012082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G012082F00AtanDown = N3.frac (3845538967) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3845538967 : Int) * (3845538967 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (14788169946715427089 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS002G012082F00AtanDown * q11EdgeS002G012082F00AtanDown) = N3.frac (14788169946715427089) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G012082F00AtanDown ^ 2) = (q11EdgeS002G012082F00AtanDown * q11EdgeS002G012082F00AtanDown) := pow_two q11EdgeS002G012082F00AtanDown
  have hBridge10 : (q11EdgeS002G012082F00AtanDown ^ 2) = N3.frac (14788169946715427089) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (14788169946715427089 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (14788169946715427089 : Int) * 1 * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G012082F00AtanP0 * (q11EdgeS002G012082F00AtanDown ^ 2)) = N3.frac (14788169946715427089) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (14788169946715427089 : Int) * ((1 * 2 ^ 72 : Nat) : Int) = (14788169946715427089 : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G012082F00AtanP0 * (q11EdgeS002G012082F00AtanDown ^ 2)) = q11EdgeS002G012082F00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G012082F00AtanDown ^ 2) 0 q11EdgeS002G012082F00AtanP0 q11EdgeS002G012082F00AtanP1 q11EdgeS002G012082F00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_bb32b248b316dda2 : q11EdgeS002G012082F00AtanP2 = N3.frac (218689970372937357668719970307675013921) (((1 * 2 ^ 144 : Nat) : Int)) := by simp only [q11EdgeS002G012082F00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G012082F00AtanP2_exact : (q11EdgeS002G012082F00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G012082F00AtanP2 := by
  have hBridge1 : q11EdgeS002G012082F00AtanP2 = N3.frac (218689970372937357668719970307675013921) (((1 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_bb32b248b316dda2
  have hBridge2 : q11EdgeS002G012082F00AtanP1 = N3.frac (14788169946715427089) (((1 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_5f3513be63e694ae
  have hBridge3 : q11EdgeS002G012082F00AtanDown = N3.frac (3845538967) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3845538967 : Int) * (3845538967 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (14788169946715427089 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS002G012082F00AtanDown * q11EdgeS002G012082F00AtanDown) = N3.frac (14788169946715427089) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G012082F00AtanDown ^ 2) = (q11EdgeS002G012082F00AtanDown * q11EdgeS002G012082F00AtanDown) := pow_two q11EdgeS002G012082F00AtanDown
  have hBridge10 : (q11EdgeS002G012082F00AtanDown ^ 2) = N3.frac (14788169946715427089) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (14788169946715427089 : Int) * (14788169946715427089 : Int) * (((1 * 2 ^ 144 : Nat) : Int) : Int) = (218689970372937357668719970307675013921 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G012082F00AtanP1 * (q11EdgeS002G012082F00AtanDown ^ 2)) = N3.frac (218689970372937357668719970307675013921) (((1 * 2 ^ 144 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (218689970372937357668719970307675013921 : Int) * ((1 * 2 ^ 144 : Nat) : Int) = (218689970372937357668719970307675013921 : Int) * ((1 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G012082F00AtanP1 * (q11EdgeS002G012082F00AtanDown ^ 2)) = q11EdgeS002G012082F00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G012082F00AtanDown ^ 2) 1 q11EdgeS002G012082F00AtanP1 q11EdgeS002G012082F00AtanP2 q11EdgeS002G012082F00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_ef134af80d1ba26b : q11EdgeS002G012082F00AtanP3 = N3.frac (3234024447517159373314624107370256168715050187833535505969) (((1 * 2 ^ 216 : Nat) : Int)) := by simp only [q11EdgeS002G012082F00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G012082F00AtanP3_exact : (q11EdgeS002G012082F00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G012082F00AtanP3 := by
  have hBridge1 : q11EdgeS002G012082F00AtanP3 = N3.frac (3234024447517159373314624107370256168715050187833535505969) (((1 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_ef134af80d1ba26b
  have hBridge2 : q11EdgeS002G012082F00AtanP2 = N3.frac (218689970372937357668719970307675013921) (((1 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_bb32b248b316dda2
  have hBridge3 : q11EdgeS002G012082F00AtanDown = N3.frac (3845538967) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3845538967 : Int) * (3845538967 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (14788169946715427089 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS002G012082F00AtanDown * q11EdgeS002G012082F00AtanDown) = N3.frac (14788169946715427089) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G012082F00AtanDown ^ 2) = (q11EdgeS002G012082F00AtanDown * q11EdgeS002G012082F00AtanDown) := pow_two q11EdgeS002G012082F00AtanDown
  have hBridge10 : (q11EdgeS002G012082F00AtanDown ^ 2) = N3.frac (14788169946715427089) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (218689970372937357668719970307675013921 : Int) * (14788169946715427089 : Int) * (((1 * 2 ^ 216 : Nat) : Int) : Int) = (3234024447517159373314624107370256168715050187833535505969 : Int) * ((1 * 2 ^ 144 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G012082F00AtanP2 * (q11EdgeS002G012082F00AtanDown ^ 2)) = N3.frac (3234024447517159373314624107370256168715050187833535505969) (((1 * 2 ^ 216 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3234024447517159373314624107370256168715050187833535505969 : Int) * ((1 * 2 ^ 216 : Nat) : Int) = (3234024447517159373314624107370256168715050187833535505969 : Int) * ((1 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G012082F00AtanP2 * (q11EdgeS002G012082F00AtanDown ^ 2)) = q11EdgeS002G012082F00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G012082F00AtanDown ^ 2) 2 q11EdgeS002G012082F00AtanP2 q11EdgeS002G012082F00AtanP3 q11EdgeS002G012082F00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_576b475c021befeb : q11EdgeS002G012082F00AtanP4 = N3.frac (47825303141716219259985553234899445174778136441569645846665318931287543794241) (((1 * 2 ^ 288 : Nat) : Int)) := by simp only [q11EdgeS002G012082F00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G012082F00AtanP4_exact : (q11EdgeS002G012082F00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G012082F00AtanP4 := by
  have hBridge1 : q11EdgeS002G012082F00AtanP4 = N3.frac (47825303141716219259985553234899445174778136441569645846665318931287543794241) (((1 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_576b475c021befeb
  have hBridge2 : q11EdgeS002G012082F00AtanP3 = N3.frac (3234024447517159373314624107370256168715050187833535505969) (((1 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_ef134af80d1ba26b
  have hBridge3 : q11EdgeS002G012082F00AtanDown = N3.frac (3845538967) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3845538967 : Int) * (3845538967 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (14788169946715427089 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS002G012082F00AtanDown * q11EdgeS002G012082F00AtanDown) = N3.frac (14788169946715427089) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G012082F00AtanDown ^ 2) = (q11EdgeS002G012082F00AtanDown * q11EdgeS002G012082F00AtanDown) := pow_two q11EdgeS002G012082F00AtanDown
  have hBridge10 : (q11EdgeS002G012082F00AtanDown ^ 2) = N3.frac (14788169946715427089) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3234024447517159373314624107370256168715050187833535505969 : Int) * (14788169946715427089 : Int) * (((1 * 2 ^ 288 : Nat) : Int) : Int) = (47825303141716219259985553234899445174778136441569645846665318931287543794241 : Int) * ((1 * 2 ^ 216 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G012082F00AtanP3 * (q11EdgeS002G012082F00AtanDown ^ 2)) = N3.frac (47825303141716219259985553234899445174778136441569645846665318931287543794241) (((1 * 2 ^ 288 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (47825303141716219259985553234899445174778136441569645846665318931287543794241 : Int) * ((1 * 2 ^ 288 : Nat) : Int) = (47825303141716219259985553234899445174778136441569645846665318931287543794241 : Int) * ((1 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G012082F00AtanP3 * (q11EdgeS002G012082F00AtanDown ^ 2)) = q11EdgeS002G012082F00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G012082F00AtanDown ^ 2) 3 q11EdgeS002G012082F00AtanP3 q11EdgeS002G012082F00AtanP4 q11EdgeS002G012082F00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_f820d62a9765acd7 : q11EdgeS002G012082F00AtanP5 = N3.frac (707248710612882689928485307951780251998627397812214240150756784059012003702421202559659853594449) (((1 * 2 ^ 360 : Nat) : Int)) := by simp only [q11EdgeS002G012082F00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G012082F00AtanP5_exact : (q11EdgeS002G012082F00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G012082F00AtanP5 := by
  have hBridge1 : q11EdgeS002G012082F00AtanP5 = N3.frac (707248710612882689928485307951780251998627397812214240150756784059012003702421202559659853594449) (((1 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_f820d62a9765acd7
  have hBridge2 : q11EdgeS002G012082F00AtanP4 = N3.frac (47825303141716219259985553234899445174778136441569645846665318931287543794241) (((1 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_576b475c021befeb
  have hBridge3 : q11EdgeS002G012082F00AtanDown = N3.frac (3845538967) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3845538967 : Int) * (3845538967 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (14788169946715427089 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS002G012082F00AtanDown * q11EdgeS002G012082F00AtanDown) = N3.frac (14788169946715427089) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G012082F00AtanDown ^ 2) = (q11EdgeS002G012082F00AtanDown * q11EdgeS002G012082F00AtanDown) := pow_two q11EdgeS002G012082F00AtanDown
  have hBridge10 : (q11EdgeS002G012082F00AtanDown ^ 2) = N3.frac (14788169946715427089) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (47825303141716219259985553234899445174778136441569645846665318931287543794241 : Int) * (14788169946715427089 : Int) * (((1 * 2 ^ 360 : Nat) : Int) : Int) = (707248710612882689928485307951780251998627397812214240150756784059012003702421202559659853594449 : Int) * ((1 * 2 ^ 288 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G012082F00AtanP4 * (q11EdgeS002G012082F00AtanDown ^ 2)) = N3.frac (707248710612882689928485307951780251998627397812214240150756784059012003702421202559659853594449) (((1 * 2 ^ 360 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (707248710612882689928485307951780251998627397812214240150756784059012003702421202559659853594449 : Int) * ((1 * 2 ^ 360 : Nat) : Int) = (707248710612882689928485307951780251998627397812214240150756784059012003702421202559659853594449 : Int) * ((1 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G012082F00AtanP4 * (q11EdgeS002G012082F00AtanDown ^ 2)) = q11EdgeS002G012082F00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G012082F00AtanDown ^ 2) 4 q11EdgeS002G012082F00AtanP4 q11EdgeS002G012082F00AtanP5 q11EdgeS002G012082F00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_b132365d405c847b : q11EdgeS002G012082F00AtanP6 = N3.frac (10458914127138667921856841389109097401849618815633837209123085385652496050771726517150820542107327572116996834628961) (((1 * 2 ^ 432 : Nat) : Int)) := by simp only [q11EdgeS002G012082F00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G012082F00AtanP6_exact : (q11EdgeS002G012082F00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G012082F00AtanP6 := by
  have hBridge1 : q11EdgeS002G012082F00AtanP6 = N3.frac (10458914127138667921856841389109097401849618815633837209123085385652496050771726517150820542107327572116996834628961) (((1 * 2 ^ 432 : Nat) : Int)) := root158SharedFracBridge_b132365d405c847b
  have hBridge2 : q11EdgeS002G012082F00AtanP5 = N3.frac (707248710612882689928485307951780251998627397812214240150756784059012003702421202559659853594449) (((1 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_f820d62a9765acd7
  have hBridge3 : q11EdgeS002G012082F00AtanDown = N3.frac (3845538967) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3845538967 : Int) * (3845538967 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (14788169946715427089 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS002G012082F00AtanDown * q11EdgeS002G012082F00AtanDown) = N3.frac (14788169946715427089) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G012082F00AtanDown ^ 2) = (q11EdgeS002G012082F00AtanDown * q11EdgeS002G012082F00AtanDown) := pow_two q11EdgeS002G012082F00AtanDown
  have hBridge10 : (q11EdgeS002G012082F00AtanDown ^ 2) = N3.frac (14788169946715427089) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (707248710612882689928485307951780251998627397812214240150756784059012003702421202559659853594449 : Int) * (14788169946715427089 : Int) * (((1 * 2 ^ 432 : Nat) : Int) : Int) = (10458914127138667921856841389109097401849618815633837209123085385652496050771726517150820542107327572116996834628961 : Int) * ((1 * 2 ^ 360 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G012082F00AtanP5 * (q11EdgeS002G012082F00AtanDown ^ 2)) = N3.frac (10458914127138667921856841389109097401849618815633837209123085385652496050771726517150820542107327572116996834628961) (((1 * 2 ^ 432 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10458914127138667921856841389109097401849618815633837209123085385652496050771726517150820542107327572116996834628961 : Int) * ((1 * 2 ^ 432 : Nat) : Int) = (10458914127138667921856841389109097401849618815633837209123085385652496050771726517150820542107327572116996834628961 : Int) * ((1 * 2 ^ 432 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G012082F00AtanP5 * (q11EdgeS002G012082F00AtanDown ^ 2)) = q11EdgeS002G012082F00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G012082F00AtanDown ^ 2) 5 q11EdgeS002G012082F00AtanP5 q11EdgeS002G012082F00AtanP6 q11EdgeS002G012082F00AtanP5_exact hBridge19
def q11EdgeS002G012082F00AtanSeries : QI := ⟨((1919151302231048117932446293614808949684842775021427635036890967887386518000715908799996709852767108544067350585382779977928353326528349943117713 : Rat) / (45045 * 2 ^ 468)), ((1919151302262272123251085790892716528811648358863834480019354397535551935700166869081154059910279293269579872544933877181606552628366254885292143 : Rat) / (45045 * 2 ^ 468))⟩
def q11EdgeS002G012082F00AtanShifted : QI := ⟨((1919151302231048117932446293614808949684842775021427635036890967887386518000715908799996709852767108544067350585382779977928353326528349943117713 : Rat) / (45045 * 2 ^ 468)), ((1919151302262272123251085790892716528811648358863834480019354397535551935700166869081154059910279293269579872544933877181606552628366254885292143 : Rat) / (45045 * 2 ^ 468))⟩
def q11EdgeS002G012082F00AtanPositive : QI := ⟨((991966676379408606026694313274736247414196806700501628606570084488845719853179727472713041879200265320761475055181007448034386434795029107952347643164055461517 : Rat) / (859165191650390625 * 2 ^ 468)), ((991966676380004156668522731043881602016758678722256200393932994478838824929196607856163788674880879604196965186600142115879540266216179306553411615514115023219 : Rat) / (859165191650390625 * 2 ^ 468))⟩
def q11EdgeS002G012082F00AtanValue : QI := ⟨((104102769267 : Rat) / 68719476736), ((832822154137 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_e3482f269c17f9d5 : q11EdgeS002G012082F00AtanSeries.lo = N3.frac (1919151302231048117932446293614808949684842775021427635036890967887386518000715908799996709852767108544067350585382779977928353326528349943117713) (((45045 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS002G012082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c25f0f352b1c6f1e : q11EdgeS002G012082F00AtanSeries.hi = N3.frac (1919151302262272123251085790892716528811648358863834480019354397535551935700166869081154059910279293269579872544933877181606552628366254885292143) (((45045 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS002G012082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G012082F00AtanSeries_exact : atser q11EdgeS002G012082F00AtanRatio = q11EdgeS002G012082F00AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G012082F00AtanRatio q11EdgeS002G012082F00AtanDown q11EdgeS002G012082F00AtanUp q11EdgeS002G012082F00AtanH0 q11EdgeS002G012082F00AtanP6 q11EdgeS002G012082F00AtanSeries
    q11EdgeS002G012082F00AtanDown_exact q11EdgeS002G012082F00AtanUp_exact q11EdgeS002G012082F00AtanH0_exact q11EdgeS002G012082F00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G012082F00AtanDown = N3.frac (3845538967) (68719476736) := rfl
  have hBridge5 : q11EdgeS002G012082F00AtanUp = N3.frac (61528623473) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G012082F00AtanH0 = N3.frac (8129221525880314454905991326978417085001484535405434034648424735053147006606402963174546129893111646582232684373) (((3465 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_afb350617b7d3cda
  have hBridge7 : q11EdgeS002G012082F00AtanP6 = N3.frac (10458914127138667921856841389109097401849618815633837209123085385652496050771726517150820542107327572116996834628961) (((1 * 2 ^ 432 : Nat) : Int)) := root158SharedFracBridge_b132365d405c847b
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (68719476736 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 68719476735 rfl
  have hInt10 : (0 : Int) * 68719476736 ≤ (3845538967 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3845538967 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G012082F00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (3845538967 : Int) * (8129221525880314454905991326978417085001484535405434034648424735053147006606402963174546129893111646582232684373 : Int) * (((3465 * 2 ^ 396 : Nat) : Int) : Int) = (31261238149147948214554353969659541268351760033749487723788545463813527629884329026591983165043004381813508157617383462691 : Int) * 68719476736 * ((3465 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G012082F00AtanDown * q11EdgeS002G012082F00AtanH0) = N3.frac (31261238149147948214554353969659541268351760033749487723788545463813527629884329026591983165043004381813508157617383462691) (((3465 * 2 ^ 396 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (3845538967 : Int) * (10458914127138667921856841389109097401849618815633837209123085385652496050771726517150820542107327572116996834628961 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (40220161828418539705973394557357443473011167029616309791417352749794896284056284743570674210697792474809414010581324512223287 : Int) * 68719476736 * ((1 * 2 ^ 432 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G012082F00AtanDown * q11EdgeS002G012082F00AtanP6) = N3.frac (40220161828418539705973394557357443473011167029616309791417352749794896284056284743570674210697792474809414010581324512223287) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (40220161828418539705973394557357443473011167029616309791417352749794896284056284743570674210697792474809414010581324512223287 : Int) * 1 * (((13 * 2 ^ 468 : Nat) : Int) : Int) = (40220161828418539705973394557357443473011167029616309791417352749794896284056284743570674210697792474809414010581324512223287 : Int) * ((1 * 2 ^ 468 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G012082F00AtanDown * q11EdgeS002G012082F00AtanP6) / (13 : Rat)) = N3.frac (40220161828418539705973394557357443473011167029616309791417352749794896284056284743570674210697792474809414010581324512223287) (((13 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((31261238149147948214554353969659541268351760033749487723788545463813527629884329026591983165043004381813508157617383462691 : Int) * ((13 * 2 ^ 468 : Nat) : Int) - (40220161828418539705973394557357443473011167029616309791417352749794896284056284743570674210697792474809414010581324512223287 : Int) * ((3465 * 2 ^ 396 : Nat) : Int)) * (((45045 * 2 ^ 468 : Nat) : Int) : Int) = (1919151302231048117932446293614808949684842775021427635036890967887386518000715908799996709852767108544067350585382779977928353326528349943117713 : Int) * ((3465 * 2 ^ 396 : Nat) : Int) * ((13 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G012082F00AtanDown * q11EdgeS002G012082F00AtanH0) - ((q11EdgeS002G012082F00AtanDown * q11EdgeS002G012082F00AtanP6) / (13 : Rat))) = N3.frac (1919151302231048117932446293614808949684842775021427635036890967887386518000715908799996709852767108544067350585382779977928353326528349943117713) (((45045 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((31261238149147948214554353969659541268351760033749487723788545463813527629884329026591983165043004381813508157617383462691 : Int) * ((13 * 2 ^ 468 : Nat) : Int) + (40220161828418539705973394557357443473011167029616309791417352749794896284056284743570674210697792474809414010581324512223287 : Int) * ((3465 * 2 ^ 396 : Nat) : Int)) * (((45045 * 2 ^ 468 : Nat) : Int) : Int) = (1919151302231048396658167764555289112080467057508510903004278483128413372522970464878627958362820381488839630721084630407167446655107219650496623 : Int) * ((3465 * 2 ^ 396 : Nat) : Int) * ((13 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G012082F00AtanDown * q11EdgeS002G012082F00AtanH0) + ((q11EdgeS002G012082F00AtanDown * q11EdgeS002G012082F00AtanP6) / (13 : Rat))) = N3.frac (1919151302231048396658167764555289112080467057508510903004278483128413372522970464878627958362820381488839630721084630407167446655107219650496623) (((45045 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((61528623473 : Int) * 68719476736 - (3845538967 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 68719476736 := rfl
  have hBridge43 : (q11EdgeS002G012082F00AtanUp - q11EdgeS002G012082F00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((1919151302231048396658167764555289112080467057508510903004278483128413372522970464878627958362820381488839630721084630407167446655107219650496623 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 468 : Nat) : Int)) * (((45045 * 2 ^ 468 : Nat) : Int) : Int) = (1919151302262272123251085790892716528811648358863834480019354397535551935700166869081154059910279293269579872544933877181606552628366254885292143 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G012082F00AtanDown * q11EdgeS002G012082F00AtanH0) + ((q11EdgeS002G012082F00AtanDown * q11EdgeS002G012082F00AtanP6) / (13 : Rat))) + (q11EdgeS002G012082F00AtanUp - q11EdgeS002G012082F00AtanDown)) = N3.frac (1919151302262272123251085790892716528811648358863834480019354397535551935700166869081154059910279293269579872544933877181606552628366254885292143) (((45045 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G012082F00AtanSeries.lo = N3.frac (1919151302231048117932446293614808949684842775021427635036890967887386518000715908799996709852767108544067350585382779977928353326528349943117713) (((45045 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_e3482f269c17f9d5
  have hBridge52 : q11EdgeS002G012082F00AtanSeries.hi = N3.frac (1919151302262272123251085790892716528811648358863834480019354397535551935700166869081154059910279293269579872544933877181606552628366254885292143) (((45045 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_c25f0f352b1c6f1e
  have hInt53 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (1919151302231048117932446293614808949684842775021427635036890967887386518000715908799996709852767108544067350585382779977928353326528349943117713 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) = (1919151302231048117932446293614808949684842775021427635036890967887386518000715908799996709852767108544067350585382779977928353326528349943117713 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G012082F00AtanDown * q11EdgeS002G012082F00AtanH0) - ((q11EdgeS002G012082F00AtanDown * q11EdgeS002G012082F00AtanP6) / (13 : Rat))) = q11EdgeS002G012082F00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (1919151302262272123251085790892716528811648358863834480019354397535551935700166869081154059910279293269579872544933877181606552628366254885292143 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) = (1919151302262272123251085790892716528811648358863834480019354397535551935700166869081154059910279293269579872544933877181606552628366254885292143 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G012082F00AtanDown * q11EdgeS002G012082F00AtanH0) + ((q11EdgeS002G012082F00AtanDown * q11EdgeS002G012082F00AtanP6) / (13 : Rat))) + (q11EdgeS002G012082F00AtanUp - q11EdgeS002G012082F00AtanDown)) = q11EdgeS002G012082F00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_2a422f86b981b28a : q11EdgeS002G012082F00AtanShifted.lo = N3.frac (1919151302231048117932446293614808949684842775021427635036890967887386518000715908799996709852767108544067350585382779977928353326528349943117713) (((45045 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS002G012082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_71d08f728dbe1caf : q11EdgeS002G012082F00AtanShifted.hi = N3.frac (1919151302262272123251085790892716528811648358863834480019354397535551935700166869081154059910279293269579872544933877181606552628366254885292143) (((45045 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS002G012082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G012082F00AtanShifted_exact : atanS q11EdgeS002G012082F00AtanReduced = q11EdgeS002G012082F00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G012082F00AtanReduced q11EdgeS002G012082F00AtanRatio q11EdgeS002G012082F00AtanIndex q11EdgeS002G012082F00AtanSeries q11EdgeS002G012082F00AtanShifted
    q11EdgeS002G012082F00AtanIndex_exact q11EdgeS002G012082F00AtanRatio_exact q11EdgeS002G012082F00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G012082F00AtanSeries.lo = N3.frac (1919151302231048117932446293614808949684842775021427635036890967887386518000715908799996709852767108544067350585382779977928353326528349943117713) (((45045 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_e3482f269c17f9d5
  have hBridge5 : q11EdgeS002G012082F00AtanSeries.hi = N3.frac (1919151302262272123251085790892716528811648358863834480019354397535551935700166869081154059910279293269579872544933877181606552628366254885292143) (((45045 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_c25f0f352b1c6f1e
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) + (1919151302231048117932446293614808949684842775021427635036890967887386518000715908799996709852767108544067350585382779977928353326528349943117713 : Int) * 1) * (((45045 * 2 ^ 468 : Nat) : Int) : Int) = (1919151302231048117932446293614808949684842775021427635036890967887386518000715908799996709852767108544067350585382779977928353326528349943117713 : Int) * 1 * ((45045 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G012082F00AtanSeries.lo) = N3.frac (1919151302231048117932446293614808949684842775021427635036890967887386518000715908799996709852767108544067350585382779977928353326528349943117713) (((45045 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) + (1919151302262272123251085790892716528811648358863834480019354397535551935700166869081154059910279293269579872544933877181606552628366254885292143 : Int) * 1) * (((45045 * 2 ^ 468 : Nat) : Int) : Int) = (1919151302262272123251085790892716528811648358863834480019354397535551935700166869081154059910279293269579872544933877181606552628366254885292143 : Int) * 1 * ((45045 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G012082F00AtanSeries.hi) = N3.frac (1919151302262272123251085790892716528811648358863834480019354397535551935700166869081154059910279293269579872544933877181606552628366254885292143) (((45045 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G012082F00AtanShifted.lo = N3.frac (1919151302231048117932446293614808949684842775021427635036890967887386518000715908799996709852767108544067350585382779977928353326528349943117713) (((45045 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_2a422f86b981b28a
  have hBridge17 : q11EdgeS002G012082F00AtanShifted.hi = N3.frac (1919151302262272123251085790892716528811648358863834480019354397535551935700166869081154059910279293269579872544933877181606552628366254885292143) (((45045 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_71d08f728dbe1caf
  have hInt18 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (1919151302231048117932446293614808949684842775021427635036890967887386518000715908799996709852767108544067350585382779977928353326528349943117713 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) = (1919151302231048117932446293614808949684842775021427635036890967887386518000715908799996709852767108544067350585382779977928353326528349943117713 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G012082F00AtanSeries.lo) = q11EdgeS002G012082F00AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (1919151302262272123251085790892716528811648358863834480019354397535551935700166869081154059910279293269579872544933877181606552628366254885292143 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) = (1919151302262272123251085790892716528811648358863834480019354397535551935700166869081154059910279293269579872544933877181606552628366254885292143 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G012082F00AtanSeries.hi) = q11EdgeS002G012082F00AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G012082F00AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_14ac66f944cb43c2 : q11EdgeS002G012082F00AtanPositive.lo = N3.frac (991966676379408606026694313274736247414196806700501628606570084488845719853179727472713041879200265320761475055181007448034386434795029107952347643164055461517) (((859165191650390625 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS002G012082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_36ec55b49c8555cd : q11EdgeS002G012082F00AtanPositive.hi = N3.frac (991966676380004156668522731043881602016758678722256200393932994478838824929196607856163788674880879604196965186600142115879540266216179306553411615514115023219) (((859165191650390625 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS002G012082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G012082F00AtanPositive_exact : atanP q11EdgeS002G012082F00AtanMagnitude = q11EdgeS002G012082F00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G012082F00AtanMagnitude q11EdgeS002G012082F00AtanReduced q11EdgeS002G012082F00AtanShifted q11EdgeS002G012082F00AtanPositive
    q11EdgeS002G012082F00AtanReduced_exact q11EdgeS002G012082F00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G012082F00AtanMagnitude = N3.frac (3635208269976883944501) (203426098675000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (203426098675000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 203426098674999999999 rfl
  have hInt7 : (1 : Int) * 203426098675000000000 < (3635208269976883944501 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3431782171301883944500 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G012082F00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G012082F00AtanShifted.lo = N3.frac (1919151302231048117932446293614808949684842775021427635036890967887386518000715908799996709852767108544067350585382779977928353326528349943117713) (((45045 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_2a422f86b981b28a
  have hBridge24 : q11EdgeS002G012082F00AtanShifted.hi = N3.frac (1919151302262272123251085790892716528811648358863834480019354397535551935700166869081154059910279293269579872544933877181606552628366254885292143) (((45045 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_71d08f728dbe1caf
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) - (1919151302262272123251085790892716528811648358863834480019354397535551935700166869081154059910279293269579872544933877181606552628366254885292143 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 468 : Nat) : Int) : Int) = (991966676379408606026694313274736247414196806700501628606570084488845719853179727472713041879200265320761475055181007448034386434795029107952347643164055461517 : Int) * 100000000000000000000 * ((45045 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G012082F00AtanShifted.hi) = N3.frac (991966676379408606026694313274736247414196806700501628606570084488845719853179727472713041879200265320761475055181007448034386434795029107952347643164055461517) (((859165191650390625 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) - (1919151302231048117932446293614808949684842775021427635036890967887386518000715908799996709852767108544067350585382779977928353326528349943117713 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 468 : Nat) : Int) : Int) = (991966676380004156668522731043881602016758678722256200393932994478838824929196607856163788674880879604196965186600142115879540266216179306553411615514115023219 : Int) * 200000000000000000000 * ((45045 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G012082F00AtanShifted.lo) = N3.frac (991966676380004156668522731043881602016758678722256200393932994478838824929196607856163788674880879604196965186600142115879540266216179306553411615514115023219) (((859165191650390625 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G012082F00AtanPositive.lo = N3.frac (991966676379408606026694313274736247414196806700501628606570084488845719853179727472713041879200265320761475055181007448034386434795029107952347643164055461517) (((859165191650390625 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_14ac66f944cb43c2
  have hBridge46 : q11EdgeS002G012082F00AtanPositive.hi = N3.frac (991966676380004156668522731043881602016758678722256200393932994478838824929196607856163788674880879604196965186600142115879540266216179306553411615514115023219) (((859165191650390625 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_36ec55b49c8555cd
  have hInt47 : (((859165191650390625 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (991966676379408606026694313274736247414196806700501628606570084488845719853179727472713041879200265320761475055181007448034386434795029107952347643164055461517 : Int) * ((859165191650390625 * 2 ^ 468 : Nat) : Int) = (991966676379408606026694313274736247414196806700501628606570084488845719853179727472713041879200265320761475055181007448034386434795029107952347643164055461517 : Int) * ((859165191650390625 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G012082F00AtanShifted.hi) = q11EdgeS002G012082F00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (991966676380004156668522731043881602016758678722256200393932994478838824929196607856163788674880879604196965186600142115879540266216179306553411615514115023219 : Int) * ((859165191650390625 * 2 ^ 468 : Nat) : Int) = (991966676380004156668522731043881602016758678722256200393932994478838824929196607856163788674880879604196965186600142115879540266216179306553411615514115023219 : Int) * ((859165191650390625 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G012082F00AtanShifted.lo) = q11EdgeS002G012082F00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G012082F00AtanValue_exact : atanI q11EdgeS002G012082F00AtanArgument = q11EdgeS002G012082F00AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G012082F00AtanArgument q11EdgeS002G012082F00AtanMagnitude q11EdgeS002G012082F00AtanPositive q11EdgeS002G012082F00AtanValue
    q11EdgeS002G012082F00AtanMagnitude_exact q11EdgeS002G012082F00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G012082F00AtanArgument = N3.frac (3635208269976883944501) (203426098675000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (203426098675000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 203426098674999999999 rfl
  have hInt7 : (0 : Int) * 203426098675000000000 ≤ (3635208269976883944501 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3635208269976883944501 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G012082F00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G012082F00AtanPositive.lo = N3.frac (991966676379408606026694313274736247414196806700501628606570084488845719853179727472713041879200265320761475055181007448034386434795029107952347643164055461517) (((859165191650390625 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_14ac66f944cb43c2
  have hBridge10 : q11EdgeS002G012082F00AtanPositive.hi = N3.frac (991966676380004156668522731043881602016758678722256200393932994478838824929196607856163788674880879604196965186600142115879540266216179306553411615514115023219) (((859165191650390625 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_36ec55b49c8555cd
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 468) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1665644308272 : Int) * ((859165191650390625 * 2 ^ 468 : Nat) : Int) ≤ (991966676379408606026694313274736247414196806700501628606570084488845719853179727472713041879200265320761475055181007448034386434795029107952347643164055461517 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 539819735223288077528778911687136082770941814074519920553895863749697101980754514086735027104789977717216351121176870309542889111590883587147819506099596296192 rfl
  have hInt13 : (991966676379408606026694313274736247414196806700501628606570084488845719853179727472713041879200265320761475055181007448034386434795029107952347643164055461517 : Int) * 1099511627776 < ((1665644308272 : Int)+1) * ((859165191650390625 * 2 ^ 468 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 114989271494624170167106906839167202228253687768684919953698656692140832680605675037830490483239618496474604593908329390778433495628060003252180493900403703807 rfl
  have hBridge14 : (rdn q11EdgeS002G012082F00AtanPositive.lo) = N3.frac (1665644308272) 1099511627776 := root129_rdn_cert (1665644308272 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 468) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1665644308274 : Int)-1) * ((859165191650390625 * 2 ^ 468 : Nat) : Int) < (991966676380004156668522731043881602016758678722256200393932994478838824929196607856163788674880879604196965186600142115879540266216179306553411615514115023219 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 539825584125181004080464520572370244164907621724553989591792176455787536180807986203777806104511969388562314961869846108213516762413466280870464283618725330943 rfl
  have hInt17 : (991966676380004156668522731043881602016758678722256200393932994478838824929196607856163788674880879604196965186600142115879540266216179306553411615514115023219 : Int) * 1099511627776 ≤ (1665644308274 : Int) * ((859165191650390625 * 2 ^ 468 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 114983422592731243615421297953933040834287880118650850915802343986050398480552202920787711483517626825128640753215353592107805844805477309529535716381274669056 rfl
  have hBridge18 : (rup q11EdgeS002G012082F00AtanPositive.hi) = N3.frac (1665644308274) 1099511627776 := root129_rup_cert (1665644308274 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G012082F00AtanValue.lo = N3.frac (104102769267) (68719476736) := rfl
  have hBridge20 : q11EdgeS002G012082F00AtanValue.hi = N3.frac (832822154137) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1665644308272 : Int) * 68719476736 = (104102769267 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G012082F00AtanPositive.lo) = q11EdgeS002G012082F00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1665644308274 : Int) * 549755813888 = (832822154137 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G012082F00AtanPositive.hi) = q11EdgeS002G012082F00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G012082F00 : EV := ⟨⟨((473476357559 : Rat) / 1099511627776), ((473476357563 : Rat) / 1099511627776)⟩, ⟨((584966857821 : Rat) / 549755813888), ((1169933715643 : Rat) / 1099511627776)⟩, ⟨((104102769267 : Rat) / 68719476736), ((832822154137 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS002G012082F00AtU_exact : edge q11EdgeS002G012082F00U q11EdgeS002G012082Y = q11EdgeS002G012082F00 := by
  refine q11Edge082_exact q11EdgeS002G012082F00U q11EdgeS002G012082Y q11EdgeS002G012082F00LogArgument q11EdgeS002G012082F00AtanArgument q11EdgeS002G012082F00LogValue q11EdgeS002G012082F00AtanValue q11EdgeS002G012082F00
    q11EdgeS002G012082F00LogArgument_exact q11EdgeS002G012082F00AtanArgument_exact q11EdgeS002G012082F00LogValue_exact q11EdgeS002G012082F00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G012082F00U = N3.frac (3635208269976883944501) (1256312950191206245000) := rfl
  have hBridge5 : q11EdgeS002G012082Y = N3.frac (40685219735000000) (251262590038241249) := rfl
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
  have hInt17 : 0 < (1256312950191206245000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1256312950191206244999 rfl
  have hInt18 : (0 : Int) * 1256312950191206245000 ≤ (3635208269976883944501 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3635208269976883944501 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G012082F00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (251262590038241249 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 251262590038241248 rfl
  have hInt22 : (0 : Int) * 251262590038241249 ≤ (40685219735000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 40685219735000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G012082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G012082F00LogValue.lo = N3.frac (584966857821) (274877906944) := rfl
  have hBridge25 : q11EdgeS002G012082F00LogValue.hi = N3.frac (1169933715643) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (584966857821 : Int) * (549755813888 : Int) = (584966857821 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G012082F00LogValue.lo) = N3.frac (584966857821) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1169933715643 : Int) * (1099511627776 : Int) = (1169933715643 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G012082F00LogValue.hi) = N3.frac (1169933715643) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G012082F00AtanValue.lo = N3.frac (104102769267) (68719476736) := rfl
  have hBridge37 : q11EdgeS002G012082F00AtanValue.hi = N3.frac (832822154137) (549755813888) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((584966857821 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (35211043933 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G012082F00LogValue.lo) - (1 : Rat)) = N3.frac (35211043933) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1256312950191206245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (53128103725415461110803333120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3635208269976883944501 : Int) * (35211043933 : Int) * (53128103725415461110803333120000 : Int) = (9846113699981614266482080366341 : Int) * 1256312950191206245000 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS002G012082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G012082F00LogValue.lo) - (1 : Rat))) = N3.frac (9846113699981614266482080366341) (53128103725415461110803333120000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (251262590038241249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (269791151730625388453298176 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (40685219735000000 : Int) * (104102769267 : Int) * (269791151730625388453298176 : Int) = (66178813166404685691328125 : Int) * 251262590038241249 * 68719476736 := rfl
  have hBridge52 : (q11EdgeS002G012082Y * q11EdgeS002G012082F00AtanValue.lo) = N3.frac (66178813166404685691328125) (269791151730625388453298176) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (53128103725415461110803333120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (269791151730625388453298176 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (690665348430400994440443330560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((9846113699981614266482080366341 : Int) * 269791151730625388453298176 + (66178813166404685691328125 : Int) * 53128103725415461110803333120000) * (690665348430400994440443330560000 : Int) = (297417239805756980834067044762433 : Int) * 53128103725415461110803333120000 * 269791151730625388453298176 := rfl
  have hBridge57 : ((q11EdgeS002G012082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G012082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS002G012082Y * q11EdgeS002G012082F00AtanValue.lo)) = N3.frac (297417239805756980834067044762433) (690665348430400994440443330560000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1169933715643 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (70422087867 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G012082F00LogValue.hi) - (1 : Rat)) = N3.frac (70422087867) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1256312950191206245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (1381330696860801988880886661120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (3635208269976883944501 : Int) * (70422087867 : Int) * (1381330696860801988880886661120000 : Int) = (255998956203157179198510973469367 : Int) * 1256312950191206245000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS002G012082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G012082F00LogValue.hi) - (1 : Rat))) = N3.frac (255998956203157179198510973469367) (1381330696860801988880886661120000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (251262590038241249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2158329213845003107626385408 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (40685219735000000 : Int) * (832822154137 : Int) * (2158329213845003107626385408 : Int) = (529430505331873192088984375 : Int) * 251262590038241249 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS002G012082Y * q11EdgeS002G012082F00AtanValue.hi) = N3.frac (529430505331873192088984375) (2158329213845003107626385408) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1381330696860801988880886661120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2158329213845003107626385408 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1381330696860801988880886661120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((255998956203157179198510973469367 : Int) * 2158329213845003107626385408 + (529430505331873192088984375 : Int) * 1381330696860801988880886661120000) * (1381330696860801988880886661120000 : Int) = (594834479615556022135460973469367 : Int) * 1381330696860801988880886661120000 * 2158329213845003107626385408 := rfl
  have hBridge77 : ((q11EdgeS002G012082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G012082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS002G012082Y * q11EdgeS002G012082F00AtanValue.hi)) = N3.frac (594834479615556022135460973469367) (1381330696860801988880886661120000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (690665348430400994440443330560000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (473476357559 : Int) * 690665348430400994440443330560000 ≤ (297417239805756980834067044762433 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 428939383307773030357171341099008 rfl
  have hInt80 : (297417239805756980834067044762433 : Int) * 1099511627776 < ((473476357559 : Int)+1) * 690665348430400994440443330560000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 261725965122627964083271989460991 rfl
  have hBridge81 : (rdn ((q11EdgeS002G012082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G012082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS002G012082Y * q11EdgeS002G012082F00AtanValue.lo))) = N3.frac (473476357559) 1099511627776 := root129_rdn_cert (473476357559 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1381330696860801988880886661120000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((473476357563 : Int)-1) * 1381330696860801988880886661120000 < (594834479615556022135460973469367 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1158179160032741523375816852897791 rfl
  have hInt84 : (594834479615556022135460973469367 : Int) * 1099511627776 ≤ (473476357563 : Int) * 1381330696860801988880886661120000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 223151536828060465505069808222208 rfl
  have hBridge85 : (rup ((q11EdgeS002G012082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G012082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS002G012082Y * q11EdgeS002G012082F00AtanValue.hi))) = N3.frac (473476357563) 1099511627776 := root129_rup_cert (473476357563 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G012082F00.g.lo = N3.frac (473476357559) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (473476357559 : Int) * 1099511627776 = (473476357559 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G012082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G012082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS002G012082Y * q11EdgeS002G012082F00AtanValue.lo))) = q11EdgeS002G012082F00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G012082F00.g.hi = N3.frac (473476357563) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (473476357563 : Int) * 1099511627776 = (473476357563 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G012082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G012082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS002G012082Y * q11EdgeS002G012082F00AtanValue.hi))) = q11EdgeS002G012082F00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G012082F00.l.lo = N3.frac (584966857821) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (584966857821 : Int) * 549755813888 = (584966857821 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G012082F00LogValue.lo) = q11EdgeS002G012082F00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G012082F00.l.hi = N3.frac (1169933715643) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1169933715643 : Int) * 1099511627776 = (1169933715643 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G012082F00LogValue.hi) = q11EdgeS002G012082F00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G012082F00.a.lo = N3.frac (104102769267) (68719476736) := rfl
  have hInt107 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (104102769267 : Int) * 68719476736 = (104102769267 : Int) * 68719476736 := rfl
  have hBridge110 : q11EdgeS002G012082F00AtanValue.lo = q11EdgeS002G012082F00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G012082F00.a.hi = N3.frac (832822154137) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (832822154137 : Int) * 549755813888 = (832822154137 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS002G012082F00AtanValue.hi = q11EdgeS002G012082F00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G012082F00_exact : edge (q11EdgeS002G012082X + frequencyEdge 0) q11EdgeS002G012082Y = q11EdgeS002G012082F00 := by
  rw [q11EdgeS002G012082F00U_exact]
  exact q11EdgeS002G012082F00AtU_exact

end Li2Lean.P0.Q11Data
end
