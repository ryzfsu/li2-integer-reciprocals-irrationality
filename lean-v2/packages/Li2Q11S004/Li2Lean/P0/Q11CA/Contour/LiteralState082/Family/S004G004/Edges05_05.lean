/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S004G004.Coordinates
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
def q11EdgeS004G004082P05U : Rat := ((226718692029938205437 : Rat) / 168503763138960002500)
def q11EdgeS004G004082P05LogArgument : Rat := ((61441983952800363854380715452788016360969 : Rat) / 28393518191990735674788697294800006250000)
def q11EdgeS004G004082P05AtanArgument : Rat := ((226718692029938205437 : Rat) / 100202887368750000000)
theorem q11EdgeS004G004082P05U_exact : q11EdgeS004G004082X - pinnedEdge 5 = q11EdgeS004G004082P05U := by
  have hBridge1 : q11EdgeS004G004082X = N3.frac (748318969553056415249) (337007526277920005000) := rfl
  have hBridge2 : pinnedEdge 5 = N3.frac (28) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (337007526277920005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (168503763138960002500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((748318969553056415249 : Int) * 32 - (28 : Int) * 337007526277920005000) * (168503763138960002500 : Int) = (226718692029938205437 : Int) * 337007526277920005000 * 32 := rfl
  have hBridge7 : (q11EdgeS004G004082X - pinnedEdge 5) = N3.frac (226718692029938205437) (168503763138960002500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G004082P05U = N3.frac (226718692029938205437) (168503763138960002500) := rfl
  have hInt9 : (168503763138960002500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (168503763138960002500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (226718692029938205437 : Int) * 168503763138960002500 = (226718692029938205437 : Int) * 168503763138960002500 := rfl
  have hBridge12 : (q11EdgeS004G004082X - pinnedEdge 5) = q11EdgeS004G004082P05U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G004082P05LogArgument_exact : q11EdgeS004G004082P05U ^ 2 + q11EdgeS004G004082Y ^ 2 = q11EdgeS004G004082P05LogArgument := by
  have hBridge1 : q11EdgeS004G004082P05U = N3.frac (226718692029938205437) (168503763138960002500) := rfl
  have hInt2 : (168503763138960002500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (168503763138960002500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (28393518191990735674788697294800006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (226718692029938205437 : Int) * (226718692029938205437 : Int) * (28393518191990735674788697294800006250000 : Int) = (51401365315765965555904152952788016360969 : Int) * 168503763138960002500 * 168503763138960002500 := rfl
  have hBridge6 : (q11EdgeS004G004082P05U * q11EdgeS004G004082P05U) = N3.frac (51401365315765965555904152952788016360969) (28393518191990735674788697294800006250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G004082P05U ^ 2) = (q11EdgeS004G004082P05U * q11EdgeS004G004082P05U) := pow_two q11EdgeS004G004082P05U
  have hBridge8 : (q11EdgeS004G004082P05U ^ 2) = N3.frac (51401365315765965555904152952788016360969) (28393518191990735674788697294800006250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G004082Y = N3.frac (40081154947500000) (67401505255584001) := rfl
  have hInt10 : (67401505255584001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (67401505255584001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4542962910718517707966191567168001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (40081154947500000 : Int) * (40081154947500000 : Int) * (4542962910718517707966191567168001 : Int) = (1606498981925503727756250000000000 : Int) * 67401505255584001 * 67401505255584001 := rfl
  have hBridge14 : (q11EdgeS004G004082Y * q11EdgeS004G004082Y) = N3.frac (1606498981925503727756250000000000) (4542962910718517707966191567168001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G004082Y ^ 2) = (q11EdgeS004G004082Y * q11EdgeS004G004082Y) := pow_two q11EdgeS004G004082Y
  have hBridge16 : (q11EdgeS004G004082Y ^ 2) = N3.frac (1606498981925503727756250000000000) (4542962910718517707966191567168001) := hBridge15.trans hBridge14
  have hInt17 : (28393518191990735674788697294800006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4542962910718517707966191567168001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (28393518191990735674788697294800006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((51401365315765965555904152952788016360969 : Int) * 4542962910718517707966191567168001 + (1606498981925503727756250000000000 : Int) * 28393518191990735674788697294800006250000) * (28393518191990735674788697294800006250000 : Int) = (61441983952800363854380715452788016360969 : Int) * 28393518191990735674788697294800006250000 * 4542962910718517707966191567168001 := rfl
  have hBridge21 : ((q11EdgeS004G004082P05U ^ 2) + (q11EdgeS004G004082Y ^ 2)) = N3.frac (61441983952800363854380715452788016360969) (28393518191990735674788697294800006250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G004082P05LogArgument = N3.frac (61441983952800363854380715452788016360969) (28393518191990735674788697294800006250000) := rfl
  have hInt23 : (28393518191990735674788697294800006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (28393518191990735674788697294800006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (61441983952800363854380715452788016360969 : Int) * 28393518191990735674788697294800006250000 = (61441983952800363854380715452788016360969 : Int) * 28393518191990735674788697294800006250000 := rfl
  have hBridge26 : ((q11EdgeS004G004082P05U ^ 2) + (q11EdgeS004G004082Y ^ 2)) = q11EdgeS004G004082P05LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G004082P05AtanArgument_exact : q11EdgeS004G004082P05U / q11EdgeS004G004082Y = q11EdgeS004G004082P05AtanArgument := by
  have hBridge1 : q11EdgeS004G004082P05U = N3.frac (226718692029938205437) (168503763138960002500) := rfl
  have hBridge2 : q11EdgeS004G004082Y = N3.frac (40081154947500000) (67401505255584001) := rfl
  have hInt3 : (168503763138960002500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (67401505255584001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (100202887368750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (40081154947500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (226718692029938205437 : Int) * 67401505255584001 * (100202887368750000000 : Int) = (226718692029938205437 : Int) * 168503763138960002500 * (40081154947500000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G004082P05U / q11EdgeS004G004082Y) = N3.frac (226718692029938205437) (100202887368750000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G004082P05AtanArgument = N3.frac (226718692029938205437) (100202887368750000000) := rfl
  have hInt10 : (100202887368750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (100202887368750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (226718692029938205437 : Int) * 100202887368750000000 = (226718692029938205437 : Int) * 100202887368750000000 := rfl
  have hBridge13 : (q11EdgeS004G004082P05U / q11EdgeS004G004082Y) = q11EdgeS004G004082P05AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G004082P05LogK : Int := 1
def q11EdgeS004G004082P05LogDown : Rat := ((594820403489 : Rat) / 549755813888)
def q11EdgeS004G004082P05LogUp : Rat := ((1189640806979 : Rat) / 1099511627776)
def q11EdgeS004G004082P05LogY : Rat := ((45064589601 : Rat) / 1144576217377)
theorem q11EdgeS004G004082P05LogK_exact : logRed q11EdgeS004G004082P05LogArgument = q11EdgeS004G004082P05LogK := by
  have hBridge1 : q11EdgeS004G004082P05LogArgument = N3.frac (61441983952800363854380715452788016360969) (28393518191990735674788697294800006250000) := rfl
  have hInt2 : (28393518191990735674788697294800006250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (11176690876340792083373905903711330865129 : Int) * 61441983952800363854380715452788016360969 + (-24185733406691782028333698435954946829619 : Int) * 28393518191990735674788697294800006250000 = 1 := rfl
  have hBridge4 : q11EdgeS004G004082P05LogArgument.num = (61441983952800363854380715452788016360969 : Int) ∧ q11EdgeS004G004082P05LogArgument.den = (28393518191990735674788697294800006250000 : Nat) := N3.canonical hInt2 (11176690876340792083373905903711330865129) (-24185733406691782028333698435954946829619) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 135 ≤ 61441983952800363854380715452788016360969 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (61441983952800363854380715452788016360969 : Nat) < 2 ^ (135 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 61441983952800363854380715452788016360969 = 135 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 134 ≤ 28393518191990735674788697294800006250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (28393518191990735674788697294800006250000 : Nat) < 2 ^ (134 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 28393518191990735674788697294800006250000 = 134 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (28393518191990735674788697294800006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (56787036383981471349577394589600012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (61441983952800363854380715452788016360969 : Int) * 1 * (56787036383981471349577394589600012500000 : Int) = (61441983952800363854380715452788016360969 : Int) * 28393518191990735674788697294800006250000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS004G004082P05LogArgument / pow2z (1 : Int)) = N3.frac (61441983952800363854380715452788016360969) (56787036383981471349577394589600012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (56787036383981471349577394589600012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 56787036383981471349577394589600012499999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (61441983952800363854380715452788016360969 : Int) * 3 ≤ (4 : Int) * 56787036383981471349577394589600012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 42822193677524793835167432000036000917093 rfl
  have hBridge42 : (q11EdgeS004G004082P05LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (56787036383981471349577394589600012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 56787036383981471349577394589600012499999 rfl
  have hInt45 : (2 : Int) * 56787036383981471349577394589600012500000 ≤ (61441983952800363854380715452788016360969 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 70751879090438148863987357179164024082907 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G004082P05LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (135 : Int) - 134 = 1 := rfl
  have he : (Nat.log2 q11EdgeS004G004082P05LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G004082P05LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 61441983952800363854380715452788016360969 : Int) - (Nat.log2 28393518191990735674788697294800006250000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G004082P05LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS004G004082P05LogDown_exact : rdn (q11EdgeS004G004082P05LogArgument / pow2z q11EdgeS004G004082P05LogK) = q11EdgeS004G004082P05LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G004082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G004082P05LogK]
  have hBridge8 : pow2z q11EdgeS004G004082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G004082P05LogArgument = N3.frac (61441983952800363854380715452788016360969) (28393518191990735674788697294800006250000) := rfl
  have hInt10 : (28393518191990735674788697294800006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (56787036383981471349577394589600012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (61441983952800363854380715452788016360969 : Int) * 1 * (56787036383981471349577394589600012500000 : Int) = (61441983952800363854380715452788016360969 : Int) * 28393518191990735674788697294800006250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G004082P05LogArgument / pow2z q11EdgeS004G004082P05LogK) = N3.frac (61441983952800363854380715452788016360969) (56787036383981471349577394589600012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (56787036383981471349577394589600012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1189640806978 : Int) * 56787036383981471349577394589600012500000 ≤ (61441983952800363854380715452788016360969 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1634166184175437079938749776257957674944 rfl
  have hInt18 : (61441983952800363854380715452788016360969 : Int) * 1099511627776 < ((1189640806978 : Int)+1) * 56787036383981471349577394589600012500000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 55152870199806034269638644813342054825055 rfl
  have hBridge19 : (rdn (q11EdgeS004G004082P05LogArgument / pow2z q11EdgeS004G004082P05LogK)) = N3.frac (1189640806978) 1099511627776 := root129_rdn_cert (1189640806978 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G004082P05LogDown = N3.frac (594820403489) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1189640806978 : Int) * 549755813888 = (594820403489 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G004082P05LogArgument / pow2z q11EdgeS004G004082P05LogK)) = q11EdgeS004G004082P05LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G004082P05LogUp_exact : rup (q11EdgeS004G004082P05LogArgument / pow2z q11EdgeS004G004082P05LogK) = q11EdgeS004G004082P05LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G004082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G004082P05LogK]
  have hBridge8 : pow2z q11EdgeS004G004082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G004082P05LogArgument = N3.frac (61441983952800363854380715452788016360969) (28393518191990735674788697294800006250000) := rfl
  have hInt10 : (28393518191990735674788697294800006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (56787036383981471349577394589600012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (61441983952800363854380715452788016360969 : Int) * 1 * (56787036383981471349577394589600012500000 : Int) = (61441983952800363854380715452788016360969 : Int) * 28393518191990735674788697294800006250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G004082P05LogArgument / pow2z q11EdgeS004G004082P05LogK) = N3.frac (61441983952800363854380715452788016360969) (56787036383981471349577394589600012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (56787036383981471349577394589600012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1189640806979 : Int)-1) * 56787036383981471349577394589600012500000 < (61441983952800363854380715452788016360969 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1634166184175437079938749776257957674943 rfl
  have hInt18 : (61441983952800363854380715452788016360969 : Int) * 1099511627776 ≤ (1189640806979 : Int) * 56787036383981471349577394589600012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 55152870199806034269638644813342054825056 rfl
  have hBridge19 : (rup (q11EdgeS004G004082P05LogArgument / pow2z q11EdgeS004G004082P05LogK)) = N3.frac (1189640806979) 1099511627776 := root129_rup_cert (1189640806979 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G004082P05LogUp = N3.frac (1189640806979) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1189640806979 : Int) * 1099511627776 = (1189640806979 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G004082P05LogArgument / pow2z q11EdgeS004G004082P05LogK)) = q11EdgeS004G004082P05LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G004082P05LogY_exact : logCoordinate q11EdgeS004G004082P05LogDown = q11EdgeS004G004082P05LogY := by
  have hBridge1 : q11EdgeS004G004082P05LogDown = N3.frac (594820403489) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((594820403489 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (45064589601 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS004G004082P05LogDown - (1 : Rat)) = N3.frac (45064589601) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((594820403489 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1144576217377 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS004G004082P05LogDown + (1 : Rat)) = N3.frac (1144576217377) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1144576217377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1144576217377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (45064589601 : Int) * 549755813888 * (1144576217377 : Int) = (45064589601 : Int) * 549755813888 * (1144576217377 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G004082P05LogDown - (1 : Rat)) / (q11EdgeS004G004082P05LogDown + (1 : Rat))) = N3.frac (45064589601) (1144576217377) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G004082P05LogDown = ((q11EdgeS004G004082P05LogDown - (1 : Rat)) / (q11EdgeS004G004082P05LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G004082P05LogDown = N3.frac (45064589601) (1144576217377) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G004082P05LogY = N3.frac (45064589601) (1144576217377) := rfl
  have hInt23 : (1144576217377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1144576217377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (45064589601 : Int) * 1144576217377 = (45064589601 : Int) * 1144576217377 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G004082P05LogDown = q11EdgeS004G004082P05LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G004082P05LogH0 : Rat := ((1486388950374807422306068277354753225744664867567349584788991827603108175883077624360990536897749571923454525375470839678988 : Rat) / 1485620577090297514594210532141502840333211109097303621794783228454382983175640646253475885880708468068887380918027577884865)
def q11EdgeS004G004082P05LogH1 : Rat := ((1135070065771190403030532288099992452791364997602636322519857734873468423513248291943755586260977569 : Rat) / 3402042427790414826789407698486340601133432057283142645734859586180829662905252609842239010342727555)
def q11EdgeS004G004082P05LogH2 : Rat := ((173316626055076195196369611625173900079047233138204837878090854244224658528 : Rat) / 865623494612785646211512992435703171361282014257632671366275604592676275265)
def q11EdgeS004G004082P05LogH3 : Rat := ((18901467756490616201159529545653612538074295936695 : Rat) / 132150738915795685046308845065972222466281795441357)
def q11EdgeS004G004082P05LogH4 : Rat := ((14428879246358616140414228 : Rat) / 129695417021119114119252771)
def q11EdgeS004G004082P05LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G004082P05LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G004082P05LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G004082P05LogP1 : Rat := ((2030817235906557339201 : Rat) / 1310054717385041556760129)
def q11EdgeS004G004082P05LogP2 : Rat := ((4124218645655149763752110067729196971318401 : Rat) / 1716243362542801104497517468389249642419244096641)
def q11EdgeS004G004082P05LogP3 : Rat := ((8375534310243676688422247822411747183213074125980072523529937601 : Rat) / 2248372713279962717432501279053774471068264972097747198353962609331626689)
def q11EdgeS004G004082P05LogP4 : Rat := ((17009179437169597767296816211786379554788823513432043680818613531865662930628121196801 : Rat) / 2945491279472220629254898440247913940375265850461595364272605702321064643208010917612328147482881)
def q11EdgeS004G004082P05LogP5 : Rat := ((34542534769631415216396727034015221817472550320653471150069417072131538389182266313898467065032662233096001 : Rat) / 3858754745689084453491455927640267117748600283369619796869566827154241514741923756502534768521320696282824366020850851649)
def q11EdgeS004G004082P05LogP6 : Rat := ((70149574982069021028914811136345184206033223440767564183683433797859514455172175318196787907490964848653688342570108506953635201 : Rat) / 5055179857821901438143509713476400516378586983470731943263362970172665449693001422454458805954224161557102817921235268068388621214919462857102721)
theorem q11EdgeS004G004082P05LogH6_exact : hsum (q11EdgeS004G004082P05LogY ^ 2) 6 0 = q11EdgeS004G004082P05LogH6 := by
  have hBridge1 : q11EdgeS004G004082P05LogY = N3.frac (45064589601) (1144576217377) := rfl
  have hInt2 : (1144576217377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1144576217377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1310054717385041556760129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (45064589601 : Int) * (45064589601 : Int) * (1310054717385041556760129 : Int) = (2030817235906557339201 : Int) * 1144576217377 * 1144576217377 := rfl
  have hBridge6 : (q11EdgeS004G004082P05LogY * q11EdgeS004G004082P05LogY) = N3.frac (2030817235906557339201) (1310054717385041556760129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G004082P05LogY ^ 2) = (q11EdgeS004G004082P05LogY * q11EdgeS004G004082P05LogY) := pow_two q11EdgeS004G004082P05LogY
  have hBridge8 : (q11EdgeS004G004082P05LogY ^ 2) = N3.frac (2030817235906557339201) (1310054717385041556760129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G004082P05LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G004082P05LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G004082P05LogH5_exact : hsum (q11EdgeS004G004082P05LogY ^ 2) 5 1 = q11EdgeS004G004082P05LogH5 := by
  have hBridge1 : q11EdgeS004G004082P05LogY = N3.frac (45064589601) (1144576217377) := rfl
  have hInt2 : (1144576217377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1144576217377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1310054717385041556760129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (45064589601 : Int) * (45064589601 : Int) * (1310054717385041556760129 : Int) = (2030817235906557339201 : Int) * 1144576217377 * 1144576217377 := rfl
  have hBridge6 : (q11EdgeS004G004082P05LogY * q11EdgeS004G004082P05LogY) = N3.frac (2030817235906557339201) (1310054717385041556760129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G004082P05LogY ^ 2) = (q11EdgeS004G004082P05LogY * q11EdgeS004G004082P05LogY) := pow_two q11EdgeS004G004082P05LogY
  have hBridge8 : (q11EdgeS004G004082P05LogY ^ 2) = N3.frac (2030817235906557339201) (1310054717385041556760129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G004082P05LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G004082P05LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1310054717385041556760129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2030817235906557339201 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1310054717385041556760129 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G004082P05LogY ^ 2) * q11EdgeS004G004082P05LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G004082P05LogY ^ 2) * q11EdgeS004G004082P05LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G004082P05LogY ^ 2) * q11EdgeS004G004082P05LogH6)) = q11EdgeS004G004082P05LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G004082P05LogY ^ 2) 5 0 q11EdgeS004G004082P05LogH6 q11EdgeS004G004082P05LogH5 q11EdgeS004G004082P05LogH6_exact hBridge32
theorem q11EdgeS004G004082P05LogH4_exact : hsum (q11EdgeS004G004082P05LogY ^ 2) 4 2 = q11EdgeS004G004082P05LogH4 := by
  have hBridge1 : q11EdgeS004G004082P05LogY = N3.frac (45064589601) (1144576217377) := rfl
  have hInt2 : (1144576217377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1144576217377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1310054717385041556760129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (45064589601 : Int) * (45064589601 : Int) * (1310054717385041556760129 : Int) = (2030817235906557339201 : Int) * 1144576217377 * 1144576217377 := rfl
  have hBridge6 : (q11EdgeS004G004082P05LogY * q11EdgeS004G004082P05LogY) = N3.frac (2030817235906557339201) (1310054717385041556760129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G004082P05LogY ^ 2) = (q11EdgeS004G004082P05LogY * q11EdgeS004G004082P05LogY) := pow_two q11EdgeS004G004082P05LogY
  have hBridge8 : (q11EdgeS004G004082P05LogY ^ 2) = N3.frac (2030817235906557339201) (1310054717385041556760129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G004082P05LogH4 = N3.frac (14428879246358616140414228) (129695417021119114119252771) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G004082P05LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1310054717385041556760129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (14410601891235457124361419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2030817235906557339201 : Int) * (1 : Int) * (14410601891235457124361419 : Int) = (2030817235906557339201 : Int) * 1310054717385041556760129 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G004082P05LogY ^ 2) * q11EdgeS004G004082P05LogH5) = N3.frac (2030817235906557339201) (14410601891235457124361419) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (14410601891235457124361419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (129695417021119114119252771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 14410601891235457124361419 + (2030817235906557339201 : Int) * 9) * (129695417021119114119252771 : Int) = (14428879246358616140414228 : Int) * 9 * 14410601891235457124361419 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G004082P05LogY ^ 2) * q11EdgeS004G004082P05LogH5)) = N3.frac (14428879246358616140414228) (129695417021119114119252771) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (129695417021119114119252771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (129695417021119114119252771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (14428879246358616140414228 : Int) * 129695417021119114119252771 = (14428879246358616140414228 : Int) * 129695417021119114119252771 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G004082P05LogY ^ 2) * q11EdgeS004G004082P05LogH5)) = q11EdgeS004G004082P05LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G004082P05LogY ^ 2) 4 1 q11EdgeS004G004082P05LogH5 q11EdgeS004G004082P05LogH4 q11EdgeS004G004082P05LogH5_exact hBridge32
theorem q11EdgeS004G004082P05LogH3_exact : hsum (q11EdgeS004G004082P05LogY ^ 2) 3 3 = q11EdgeS004G004082P05LogH3 := by
  have hBridge1 : q11EdgeS004G004082P05LogY = N3.frac (45064589601) (1144576217377) := rfl
  have hInt2 : (1144576217377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1144576217377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1310054717385041556760129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (45064589601 : Int) * (45064589601 : Int) * (1310054717385041556760129 : Int) = (2030817235906557339201 : Int) * 1144576217377 * 1144576217377 := rfl
  have hBridge6 : (q11EdgeS004G004082P05LogY * q11EdgeS004G004082P05LogY) = N3.frac (2030817235906557339201) (1310054717385041556760129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G004082P05LogY ^ 2) = (q11EdgeS004G004082P05LogY * q11EdgeS004G004082P05LogY) := pow_two q11EdgeS004G004082P05LogY
  have hBridge8 : (q11EdgeS004G004082P05LogY ^ 2) = N3.frac (2030817235906557339201) (1310054717385041556760129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G004082P05LogH3 = N3.frac (18901467756490616201159529545653612538074295936695) (132150738915795685046308845065972222466281795441357) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G004082P05LogH4 = N3.frac (14428879246358616140414228) (129695417021119114119252771) := rfl
  have hInt19 : (1310054717385041556760129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (129695417021119114119252771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (18878676987970812149472692152281746066611685063051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2030817235906557339201 : Int) * (14428879246358616140414228 : Int) * (18878676987970812149472692152281746066611685063051 : Int) = (3255824074257721669548199053123781637515839092 : Int) * 1310054717385041556760129 * 129695417021119114119252771 := rfl
  have hBridge23 : ((q11EdgeS004G004082P05LogY ^ 2) * q11EdgeS004G004082P05LogH4) = N3.frac (3255824074257721669548199053123781637515839092) (18878676987970812149472692152281746066611685063051) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (18878676987970812149472692152281746066611685063051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (132150738915795685046308845065972222466281795441357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 18878676987970812149472692152281746066611685063051 + (3255824074257721669548199053123781637515839092 : Int) * 7) * (132150738915795685046308845065972222466281795441357 : Int) = (18901467756490616201159529545653612538074295936695 : Int) * 7 * 18878676987970812149472692152281746066611685063051 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G004082P05LogY ^ 2) * q11EdgeS004G004082P05LogH4)) = N3.frac (18901467756490616201159529545653612538074295936695) (132150738915795685046308845065972222466281795441357) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (132150738915795685046308845065972222466281795441357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (132150738915795685046308845065972222466281795441357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (18901467756490616201159529545653612538074295936695 : Int) * 132150738915795685046308845065972222466281795441357 = (18901467756490616201159529545653612538074295936695 : Int) * 132150738915795685046308845065972222466281795441357 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G004082P05LogY ^ 2) * q11EdgeS004G004082P05LogH4)) = q11EdgeS004G004082P05LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G004082P05LogY ^ 2) 3 2 q11EdgeS004G004082P05LogH4 q11EdgeS004G004082P05LogH3 q11EdgeS004G004082P05LogH4_exact hBridge32
theorem q11EdgeS004G004082P05LogH2_exact : hsum (q11EdgeS004G004082P05LogY ^ 2) 2 4 = q11EdgeS004G004082P05LogH2 := by
  have hBridge1 : q11EdgeS004G004082P05LogY = N3.frac (45064589601) (1144576217377) := rfl
  have hInt2 : (1144576217377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1144576217377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1310054717385041556760129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (45064589601 : Int) * (45064589601 : Int) * (1310054717385041556760129 : Int) = (2030817235906557339201 : Int) * 1144576217377 * 1144576217377 := rfl
  have hBridge6 : (q11EdgeS004G004082P05LogY * q11EdgeS004G004082P05LogY) = N3.frac (2030817235906557339201) (1310054717385041556760129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G004082P05LogY ^ 2) = (q11EdgeS004G004082P05LogY * q11EdgeS004G004082P05LogY) := pow_two q11EdgeS004G004082P05LogY
  have hBridge8 : (q11EdgeS004G004082P05LogY ^ 2) = N3.frac (2030817235906557339201) (1310054717385041556760129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G004082P05LogH2 = N3.frac (173316626055076195196369611625173900079047233138204837878090854244224658528) (865623494612785646211512992435703171361282014257632671366275604592676275265) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G004082P05LogH3 = N3.frac (18901467756490616201159529545653612538074295936695) (132150738915795685046308845065972222466281795441357) := rfl
  have hInt19 : (1310054717385041556760129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (132150738915795685046308845065972222466281795441357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (173124698922557129242302598487140634272256402851526534273255120918535255053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2030817235906557339201 : Int) * (18901467756490616201159529545653612538074295936695 : Int) * (173124698922557129242302598487140634272256402851526534273255120918535255053 : Int) = (38385426503813190813402627606653161358166057335660720967146665137880695 : Int) * 1310054717385041556760129 * 132150738915795685046308845065972222466281795441357 := rfl
  have hBridge23 : ((q11EdgeS004G004082P05LogY ^ 2) * q11EdgeS004G004082P05LogH3) = N3.frac (38385426503813190813402627606653161358166057335660720967146665137880695) (173124698922557129242302598487140634272256402851526534273255120918535255053) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (173124698922557129242302598487140634272256402851526534273255120918535255053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (865623494612785646211512992435703171361282014257632671366275604592676275265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 173124698922557129242302598487140634272256402851526534273255120918535255053 + (38385426503813190813402627606653161358166057335660720967146665137880695 : Int) * 5) * (865623494612785646211512992435703171361282014257632671366275604592676275265 : Int) = (173316626055076195196369611625173900079047233138204837878090854244224658528 : Int) * 5 * 173124698922557129242302598487140634272256402851526534273255120918535255053 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G004082P05LogY ^ 2) * q11EdgeS004G004082P05LogH3)) = N3.frac (173316626055076195196369611625173900079047233138204837878090854244224658528) (865623494612785646211512992435703171361282014257632671366275604592676275265) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (865623494612785646211512992435703171361282014257632671366275604592676275265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (865623494612785646211512992435703171361282014257632671366275604592676275265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (173316626055076195196369611625173900079047233138204837878090854244224658528 : Int) * 865623494612785646211512992435703171361282014257632671366275604592676275265 = (173316626055076195196369611625173900079047233138204837878090854244224658528 : Int) * 865623494612785646211512992435703171361282014257632671366275604592676275265 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G004082P05LogY ^ 2) * q11EdgeS004G004082P05LogH3)) = q11EdgeS004G004082P05LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G004082P05LogY ^ 2) 2 3 q11EdgeS004G004082P05LogH3 q11EdgeS004G004082P05LogH2 q11EdgeS004G004082P05LogH3_exact hBridge32
theorem q11EdgeS004G004082P05LogH1_exact : hsum (q11EdgeS004G004082P05LogY ^ 2) 1 5 = q11EdgeS004G004082P05LogH1 := by
  have hBridge1 : q11EdgeS004G004082P05LogY = N3.frac (45064589601) (1144576217377) := rfl
  have hInt2 : (1144576217377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1144576217377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1310054717385041556760129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (45064589601 : Int) * (45064589601 : Int) * (1310054717385041556760129 : Int) = (2030817235906557339201 : Int) * 1144576217377 * 1144576217377 := rfl
  have hBridge6 : (q11EdgeS004G004082P05LogY * q11EdgeS004G004082P05LogY) = N3.frac (2030817235906557339201) (1310054717385041556760129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G004082P05LogY ^ 2) = (q11EdgeS004G004082P05LogY * q11EdgeS004G004082P05LogY) := pow_two q11EdgeS004G004082P05LogY
  have hBridge8 : (q11EdgeS004G004082P05LogY ^ 2) = N3.frac (2030817235906557339201) (1310054717385041556760129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G004082P05LogH1 = N3.frac (1135070065771190403030532288099992452791364997602636322519857734873468423513248291943755586260977569) (3402042427790414826789407698486340601133432057283142645734859586180829662905252609842239010342727555) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G004082P05LogH2 = N3.frac (173316626055076195196369611625173900079047233138204837878090854244224658528) (865623494612785646211512992435703171361282014257632671366275604592676275265) := rfl
  have hInt19 : (1310054717385041556760129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (865623494612785646211512992435703171361282014257632671366275604592676275265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1134014142596804942263135899495446867044477352427714215244953195393609887635084203280746336780909185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2030817235906557339201 : Int) * (173316626055076195196369611625173900079047233138204837878090854244224658528 : Int) * (1134014142596804942263135899495446867044477352427714215244953195393609887635084203280746336780909185 : Int) = (351974391461820255798796201515195248962548391640702424968179826619511959388029554336416493356128 : Int) * 1310054717385041556760129 * 865623494612785646211512992435703171361282014257632671366275604592676275265 := rfl
  have hBridge23 : ((q11EdgeS004G004082P05LogY ^ 2) * q11EdgeS004G004082P05LogH2) = N3.frac (351974391461820255798796201515195248962548391640702424968179826619511959388029554336416493356128) (1134014142596804942263135899495446867044477352427714215244953195393609887635084203280746336780909185) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1134014142596804942263135899495446867044477352427714215244953195393609887635084203280746336780909185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3402042427790414826789407698486340601133432057283142645734859586180829662905252609842239010342727555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1134014142596804942263135899495446867044477352427714215244953195393609887635084203280746336780909185 + (351974391461820255798796201515195248962548391640702424968179826619511959388029554336416493356128 : Int) * 3) * (3402042427790414826789407698486340601133432057283142645734859586180829662905252609842239010342727555 : Int) = (1135070065771190403030532288099992452791364997602636322519857734873468423513248291943755586260977569 : Int) * 3 * 1134014142596804942263135899495446867044477352427714215244953195393609887635084203280746336780909185 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G004082P05LogY ^ 2) * q11EdgeS004G004082P05LogH2)) = N3.frac (1135070065771190403030532288099992452791364997602636322519857734873468423513248291943755586260977569) (3402042427790414826789407698486340601133432057283142645734859586180829662905252609842239010342727555) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3402042427790414826789407698486340601133432057283142645734859586180829662905252609842239010342727555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3402042427790414826789407698486340601133432057283142645734859586180829662905252609842239010342727555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1135070065771190403030532288099992452791364997602636322519857734873468423513248291943755586260977569 : Int) * 3402042427790414826789407698486340601133432057283142645734859586180829662905252609842239010342727555 = (1135070065771190403030532288099992452791364997602636322519857734873468423513248291943755586260977569 : Int) * 3402042427790414826789407698486340601133432057283142645734859586180829662905252609842239010342727555 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G004082P05LogY ^ 2) * q11EdgeS004G004082P05LogH2)) = q11EdgeS004G004082P05LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G004082P05LogY ^ 2) 1 4 q11EdgeS004G004082P05LogH2 q11EdgeS004G004082P05LogH1 q11EdgeS004G004082P05LogH2_exact hBridge32
theorem q11EdgeS004G004082P05LogH0_exact : hsum (q11EdgeS004G004082P05LogY ^ 2) 0 6 = q11EdgeS004G004082P05LogH0 := by
  have hBridge1 : q11EdgeS004G004082P05LogY = N3.frac (45064589601) (1144576217377) := rfl
  have hInt2 : (1144576217377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1144576217377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1310054717385041556760129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (45064589601 : Int) * (45064589601 : Int) * (1310054717385041556760129 : Int) = (2030817235906557339201 : Int) * 1144576217377 * 1144576217377 := rfl
  have hBridge6 : (q11EdgeS004G004082P05LogY * q11EdgeS004G004082P05LogY) = N3.frac (2030817235906557339201) (1310054717385041556760129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G004082P05LogY ^ 2) = (q11EdgeS004G004082P05LogY * q11EdgeS004G004082P05LogY) := pow_two q11EdgeS004G004082P05LogY
  have hBridge8 : (q11EdgeS004G004082P05LogY ^ 2) = N3.frac (2030817235906557339201) (1310054717385041556760129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G004082P05LogH0 = N3.frac (1486388950374807422306068277354753225744664867567349584788991827603108175883077624360990536897749571923454525375470839678988) (1485620577090297514594210532141502840333211109097303621794783228454382983175640646253475885880708468068887380918027577884865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G004082P05LogH1 = N3.frac (1135070065771190403030532288099992452791364997602636322519857734873468423513248291943755586260977569) (3402042427790414826789407698486340601133432057283142645734859586180829662905252609842239010342727555) := rfl
  have hInt19 : (1310054717385041556760129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3402042427790414826789407698486340601133432057283142645734859586180829662905252609842239010342727555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1485620577090297514594210532141502840333211109097303621794783228454382983175640646253475885880708468068887380918027577884865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2030817235906557339201 : Int) * (1135070065771190403030532288099992452791364997602636322519857734873468423513248291943755586260977569 : Int) * (1485620577090297514594210532141502840333211109097303621794783228454382983175640646253475885880708468068887380918027577884865 : Int) = (768373284509907711857745213250385411453758470045962994208599148725192707436978107514651017041103854567144457443261794123 : Int) * 1310054717385041556760129 * 3402042427790414826789407698486340601133432057283142645734859586180829662905252609842239010342727555 := rfl
  have hBridge23 : ((q11EdgeS004G004082P05LogY ^ 2) * q11EdgeS004G004082P05LogH1) = N3.frac (768373284509907711857745213250385411453758470045962994208599148725192707436978107514651017041103854567144457443261794123) (1485620577090297514594210532141502840333211109097303621794783228454382983175640646253475885880708468068887380918027577884865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1485620577090297514594210532141502840333211109097303621794783228454382983175640646253475885880708468068887380918027577884865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1485620577090297514594210532141502840333211109097303621794783228454382983175640646253475885880708468068887380918027577884865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1485620577090297514594210532141502840333211109097303621794783228454382983175640646253475885880708468068887380918027577884865 + (768373284509907711857745213250385411453758470045962994208599148725192707436978107514651017041103854567144457443261794123 : Int) * 1) * (1485620577090297514594210532141502840333211109097303621794783228454382983175640646253475885880708468068887380918027577884865 : Int) = (1486388950374807422306068277354753225744664867567349584788991827603108175883077624360990536897749571923454525375470839678988 : Int) * 1 * 1485620577090297514594210532141502840333211109097303621794783228454382983175640646253475885880708468068887380918027577884865 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G004082P05LogY ^ 2) * q11EdgeS004G004082P05LogH1)) = N3.frac (1486388950374807422306068277354753225744664867567349584788991827603108175883077624360990536897749571923454525375470839678988) (1485620577090297514594210532141502840333211109097303621794783228454382983175640646253475885880708468068887380918027577884865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1485620577090297514594210532141502840333211109097303621794783228454382983175640646253475885880708468068887380918027577884865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1485620577090297514594210532141502840333211109097303621794783228454382983175640646253475885880708468068887380918027577884865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1486388950374807422306068277354753225744664867567349584788991827603108175883077624360990536897749571923454525375470839678988 : Int) * 1485620577090297514594210532141502840333211109097303621794783228454382983175640646253475885880708468068887380918027577884865 = (1486388950374807422306068277354753225744664867567349584788991827603108175883077624360990536897749571923454525375470839678988 : Int) * 1485620577090297514594210532141502840333211109097303621794783228454382983175640646253475885880708468068887380918027577884865 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G004082P05LogY ^ 2) * q11EdgeS004G004082P05LogH1)) = q11EdgeS004G004082P05LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G004082P05LogY ^ 2) 0 5 q11EdgeS004G004082P05LogH1 q11EdgeS004G004082P05LogH0 q11EdgeS004G004082P05LogH1_exact hBridge32
theorem q11EdgeS004G004082P05LogP0_exact : (q11EdgeS004G004082P05LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G004082P05LogP0 := by
  have hBridge1 : q11EdgeS004G004082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G004082P05LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G004082P05LogP1_exact : (q11EdgeS004G004082P05LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G004082P05LogP1 := by
  have hBridge1 : q11EdgeS004G004082P05LogP1 = N3.frac (2030817235906557339201) (1310054717385041556760129) := rfl
  have hBridge2 : q11EdgeS004G004082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G004082P05LogY = N3.frac (45064589601) (1144576217377) := rfl
  have hInt4 : (1144576217377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1144576217377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1310054717385041556760129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (45064589601 : Int) * (45064589601 : Int) * (1310054717385041556760129 : Int) = (2030817235906557339201 : Int) * 1144576217377 * 1144576217377 := rfl
  have hBridge8 : (q11EdgeS004G004082P05LogY * q11EdgeS004G004082P05LogY) = N3.frac (2030817235906557339201) (1310054717385041556760129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G004082P05LogY ^ 2) = (q11EdgeS004G004082P05LogY * q11EdgeS004G004082P05LogY) := pow_two q11EdgeS004G004082P05LogY
  have hBridge10 : (q11EdgeS004G004082P05LogY ^ 2) = N3.frac (2030817235906557339201) (1310054717385041556760129) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1310054717385041556760129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1310054717385041556760129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (2030817235906557339201 : Int) * (1310054717385041556760129 : Int) = (2030817235906557339201 : Int) * 1 * 1310054717385041556760129 := rfl
  have hBridge15 : (q11EdgeS004G004082P05LogP0 * (q11EdgeS004G004082P05LogY ^ 2)) = N3.frac (2030817235906557339201) (1310054717385041556760129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1310054717385041556760129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1310054717385041556760129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2030817235906557339201 : Int) * 1310054717385041556760129 = (2030817235906557339201 : Int) * 1310054717385041556760129 := rfl
  have hBridge19 : (q11EdgeS004G004082P05LogP0 * (q11EdgeS004G004082P05LogY ^ 2)) = q11EdgeS004G004082P05LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G004082P05LogY ^ 2) 0 q11EdgeS004G004082P05LogP0 q11EdgeS004G004082P05LogP1 q11EdgeS004G004082P05LogP0_exact hBridge19
theorem q11EdgeS004G004082P05LogP2_exact : (q11EdgeS004G004082P05LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G004082P05LogP2 := by
  have hBridge1 : q11EdgeS004G004082P05LogP2 = N3.frac (4124218645655149763752110067729196971318401) (1716243362542801104497517468389249642419244096641) := rfl
  have hBridge2 : q11EdgeS004G004082P05LogP1 = N3.frac (2030817235906557339201) (1310054717385041556760129) := rfl
  have hBridge3 : q11EdgeS004G004082P05LogY = N3.frac (45064589601) (1144576217377) := rfl
  have hInt4 : (1144576217377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1144576217377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1310054717385041556760129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (45064589601 : Int) * (45064589601 : Int) * (1310054717385041556760129 : Int) = (2030817235906557339201 : Int) * 1144576217377 * 1144576217377 := rfl
  have hBridge8 : (q11EdgeS004G004082P05LogY * q11EdgeS004G004082P05LogY) = N3.frac (2030817235906557339201) (1310054717385041556760129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G004082P05LogY ^ 2) = (q11EdgeS004G004082P05LogY * q11EdgeS004G004082P05LogY) := pow_two q11EdgeS004G004082P05LogY
  have hBridge10 : (q11EdgeS004G004082P05LogY ^ 2) = N3.frac (2030817235906557339201) (1310054717385041556760129) := hBridge9.trans hBridge8
  have hInt11 : (1310054717385041556760129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1310054717385041556760129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1716243362542801104497517468389249642419244096641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2030817235906557339201 : Int) * (2030817235906557339201 : Int) * (1716243362542801104497517468389249642419244096641 : Int) = (4124218645655149763752110067729196971318401 : Int) * 1310054717385041556760129 * 1310054717385041556760129 := rfl
  have hBridge15 : (q11EdgeS004G004082P05LogP1 * (q11EdgeS004G004082P05LogY ^ 2)) = N3.frac (4124218645655149763752110067729196971318401) (1716243362542801104497517468389249642419244096641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1716243362542801104497517468389249642419244096641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1716243362542801104497517468389249642419244096641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4124218645655149763752110067729196971318401 : Int) * 1716243362542801104497517468389249642419244096641 = (4124218645655149763752110067729196971318401 : Int) * 1716243362542801104497517468389249642419244096641 := rfl
  have hBridge19 : (q11EdgeS004G004082P05LogP1 * (q11EdgeS004G004082P05LogY ^ 2)) = q11EdgeS004G004082P05LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G004082P05LogY ^ 2) 1 q11EdgeS004G004082P05LogP1 q11EdgeS004G004082P05LogP2 q11EdgeS004G004082P05LogP1_exact hBridge19
theorem q11EdgeS004G004082P05LogP3_exact : (q11EdgeS004G004082P05LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G004082P05LogP3 := by
  have hBridge1 : q11EdgeS004G004082P05LogP3 = N3.frac (8375534310243676688422247822411747183213074125980072523529937601) (2248372713279962717432501279053774471068264972097747198353962609331626689) := rfl
  have hBridge2 : q11EdgeS004G004082P05LogP2 = N3.frac (4124218645655149763752110067729196971318401) (1716243362542801104497517468389249642419244096641) := rfl
  have hBridge3 : q11EdgeS004G004082P05LogY = N3.frac (45064589601) (1144576217377) := rfl
  have hInt4 : (1144576217377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1144576217377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1310054717385041556760129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (45064589601 : Int) * (45064589601 : Int) * (1310054717385041556760129 : Int) = (2030817235906557339201 : Int) * 1144576217377 * 1144576217377 := rfl
  have hBridge8 : (q11EdgeS004G004082P05LogY * q11EdgeS004G004082P05LogY) = N3.frac (2030817235906557339201) (1310054717385041556760129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G004082P05LogY ^ 2) = (q11EdgeS004G004082P05LogY * q11EdgeS004G004082P05LogY) := pow_two q11EdgeS004G004082P05LogY
  have hBridge10 : (q11EdgeS004G004082P05LogY ^ 2) = N3.frac (2030817235906557339201) (1310054717385041556760129) := hBridge9.trans hBridge8
  have hInt11 : (1716243362542801104497517468389249642419244096641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1310054717385041556760129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2248372713279962717432501279053774471068264972097747198353962609331626689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4124218645655149763752110067729196971318401 : Int) * (2030817235906557339201 : Int) * (2248372713279962717432501279053774471068264972097747198353962609331626689 : Int) = (8375534310243676688422247822411747183213074125980072523529937601 : Int) * 1716243362542801104497517468389249642419244096641 * 1310054717385041556760129 := rfl
  have hBridge15 : (q11EdgeS004G004082P05LogP2 * (q11EdgeS004G004082P05LogY ^ 2)) = N3.frac (8375534310243676688422247822411747183213074125980072523529937601) (2248372713279962717432501279053774471068264972097747198353962609331626689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2248372713279962717432501279053774471068264972097747198353962609331626689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2248372713279962717432501279053774471068264972097747198353962609331626689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8375534310243676688422247822411747183213074125980072523529937601 : Int) * 2248372713279962717432501279053774471068264972097747198353962609331626689 = (8375534310243676688422247822411747183213074125980072523529937601 : Int) * 2248372713279962717432501279053774471068264972097747198353962609331626689 := rfl
  have hBridge19 : (q11EdgeS004G004082P05LogP2 * (q11EdgeS004G004082P05LogY ^ 2)) = q11EdgeS004G004082P05LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G004082P05LogY ^ 2) 2 q11EdgeS004G004082P05LogP2 q11EdgeS004G004082P05LogP3 q11EdgeS004G004082P05LogP2_exact hBridge19
theorem q11EdgeS004G004082P05LogP4_exact : (q11EdgeS004G004082P05LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G004082P05LogP4 := by
  have hBridge1 : q11EdgeS004G004082P05LogP4 = N3.frac (17009179437169597767296816211786379554788823513432043680818613531865662930628121196801) (2945491279472220629254898440247913940375265850461595364272605702321064643208010917612328147482881) := rfl
  have hBridge2 : q11EdgeS004G004082P05LogP3 = N3.frac (8375534310243676688422247822411747183213074125980072523529937601) (2248372713279962717432501279053774471068264972097747198353962609331626689) := rfl
  have hBridge3 : q11EdgeS004G004082P05LogY = N3.frac (45064589601) (1144576217377) := rfl
  have hInt4 : (1144576217377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1144576217377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1310054717385041556760129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (45064589601 : Int) * (45064589601 : Int) * (1310054717385041556760129 : Int) = (2030817235906557339201 : Int) * 1144576217377 * 1144576217377 := rfl
  have hBridge8 : (q11EdgeS004G004082P05LogY * q11EdgeS004G004082P05LogY) = N3.frac (2030817235906557339201) (1310054717385041556760129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G004082P05LogY ^ 2) = (q11EdgeS004G004082P05LogY * q11EdgeS004G004082P05LogY) := pow_two q11EdgeS004G004082P05LogY
  have hBridge10 : (q11EdgeS004G004082P05LogY ^ 2) = N3.frac (2030817235906557339201) (1310054717385041556760129) := hBridge9.trans hBridge8
  have hInt11 : (2248372713279962717432501279053774471068264972097747198353962609331626689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1310054717385041556760129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2945491279472220629254898440247913940375265850461595364272605702321064643208010917612328147482881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8375534310243676688422247822411747183213074125980072523529937601 : Int) * (2030817235906557339201 : Int) * (2945491279472220629254898440247913940375265850461595364272605702321064643208010917612328147482881 : Int) = (17009179437169597767296816211786379554788823513432043680818613531865662930628121196801 : Int) * 2248372713279962717432501279053774471068264972097747198353962609331626689 * 1310054717385041556760129 := rfl
  have hBridge15 : (q11EdgeS004G004082P05LogP3 * (q11EdgeS004G004082P05LogY ^ 2)) = N3.frac (17009179437169597767296816211786379554788823513432043680818613531865662930628121196801) (2945491279472220629254898440247913940375265850461595364272605702321064643208010917612328147482881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2945491279472220629254898440247913940375265850461595364272605702321064643208010917612328147482881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2945491279472220629254898440247913940375265850461595364272605702321064643208010917612328147482881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (17009179437169597767296816211786379554788823513432043680818613531865662930628121196801 : Int) * 2945491279472220629254898440247913940375265850461595364272605702321064643208010917612328147482881 = (17009179437169597767296816211786379554788823513432043680818613531865662930628121196801 : Int) * 2945491279472220629254898440247913940375265850461595364272605702321064643208010917612328147482881 := rfl
  have hBridge19 : (q11EdgeS004G004082P05LogP3 * (q11EdgeS004G004082P05LogY ^ 2)) = q11EdgeS004G004082P05LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G004082P05LogY ^ 2) 3 q11EdgeS004G004082P05LogP3 q11EdgeS004G004082P05LogP4 q11EdgeS004G004082P05LogP3_exact hBridge19
theorem q11EdgeS004G004082P05LogP5_exact : (q11EdgeS004G004082P05LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G004082P05LogP5 := by
  have hBridge1 : q11EdgeS004G004082P05LogP5 = N3.frac (34542534769631415216396727034015221817472550320653471150069417072131538389182266313898467065032662233096001) (3858754745689084453491455927640267117748600283369619796869566827154241514741923756502534768521320696282824366020850851649) := rfl
  have hBridge2 : q11EdgeS004G004082P05LogP4 = N3.frac (17009179437169597767296816211786379554788823513432043680818613531865662930628121196801) (2945491279472220629254898440247913940375265850461595364272605702321064643208010917612328147482881) := rfl
  have hBridge3 : q11EdgeS004G004082P05LogY = N3.frac (45064589601) (1144576217377) := rfl
  have hInt4 : (1144576217377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1144576217377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1310054717385041556760129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (45064589601 : Int) * (45064589601 : Int) * (1310054717385041556760129 : Int) = (2030817235906557339201 : Int) * 1144576217377 * 1144576217377 := rfl
  have hBridge8 : (q11EdgeS004G004082P05LogY * q11EdgeS004G004082P05LogY) = N3.frac (2030817235906557339201) (1310054717385041556760129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G004082P05LogY ^ 2) = (q11EdgeS004G004082P05LogY * q11EdgeS004G004082P05LogY) := pow_two q11EdgeS004G004082P05LogY
  have hBridge10 : (q11EdgeS004G004082P05LogY ^ 2) = N3.frac (2030817235906557339201) (1310054717385041556760129) := hBridge9.trans hBridge8
  have hInt11 : (2945491279472220629254898440247913940375265850461595364272605702321064643208010917612328147482881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1310054717385041556760129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3858754745689084453491455927640267117748600283369619796869566827154241514741923756502534768521320696282824366020850851649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (17009179437169597767296816211786379554788823513432043680818613531865662930628121196801 : Int) * (2030817235906557339201 : Int) * (3858754745689084453491455927640267117748600283369619796869566827154241514741923756502534768521320696282824366020850851649 : Int) = (34542534769631415216396727034015221817472550320653471150069417072131538389182266313898467065032662233096001 : Int) * 2945491279472220629254898440247913940375265850461595364272605702321064643208010917612328147482881 * 1310054717385041556760129 := rfl
  have hBridge15 : (q11EdgeS004G004082P05LogP4 * (q11EdgeS004G004082P05LogY ^ 2)) = N3.frac (34542534769631415216396727034015221817472550320653471150069417072131538389182266313898467065032662233096001) (3858754745689084453491455927640267117748600283369619796869566827154241514741923756502534768521320696282824366020850851649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3858754745689084453491455927640267117748600283369619796869566827154241514741923756502534768521320696282824366020850851649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3858754745689084453491455927640267117748600283369619796869566827154241514741923756502534768521320696282824366020850851649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (34542534769631415216396727034015221817472550320653471150069417072131538389182266313898467065032662233096001 : Int) * 3858754745689084453491455927640267117748600283369619796869566827154241514741923756502534768521320696282824366020850851649 = (34542534769631415216396727034015221817472550320653471150069417072131538389182266313898467065032662233096001 : Int) * 3858754745689084453491455927640267117748600283369619796869566827154241514741923756502534768521320696282824366020850851649 := rfl
  have hBridge19 : (q11EdgeS004G004082P05LogP4 * (q11EdgeS004G004082P05LogY ^ 2)) = q11EdgeS004G004082P05LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G004082P05LogY ^ 2) 4 q11EdgeS004G004082P05LogP4 q11EdgeS004G004082P05LogP5 q11EdgeS004G004082P05LogP4_exact hBridge19
theorem q11EdgeS004G004082P05LogP6_exact : (q11EdgeS004G004082P05LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G004082P05LogP6 := by
  have hBridge1 : q11EdgeS004G004082P05LogP6 = N3.frac (70149574982069021028914811136345184206033223440767564183683433797859514455172175318196787907490964848653688342570108506953635201) (5055179857821901438143509713476400516378586983470731943263362970172665449693001422454458805954224161557102817921235268068388621214919462857102721) := rfl
  have hBridge2 : q11EdgeS004G004082P05LogP5 = N3.frac (34542534769631415216396727034015221817472550320653471150069417072131538389182266313898467065032662233096001) (3858754745689084453491455927640267117748600283369619796869566827154241514741923756502534768521320696282824366020850851649) := rfl
  have hBridge3 : q11EdgeS004G004082P05LogY = N3.frac (45064589601) (1144576217377) := rfl
  have hInt4 : (1144576217377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1144576217377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1310054717385041556760129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (45064589601 : Int) * (45064589601 : Int) * (1310054717385041556760129 : Int) = (2030817235906557339201 : Int) * 1144576217377 * 1144576217377 := rfl
  have hBridge8 : (q11EdgeS004G004082P05LogY * q11EdgeS004G004082P05LogY) = N3.frac (2030817235906557339201) (1310054717385041556760129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G004082P05LogY ^ 2) = (q11EdgeS004G004082P05LogY * q11EdgeS004G004082P05LogY) := pow_two q11EdgeS004G004082P05LogY
  have hBridge10 : (q11EdgeS004G004082P05LogY ^ 2) = N3.frac (2030817235906557339201) (1310054717385041556760129) := hBridge9.trans hBridge8
  have hInt11 : (3858754745689084453491455927640267117748600283369619796869566827154241514741923756502534768521320696282824366020850851649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1310054717385041556760129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5055179857821901438143509713476400516378586983470731943263362970172665449693001422454458805954224161557102817921235268068388621214919462857102721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (34542534769631415216396727034015221817472550320653471150069417072131538389182266313898467065032662233096001 : Int) * (2030817235906557339201 : Int) * (5055179857821901438143509713476400516378586983470731943263362970172665449693001422454458805954224161557102817921235268068388621214919462857102721 : Int) = (70149574982069021028914811136345184206033223440767564183683433797859514455172175318196787907490964848653688342570108506953635201 : Int) * 3858754745689084453491455927640267117748600283369619796869566827154241514741923756502534768521320696282824366020850851649 * 1310054717385041556760129 := rfl
  have hBridge15 : (q11EdgeS004G004082P05LogP5 * (q11EdgeS004G004082P05LogY ^ 2)) = N3.frac (70149574982069021028914811136345184206033223440767564183683433797859514455172175318196787907490964848653688342570108506953635201) (5055179857821901438143509713476400516378586983470731943263362970172665449693001422454458805954224161557102817921235268068388621214919462857102721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5055179857821901438143509713476400516378586983470731943263362970172665449693001422454458805954224161557102817921235268068388621214919462857102721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5055179857821901438143509713476400516378586983470731943263362970172665449693001422454458805954224161557102817921235268068388621214919462857102721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (70149574982069021028914811136345184206033223440767564183683433797859514455172175318196787907490964848653688342570108506953635201 : Int) * 5055179857821901438143509713476400516378586983470731943263362970172665449693001422454458805954224161557102817921235268068388621214919462857102721 = (70149574982069021028914811136345184206033223440767564183683433797859514455172175318196787907490964848653688342570108506953635201 : Int) * 5055179857821901438143509713476400516378586983470731943263362970172665449693001422454458805954224161557102817921235268068388621214919462857102721 := rfl
  have hBridge19 : (q11EdgeS004G004082P05LogP5 * (q11EdgeS004G004082P05LogY ^ 2)) = q11EdgeS004G004082P05LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G004082P05LogY ^ 2) 5 q11EdgeS004G004082P05LogP5 q11EdgeS004G004082P05LogP6 q11EdgeS004G004082P05LogP5_exact hBridge19
def q11EdgeS004G004082P05LogPositive : QI := ⟨((848748751663 : Rat) / 1099511627776), ((848748751665 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G004082P05LogPositive_exact : logPos q11EdgeS004G004082P05LogArgument q11EdgeS004G004082P05LogK = q11EdgeS004G004082P05LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G004082P05LogArgument q11EdgeS004G004082P05LogK q11EdgeS004G004082P05LogDown q11EdgeS004G004082P05LogUp q11EdgeS004G004082P05LogY q11EdgeS004G004082P05LogH0 q11EdgeS004G004082P05LogP6 q11EdgeS004G004082P05LogPositive
    q11EdgeS004G004082P05LogDown_exact q11EdgeS004G004082P05LogUp_exact q11EdgeS004G004082P05LogY_exact q11EdgeS004G004082P05LogH0_exact q11EdgeS004G004082P05LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G004082P05LogDown = N3.frac (594820403489) (549755813888) := rfl
  have hBridge5 : q11EdgeS004G004082P05LogUp = N3.frac (1189640806979) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G004082P05LogY = N3.frac (45064589601) (1144576217377) := rfl
  have hBridge7 : q11EdgeS004G004082P05LogH0 = N3.frac (1486388950374807422306068277354753225744664867567349584788991827603108175883077624360990536897749571923454525375470839678988) (1485620577090297514594210532141502840333211109097303621794783228454382983175640646253475885880708468068887380918027577884865) := rfl
  have hBridge8 : q11EdgeS004G004082P05LogP6 = N3.frac (70149574982069021028914811136345184206033223440767564183683433797859514455172175318196787907490964848653688342570108506953635201) (5055179857821901438143509713476400516378586983470731943263362970172665449693001422454458805954224161557102817921235268068388621214919462857102721) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (594820403489 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 594820403488 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G004082P05LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (1144576217377 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1144576217376 rfl
  have hInt15 : (0 : Int) * 1144576217377 ≤ (45064589601 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 45064589601 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS004G004082P05LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (1144576217377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1485620577090297514594210532141502840333211109097303621794783228454382983175640646253475885880708468068887380918027577884865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1700405980583448554221785943982095600300688361518586652463955203375997709079651802097455176199625420639179506312164534803228040118299105 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (45064589601 : Int) * (1486388950374807422306068277354753225744664867567349584788991827603108175883077624360990536897749571923454525375470839678988 : Int) * (1700405980583448554221785943982095600300688361518586652463955203375997709079651802097455176199625420639179506312164534803228040118299105 : Int) = (66983508036101851615631659930876996004814229872205624265813668893477013458178618902654078419141732159203910372231833822276460803003788 : Int) * 1144576217377 * 1485620577090297514594210532141502840333211109097303621794783228454382983175640646253475885880708468068887380918027577884865 := rfl
  have hBridge21 : (q11EdgeS004G004082P05LogY * q11EdgeS004G004082P05LogH0) = N3.frac (66983508036101851615631659930876996004814229872205624265813668893477013458178618902654078419141732159203910372231833822276460803003788) (1700405980583448554221785943982095600300688361518586652463955203375997709079651802097455176199625420639179506312164534803228040118299105) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1700405980583448554221785943982095600300688361518586652463955203375997709079651802097455176199625420639179506312164534803228040118299105 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1700405980583448554221785943982095600300688361518586652463955203375997709079651802097455176199625420639179506312164534803228040118299105 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (66983508036101851615631659930876996004814229872205624265813668893477013458178618902654078419141732159203910372231833822276460803003788 : Int) * (1700405980583448554221785943982095600300688361518586652463955203375997709079651802097455176199625420639179506312164534803228040118299105 : Int) = (133967016072203703231263319861753992009628459744411248531627337786954026916357237805308156838283464318407820744463667644552921606007576 : Int) * 1 * 1700405980583448554221785943982095600300688361518586652463955203375997709079651802097455176199625420639179506312164534803228040118299105 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS004G004082P05LogY * q11EdgeS004G004082P05LogH0)) = N3.frac (133967016072203703231263319861753992009628459744411248531627337786954026916357237805308156838283464318407820744463667644552921606007576) (1700405980583448554221785943982095600300688361518586652463955203375997709079651802097455176199625420639179506312164534803228040118299105) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (1144576217377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (5055179857821901438143509713476400516378586983470731943263362970172665449693001422454458805954224161557102817921235268068388621214919462857102721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (5786038639826192614216014693133675583794052624021099190609904565708401096971314254022804851166753935849768081723355029449002841417800972954679281479714182817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (45064589601 : Int) * (70149574982069021028914811136345184206033223440767564183683433797859514455172175318196787907490964848653688342570108506953635201 : Int) * (5786038639826192614216014693133675583794052624021099190609904565708401096971314254022804851166753935849768081723355029449002841417800972954679281479714182817 : Int) = (3161261807251517366523884718249820181317634242529323412370120524602991811175461192508959834407519884520095542532879837435904425068132144801 : Int) * 1144576217377 * 5055179857821901438143509713476400516378586983470731943263362970172665449693001422454458805954224161557102817921235268068388621214919462857102721 := rfl
  have hBridge31 : (q11EdgeS004G004082P05LogY * q11EdgeS004G004082P05LogP6) = N3.frac (3161261807251517366523884718249820181317634242529323412370120524602991811175461192508959834407519884520095542532879837435904425068132144801) (5786038639826192614216014693133675583794052624021099190609904565708401096971314254022804851166753935849768081723355029449002841417800972954679281479714182817) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (1144576217377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1144576217377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1310054717385041556760129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (45064589601 : Int) * (45064589601 : Int) * (1310054717385041556760129 : Int) = (2030817235906557339201 : Int) * 1144576217377 * 1144576217377 := rfl
  have hBridge36 : (q11EdgeS004G004082P05LogY * q11EdgeS004G004082P05LogY) = N3.frac (2030817235906557339201) (1310054717385041556760129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS004G004082P05LogY ^ 2) = (q11EdgeS004G004082P05LogY * q11EdgeS004G004082P05LogY) := pow_two q11EdgeS004G004082P05LogY
  have hBridge38 : (q11EdgeS004G004082P05LogY ^ 2) = N3.frac (2030817235906557339201) (1310054717385041556760129) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1310054717385041556760129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1310054717385041556760129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 1310054717385041556760129 - (2030817235906557339201 : Int) * 1) * (1310054717385041556760129 : Int) = (1308023900149134999420928 : Int) * 1 * 1310054717385041556760129 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS004G004082P05LogY ^ 2)) = N3.frac (1308023900149134999420928) (1310054717385041556760129) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (5786038639826192614216014693133675583794052624021099190609904565708401096971314254022804851166753935849768081723355029449002841417800972954679281479714182817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1310054717385041556760129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (5777069253401757657849862398852180630762595741598427872679484426179445815743645484768284742237540443121957516782510691814279938814482412867732907472185196544 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1308023900149134999420928 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3161261807251517366523884718249820181317634242529323412370120524602991811175461192508959834407519884520095542532879837435904425068132144801 : Int) * 1310054717385041556760129 * (5777069253401757657849862398852180630762595741598427872679484426179445815743645484768284742237540443121957516782510691814279938814482412867732907472185196544 : Int) = (3161261807251517366523884718249820181317634242529323412370120524602991811175461192508959834407519884520095542532879837435904425068132144801 : Int) * 5786038639826192614216014693133675583794052624021099190609904565708401096971314254022804851166753935849768081723355029449002841417800972954679281479714182817 * (1308023900149134999420928 : Int) := rfl
  have hBridge49 : ((q11EdgeS004G004082P05LogY * q11EdgeS004G004082P05LogP6) / ((1 : Rat) - (q11EdgeS004G004082P05LogY ^ 2))) = N3.frac (3161261807251517366523884718249820181317634242529323412370120524602991811175461192508959834407519884520095542532879837435904425068132144801) (5777069253401757657849862398852180630762595741598427872679484426179445815743645484768284742237540443121957516782510691814279938814482412867732907472185196544) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (5777069253401757657849862398852180630762595741598427872679484426179445815743645484768284742237540443121957516782510691814279938814482412867732907472185196544 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (2888534626700878828924931199426090315381297870799213936339742213089722907871822742384142371118770221560978758391255345907139969407241206433866453736092598272 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (3161261807251517366523884718249820181317634242529323412370120524602991811175461192508959834407519884520095542532879837435904425068132144801 : Int) * (2888534626700878828924931199426090315381297870799213936339742213089722907871822742384142371118770221560978758391255345907139969407241206433866453736092598272 : Int) = (3161261807251517366523884718249820181317634242529323412370120524602991811175461192508959834407519884520095542532879837435904425068132144801 : Int) * 1 * 5777069253401757657849862398852180630762595741598427872679484426179445815743645484768284742237540443121957516782510691814279938814482412867732907472185196544 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS004G004082P05LogY * q11EdgeS004G004082P05LogP6) / ((1 : Rat) - (q11EdgeS004G004082P05LogY ^ 2)))) = N3.frac (3161261807251517366523884718249820181317634242529323412370120524602991811175461192508959834407519884520095542532879837435904425068132144801) (2888534626700878828924931199426090315381297870799213936339742213089722907871822742384142371118770221560978758391255345907139969407241206433866453736092598272) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge60 : (q11EdgeS004G004082P05LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS004G004082P05LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge61 : (q11EdgeS004G004082P05LogK : Rat) = N3.frac (1) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS004G004082P05LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1189640806979 : Int) * 549755813888 - (594820403489 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge70 : (q11EdgeS004G004082P05LogUp - q11EdgeS004G004082P05LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1189640806978 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (594820403489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 549755813888 * (1189640806978 : Int) = (1 : Int) * 1099511627776 * (594820403489 : Int) := rfl
  have hBridge76 : ((q11EdgeS004G004082P05LogUp - q11EdgeS004G004082P05LogDown) / q11EdgeS004G004082P05LogDown) = N3.frac (1) (1189640806978) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (1700405980583448554221785943982095600300688361518586652463955203375997709079651802097455176199625420639179506312164534803228040118299105 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (2888534626700878828924931199426090315381297870799213936339742213089722907871822742384142371118770221560978758391255345907139969407241206433866453736092598272 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1112085831279838349136098511779044771421799680257697365490800752039543319530651755817894812880726535300976821980633308174248888221787864477038584688395650334720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((133967016072203703231263319861753992009628459744411248531627337786954026916357237805308156838283464318407820744463667644552921606007576 : Int) * 2888534626700878828924931199426090315381297870799213936339742213089722907871822742384142371118770221560978758391255345907139969407241206433866453736092598272 - (3161261807251517366523884718249820181317634242529323412370120524602991811175461192508959834407519884520095542532879837435904425068132144801 : Int) * 1700405980583448554221785943982095600300688361518586652463955203375997709079651802097455176199625420639179506312164534803228040118299105) * (1112085831279838349136098511779044771421799680257697365490800752039543319530651755817894812880726535300976821980633308174248888221787864477038584688395650334720 : Int) = (87616029427052868962589804669640928807830195426443298788306648539889240196998323550113407894951950815528783220675613488597447012599576588432691562032114726879 : Int) * 1700405980583448554221785943982095600300688361518586652463955203375997709079651802097455176199625420639179506312164534803228040118299105 * 2888534626700878828924931199426090315381297870799213936339742213089722907871822742384142371118770221560978758391255345907139969407241206433866453736092598272 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS004G004082P05LogY * q11EdgeS004G004082P05LogH0)) - ((2 : Rat) * ((q11EdgeS004G004082P05LogY * q11EdgeS004G004082P05LogP6) / ((1 : Rat) - (q11EdgeS004G004082P05LogY ^ 2))))) = N3.frac (87616029427052868962589804669640928807830195426443298788306648539889240196998323550113407894951950815528783220675613488597447012599576588432691562032114726879) (1112085831279838349136098511779044771421799680257697365490800752039543319530651755817894812880726535300976821980633308174248888221787864477038584688395650334720) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS004G004082P05LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (1112085831279838349136098511779044771421799680257697365490800752039543319530651755817894812880726535300976821980633308174248888221787864477038584688395650334720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (106056769493087611116037226846603848592929809594888435887413096622423488572182822782315713203499463586900407980025606934952629873446260879234178990211072000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((87616029427052868962589804669640928807830195426443298788306648539889240196998323550113407894951950815528783220675613488597447012599576588432691562032114726879 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 1112085831279838349136098511779044771421799680257697365490800752039543319530651755817894812880726535300976821980633308174248888221787864477038584688395650334720) * (106056769493087611116037226846603848592929809594888435887413096622423488572182822782315713203499463586900407980025606934952629873446260879234178990211072000000000000000000000 : Int) = (81868666450437150613439814170097136596193855094189029879815342271201143816507996514444531212518755532706170611074585482591634467021289680083409689475609939179199699935124399 : Int) * 1112085831279838349136098511779044771421799680257697365490800752039543319530651755817894812880726535300976821980633308174248888221787864477038584688395650334720 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS004G004082P05LogY * q11EdgeS004G004082P05LogH0)) - ((2 : Rat) * ((q11EdgeS004G004082P05LogY * q11EdgeS004G004082P05LogP6) / ((1 : Rat) - (q11EdgeS004G004082P05LogY ^ 2))))) + ((q11EdgeS004G004082P05LogK : Rat) * L2.lo)) = N3.frac (81868666450437150613439814170097136596193855094189029879815342271201143816507996514444531212518755532706170611074585482591634467021289680083409689475609939179199699935124399) (106056769493087611116037226846603848592929809594888435887413096622423488572182822782315713203499463586900407980025606934952629873446260879234178990211072000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (1700405980583448554221785943982095600300688361518586652463955203375997709079651802097455176199625420639179506312164534803228040118299105 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (2888534626700878828924931199426090315381297870799213936339742213089722907871822742384142371118770221560978758391255345907139969407241206433866453736092598272 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1112085831279838349136098511779044771421799680257697365490800752039543319530651755817894812880726535300976821980633308174248888221787864477038584688395650334720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((133967016072203703231263319861753992009628459744411248531627337786954026916357237805308156838283464318407820744463667644552921606007576 : Int) * 2888534626700878828924931199426090315381297870799213936339742213089722907871822742384142371118770221560978758391255345907139969407241206433866453736092598272 + (3161261807251517366523884718249820181317634242529323412370120524602991811175461192508959834407519884520095542532879837435904425068132144801 : Int) * 1700405980583448554221785943982095600300688361518586652463955203375997709079651802097455176199625420639179506312164534803228040118299105) * (1112085831279838349136098511779044771421799680257697365490800752039543319530651755817894812880726535300976821980633308174248888221787864477038584688395650334720 : Int) = (87616029427052871396761396253309301031221428478804838402885015287468267721991127494417102500057069047427855714465924569071014762917051414079098864493866223649 : Int) * 1700405980583448554221785943982095600300688361518586652463955203375997709079651802097455176199625420639179506312164534803228040118299105 * 2888534626700878828924931199426090315381297870799213936339742213089722907871822742384142371118770221560978758391255345907139969407241206433866453736092598272 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS004G004082P05LogY * q11EdgeS004G004082P05LogH0)) + ((2 : Rat) * ((q11EdgeS004G004082P05LogY * q11EdgeS004G004082P05LogP6) / ((1 : Rat) - (q11EdgeS004G004082P05LogY ^ 2))))) = N3.frac (87616029427052871396761396253309301031221428478804838402885015287468267721991127494417102500057069047427855714465924569071014762917051414079098864493866223649) (1112085831279838349136098511779044771421799680257697365490800752039543319530651755817894812880726535300976821980633308174248888221787864477038584688395650334720) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (1112085831279838349136098511779044771421799680257697365490800752039543319530651755817894812880726535300976821980633308174248888221787864477038584688395650334720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1189640806978 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1112085831279838349136098511779044771421799680257697365490800752039543319530651755817894812880726535300976821980633308174248888221787864477038584688395650334720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((87616029427052871396761396253309301031221428478804838402885015287468267721991127494417102500057069047427855714465924569071014762917051414079098864493866223649 : Int) * 1189640806978 + (1 : Int) * 1112085831279838349136098511779044771421799680257697365490800752039543319530651755817894812880726535300976821980633308174248888221787864477038584688395650334720) * (1112085831279838349136098511779044771421799680257697365490800752039543319530651755817894812880726535300976821980633308174248888221787864477038584688395650334720 : Int) = (87616029427987679470557072738337275861316223821247967270598315072233042815406671680256209923938801423313079234350151051744188810142768947203997504765363193889 : Int) * 1112085831279838349136098511779044771421799680257697365490800752039543319530651755817894812880726535300976821980633308174248888221787864477038584688395650334720 * 1189640806978 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS004G004082P05LogY * q11EdgeS004G004082P05LogH0)) + ((2 : Rat) * ((q11EdgeS004G004082P05LogY * q11EdgeS004G004082P05LogP6) / ((1 : Rat) - (q11EdgeS004G004082P05LogY ^ 2))))) + ((q11EdgeS004G004082P05LogUp - q11EdgeS004G004082P05LogDown) / q11EdgeS004G004082P05LogDown)) = N3.frac (87616029427987679470557072738337275861316223821247967270598315072233042815406671680256209923938801423313079234350151051744188810142768947203997504765363193889) (1112085831279838349136098511779044771421799680257697365490800752039543319530651755817894812880726535300976821980633308174248888221787864477038584688395650334720) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS004G004082P05LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (1112085831279838349136098511779044771421799680257697365490800752039543319530651755817894812880726535300976821980633308174248888221787864477038584688395650334720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (106056769493087611116037226846603848592929809594888435887413096622423488572182822782315713203499463586900407980025606934952629873446260879234178990211072000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((87616029427987679470557072738337275861316223821247967270598315072233042815406671680256209923938801423313079234350151051744188810142768947203997504765363193889 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 1112085831279838349136098511779044771421799680257697365490800752039543319530651755817894812880726535300976821980633308174248888221787864477038584688395650334720) * (106056769493087611116037226846603848592929809594888435887413096622423488572182822782315713203499463586900407980025606934952629873446260879234178990211072000000000000000000000 : Int) = (81868666450526301090761377309056657451393871774580695648792838057162437989166835633610175414609734380553364407857581097449090542644213117864319688460427094205353129413616721 : Int) * 1112085831279838349136098511779044771421799680257697365490800752039543319530651755817894812880726535300976821980633308174248888221787864477038584688395650334720 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS004G004082P05LogY * q11EdgeS004G004082P05LogH0)) + ((2 : Rat) * ((q11EdgeS004G004082P05LogY * q11EdgeS004G004082P05LogP6) / ((1 : Rat) - (q11EdgeS004G004082P05LogY ^ 2))))) + ((q11EdgeS004G004082P05LogUp - q11EdgeS004G004082P05LogDown) / q11EdgeS004G004082P05LogDown)) + ((q11EdgeS004G004082P05LogK : Rat) * L2.hi)) = N3.frac (81868666450526301090761377309056657451393871774580695648792838057162437989166835633610175414609734380553364407857581097449090542644213117864319688460427094205353129413616721) (106056769493087611116037226846603848592929809594888435887413096622423488572182822782315713203499463586900407980025606934952629873446260879234178990211072000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (106056769493087611116037226846603848592929809594888435887413096622423488572182822782315713203499463586900407980025606934952629873446260879234178990211072000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (848748751663 : Int) * 106056769493087611116037226846603848592929809594888435887413096622423488572182822782315713203499463586900407980025606934952629873446260879234178990211072000000000000000000000 ≤ (81868666450437150613439814170097136596193855094189029879815342271201143816507996514444531212518755532706170611074585482591634467021289680083409689475609939179199699935124399 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 101900255539088495279086718577090679218610336601593254227812905032067204215422836118039482223722062350052771693826276788568813230297857743269323196353483436639389541543706624 rfl
  have hInt114 : (81868666450437150613439814170097136596193855094189029879815342271201143816507996514444531212518755532706170611074585482591634467021289680083409689475609939179199699935124399 : Int) * 1099511627776 < ((848748751663 : Int)+1) * 106056769493087611116037226846603848592929809594888435887413096622423488572182822782315713203499463586900407980025606934952629873446260879234178990211072000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4156513953999115836950508269513169374319472993295181659600191590356284356759986664276230979777401236847636286199330146383816643148403135964855793857588563360610458456293375 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS004G004082P05LogY * q11EdgeS004G004082P05LogH0)) - ((2 : Rat) * ((q11EdgeS004G004082P05LogY * q11EdgeS004G004082P05LogP6) / ((1 : Rat) - (q11EdgeS004G004082P05LogY ^ 2))))) + ((q11EdgeS004G004082P05LogK : Rat) * L2.lo))) = N3.frac (848748751663) 1099511627776 := root129_rdn_cert (848748751663 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (106056769493087611116037226846603848592929809594888435887413096622423488572182822782315713203499463586900407980025606934952629873446260879234178990211072000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((848748751665 : Int)-1) * 106056769493087611116037226846603848592929809594888435887413096622423488572182822782315713203499463586900407980025606934952629873446260879234178990211072000000000000000000000 < (81868666450526301090761377309056657451393871774580695648792838057162437989166835633610175414609734380553364407857581097449090542644213117864319688460427094205353129413616721 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 93865472482840143665192350204476764945472897879289973074882853121347109471563508952432624861875683577753624443192169772197685611161807106385961838677708534461305286081642495 rfl
  have hInt118 : (81868666450526301090761377309056657451393871774580695648792838057162437989166835633610175414609734380553364407857581097449090542644213117864319688460427094205353129413616721 : Int) * 1099511627776 ≤ (848748751665 : Int) * 106056769493087611116037226846603848592929809594888435887413096622423488572182822782315713203499463586900407980025606934952629873446260879234178990211072000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12191297010247467450844876642127083647456911715598462812530243501076379100619313829883088341623780009146783536833437162754944262284453772848217151533363465538694713918357504 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS004G004082P05LogY * q11EdgeS004G004082P05LogH0)) + ((2 : Rat) * ((q11EdgeS004G004082P05LogY * q11EdgeS004G004082P05LogP6) / ((1 : Rat) - (q11EdgeS004G004082P05LogY ^ 2))))) + ((q11EdgeS004G004082P05LogUp - q11EdgeS004G004082P05LogDown) / q11EdgeS004G004082P05LogDown)) + ((q11EdgeS004G004082P05LogK : Rat) * L2.hi))) = N3.frac (848748751665) 1099511627776 := root129_rup_cert (848748751665 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS004G004082P05LogPositive.lo = N3.frac (848748751663) (1099511627776) := rfl
  have hBridge121 : q11EdgeS004G004082P05LogPositive.hi = N3.frac (848748751665) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (848748751663 : Int) * 1099511627776 = (848748751663 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS004G004082P05LogY * q11EdgeS004G004082P05LogH0)) - ((2 : Rat) * ((q11EdgeS004G004082P05LogY * q11EdgeS004G004082P05LogP6) / ((1 : Rat) - (q11EdgeS004G004082P05LogY ^ 2))))) + ((q11EdgeS004G004082P05LogK : Rat) * L2.lo))) = q11EdgeS004G004082P05LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (848748751665 : Int) * 1099511627776 = (848748751665 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS004G004082P05LogY * q11EdgeS004G004082P05LogH0)) + ((2 : Rat) * ((q11EdgeS004G004082P05LogY * q11EdgeS004G004082P05LogP6) / ((1 : Rat) - (q11EdgeS004G004082P05LogY ^ 2))))) + ((q11EdgeS004G004082P05LogUp - q11EdgeS004G004082P05LogDown) / q11EdgeS004G004082P05LogDown)) + ((q11EdgeS004G004082P05LogK : Rat) * L2.hi))) = q11EdgeS004G004082P05LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS004G004082P05LogValue : QI := ⟨((848748751663 : Rat) / 1099511627776), ((848748751665 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G004082P05LogValue_exact : logI q11EdgeS004G004082P05LogArgument = q11EdgeS004G004082P05LogValue := by
  refine q11LogI082_exact q11EdgeS004G004082P05LogArgument q11EdgeS004G004082P05LogK q11EdgeS004G004082P05LogPositive q11EdgeS004G004082P05LogValue q11EdgeS004G004082P05LogK_exact q11EdgeS004G004082P05LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G004082P05LogArgument = N3.frac (61441983952800363854380715452788016360969) (28393518191990735674788697294800006250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (28393518191990735674788697294800006250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 28393518191990735674788697294800006249999 rfl
  have hInt7 : (0 : Int) * 28393518191990735674788697294800006250000 < (61441983952800363854380715452788016360969 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 61441983952800363854380715452788016360968 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G004082P05LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G004082P05LogPositive.lo = N3.frac (848748751663) (1099511627776) := rfl
  have hBridge10 : q11EdgeS004G004082P05LogPositive.hi = N3.frac (848748751665) (1099511627776) := rfl
  have hBridge11 : q11EdgeS004G004082P05LogValue.lo = N3.frac (848748751663) (1099511627776) := rfl
  have hBridge12 : q11EdgeS004G004082P05LogValue.hi = N3.frac (848748751665) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (848748751663 : Int) * 1099511627776 = (848748751663 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS004G004082P05LogPositive.lo = q11EdgeS004G004082P05LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (848748751665 : Int) * 1099511627776 = (848748751665 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS004G004082P05LogPositive.hi = q11EdgeS004G004082P05LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G004082P05AtanMagnitude : Rat := ((226718692029938205437 : Rat) / 100202887368750000000)
def q11EdgeS004G004082P05AtanReduced : Rat := ((100202887368750000000 : Rat) / 226718692029938205437)
def q11EdgeS004G004082P05AtanRatio : Rat := ((-26312917292438205437 : Rat) / 553640271428626410874)
def q11EdgeS004G004082P05AtanDown : Rat := ((-52256600571 : Rat) / 1099511627776)
def q11EdgeS004G004082P05AtanUp : Rat := ((-26128300285 : Rat) / 549755813888)
def q11EdgeS004G004082P05AtanIndex : Nat := 2
theorem q11EdgeS004G004082P05AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G004082P05AtanArgument = q11EdgeS004G004082P05AtanMagnitude := by
  have hBridge1 : q11EdgeS004G004082P05AtanArgument = N3.frac (226718692029938205437) (100202887368750000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (100202887368750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 100202887368749999999 rfl
  have hInt5 : (0 : Int) * 100202887368750000000 ≤ (226718692029938205437 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 226718692029938205437 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G004082P05AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G004082P05AtanMagnitude = N3.frac (226718692029938205437) (100202887368750000000) := rfl
  have hInt8 : (100202887368750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (100202887368750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (226718692029938205437 : Int) * 100202887368750000000 = (226718692029938205437 : Int) * 100202887368750000000 := rfl
  have hBridge11 : q11EdgeS004G004082P05AtanArgument = q11EdgeS004G004082P05AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G004082P05AtanReduced_exact : q11AtanPArg082 q11EdgeS004G004082P05AtanMagnitude = q11EdgeS004G004082P05AtanReduced := by
  have hBridge1 : q11EdgeS004G004082P05AtanMagnitude = N3.frac (226718692029938205437) (100202887368750000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (100202887368750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 100202887368749999999 rfl
  have hInt5 : (1 : Int) * 100202887368750000000 < (226718692029938205437 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 126515804661188205436 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G004082P05AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (100202887368750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (226718692029938205437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (226718692029938205437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 100202887368750000000 * (226718692029938205437 : Int) = (100202887368750000000 : Int) * 1 * (226718692029938205437 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G004082P05AtanMagnitude) = N3.frac (100202887368750000000) (226718692029938205437) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G004082P05AtanReduced = N3.frac (100202887368750000000) (226718692029938205437) := rfl
  have hInt14 : (226718692029938205437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (226718692029938205437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (100202887368750000000 : Int) * 226718692029938205437 = (100202887368750000000 : Int) * 226718692029938205437 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G004082P05AtanMagnitude) = q11EdgeS004G004082P05AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G004082P05AtanIndex_exact : atIdx q11EdgeS004G004082P05AtanReduced = q11EdgeS004G004082P05AtanIndex := by
  have hBridge1 : q11EdgeS004G004082P05AtanReduced = N3.frac (100202887368750000000) (226718692029938205437) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (226718692029938205437 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 226718692029938205436 rfl
  have hInt12 : (1 : Int) * 226718692029938205437 ≤ (100202887368750000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 574904406920061794563 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G004082P05AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (226718692029938205437 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 226718692029938205436 rfl
  have hInt24 : (3 : Int) * 226718692029938205437 ≤ (100202887368750000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 121467022860185383689 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS004G004082P05AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (226718692029938205437 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 226718692029938205436 rfl
  have hInt35 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt36 : (100202887368750000000 : Int) * 8 < (5 : Int) * 226718692029938205437 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 331970361199691027184 rfl
  have hBridge37 : q11EdgeS004G004082P05AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS004G004082P05AtanIndex]
theorem q11EdgeS004G004082P05AtanRatio_exact : (q11EdgeS004G004082P05AtanReduced - (q11EdgeS004G004082P05AtanIndex : Rat) / 4) / (1 + q11EdgeS004G004082P05AtanReduced * ((q11EdgeS004G004082P05AtanIndex : Rat) / 4)) = q11EdgeS004G004082P05AtanRatio := by
  have hBridge1 : q11EdgeS004G004082P05AtanReduced = N3.frac (100202887368750000000) (226718692029938205437) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS004G004082P05AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS004G004082P05AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS004G004082P05AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G004082P05AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (226718692029938205437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (453437384059876410874 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((100202887368750000000 : Int) * 2 - (1 : Int) * 226718692029938205437) * (453437384059876410874 : Int) = (-26312917292438205437 : Int) * 226718692029938205437 * 2 := rfl
  have hBridge16 : (q11EdgeS004G004082P05AtanReduced - ((q11EdgeS004G004082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (-26312917292438205437) (453437384059876410874) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (226718692029938205437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (226718692029938205437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (100202887368750000000 : Int) * (1 : Int) * (226718692029938205437 : Int) = (50101443684375000000 : Int) * 226718692029938205437 * 2 := rfl
  have hBridge22 : (q11EdgeS004G004082P05AtanReduced * ((q11EdgeS004G004082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (50101443684375000000) (226718692029938205437) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (226718692029938205437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (226718692029938205437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 226718692029938205437 + (50101443684375000000 : Int) * 1) * (226718692029938205437 : Int) = (276820135714313205437 : Int) * 1 * 226718692029938205437 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G004082P05AtanReduced * ((q11EdgeS004G004082P05AtanIndex : Rat) / (4 : Rat)))) = N3.frac (276820135714313205437) (226718692029938205437) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (453437384059876410874 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (226718692029938205437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (553640271428626410874 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (276820135714313205437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-26312917292438205437 : Int) * 226718692029938205437 * (553640271428626410874 : Int) = (-26312917292438205437 : Int) * 453437384059876410874 * (276820135714313205437 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G004082P05AtanReduced - ((q11EdgeS004G004082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G004082P05AtanReduced * ((q11EdgeS004G004082P05AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-26312917292438205437) (553640271428626410874) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G004082P05AtanRatio = N3.frac (-26312917292438205437) (553640271428626410874) := rfl
  have hInt35 : (553640271428626410874 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (553640271428626410874 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-26312917292438205437 : Int) * 553640271428626410874 = (-26312917292438205437 : Int) * 553640271428626410874 := rfl
  have hBridge38 : ((q11EdgeS004G004082P05AtanReduced - ((q11EdgeS004G004082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G004082P05AtanReduced * ((q11EdgeS004G004082P05AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G004082P05AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G004082P05AtanDown_exact : rdn q11EdgeS004G004082P05AtanRatio = q11EdgeS004G004082P05AtanDown := by
  have hBridge1 : q11EdgeS004G004082P05AtanRatio = N3.frac (-26312917292438205437) (553640271428626410874) := rfl
  have hInt2 : 0 < (553640271428626410874 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-52256600571 : Int) * 553640271428626410874 ≤ (-26312917292438205437 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 321764012295785590942 rfl
  have hInt4 : (-26312917292438205437 : Int) * 1099511627776 < ((-52256600571 : Int)+1) * 553640271428626410874 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 231876259132840819931 rfl
  have hBridge5 : (rdn q11EdgeS004G004082P05AtanRatio) = N3.frac (-52256600571) 1099511627776 := root129_rdn_cert (-52256600571 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G004082P05AtanDown = N3.frac (-52256600571) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-52256600571 : Int) * 1099511627776 = (-52256600571 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G004082P05AtanRatio) = q11EdgeS004G004082P05AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G004082P05AtanUp_exact : rup q11EdgeS004G004082P05AtanRatio = q11EdgeS004G004082P05AtanUp := by
  have hBridge1 : q11EdgeS004G004082P05AtanRatio = N3.frac (-26312917292438205437) (553640271428626410874) := rfl
  have hInt2 : 0 < (553640271428626410874 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-52256600570 : Int)-1) * 553640271428626410874 < (-26312917292438205437 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 321764012295785590941 rfl
  have hInt4 : (-26312917292438205437 : Int) * 1099511627776 ≤ (-52256600570 : Int) * 553640271428626410874 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 231876259132840819932 rfl
  have hBridge5 : (rup q11EdgeS004G004082P05AtanRatio) = N3.frac (-52256600570) 1099511627776 := root129_rup_cert (-52256600570 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G004082P05AtanUp = N3.frac (-26128300285) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-52256600570 : Int) * 549755813888 = (-26128300285 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G004082P05AtanRatio) = q11EdgeS004G004082P05AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G004082P05AtanH0 : Rat := ((141916952379512912988755172559697929219844636866313919372270263406511031349996151012862164208662425228268859828470853125411 : Rat) / (55 * 2 ^ 400))
def q11EdgeS004G004082P05AtanH1 : Rat := ((117320324300892481032372248377783230044461013673492626230173262335726173865098982535874829780039727 : Rat) / (165 * 2 ^ 320))
def q11EdgeS004G004082P05AtanH2 : Rat := ((19404014853237686753522517568929206437263629737713476963155108202376256211 : Rat) / (55 * 2 ^ 240))
def q11EdgeS004G004082P05AtanH3 : Rat := ((16048325951206994247358959728309874819904695269655 : Rat) / (77 * 2 ^ 160))
def q11EdgeS004G004082P05AtanH4 : Rat := ((13273607245031787584033567 : Rat) / (99 * 2 ^ 80))
def q11EdgeS004G004082P05AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G004082P05AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G004082P05AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G004082P05AtanP1 : Rat := ((2730752303237037526041 : Rat) / (1 * 2 ^ 80))
def q11EdgeS004G004082P05AtanP2 : Rat := ((7457008141634385349323953233597637753133681 : Rat) / (1 * 2 ^ 160))
def q11EdgeS004G004082P05AtanP3 : Rat := ((20363242158025438738216454419252451716083511072641852639391686921 : Rat) / (1 * 2 ^ 240))
def q11EdgeS004G004082P05AtanP4 : Rat := ((55606970424401509310282140989918593058389592557346979783617532566252020633935456609761 : Rat) / (1 * 2 ^ 320))
def q11EdgeS004G004082P05AtanP5 : Rat := ((151848862562468247645764087672966604720672255367755029493543533232802146845379896989246768154032448612286201 : Rat) / (1 * 2 ^ 400))
def q11EdgeS004G004082P05AtanP6 : Rat := ((414661631186384527336991907848215908558189861711900861992087361841516045941402826411550821705057646088016253512964687682082460241 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS004G004082P05AtanH6_exact : hsum (-q11EdgeS004G004082P05AtanDown ^ 2) 6 0 = q11EdgeS004G004082P05AtanH6 := by
  have hBridge1 : q11EdgeS004G004082P05AtanDown = N3.frac (-52256600571) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-52256600571 : Int) * (-52256600571 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2730752303237037526041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G004082P05AtanDown * q11EdgeS004G004082P05AtanDown) = N3.frac (2730752303237037526041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G004082P05AtanDown ^ 2) = (q11EdgeS004G004082P05AtanDown * q11EdgeS004G004082P05AtanDown) := pow_two q11EdgeS004G004082P05AtanDown
  have hBridge8 : (q11EdgeS004G004082P05AtanDown ^ 2) = N3.frac (2730752303237037526041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G004082P05AtanDown ^ 2)) = N3.frac (-2730752303237037526041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2730752303237037526041) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G004082P05AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G004082P05AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G004082P05AtanH5_exact : hsum (-q11EdgeS004G004082P05AtanDown ^ 2) 5 1 = q11EdgeS004G004082P05AtanH5 := by
  have hBridge1 : q11EdgeS004G004082P05AtanDown = N3.frac (-52256600571) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-52256600571 : Int) * (-52256600571 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2730752303237037526041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G004082P05AtanDown * q11EdgeS004G004082P05AtanDown) = N3.frac (2730752303237037526041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G004082P05AtanDown ^ 2) = (q11EdgeS004G004082P05AtanDown * q11EdgeS004G004082P05AtanDown) := pow_two q11EdgeS004G004082P05AtanDown
  have hBridge8 : (q11EdgeS004G004082P05AtanDown ^ 2) = N3.frac (2730752303237037526041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G004082P05AtanDown ^ 2)) = N3.frac (-2730752303237037526041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2730752303237037526041) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G004082P05AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G004082P05AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-2730752303237037526041 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G004082P05AtanDown ^ 2)) * q11EdgeS004G004082P05AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G004082P05AtanDown ^ 2)) * q11EdgeS004G004082P05AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G004082P05AtanDown ^ 2)) * q11EdgeS004G004082P05AtanH6)) = q11EdgeS004G004082P05AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G004082P05AtanDown ^ 2) 5 0 q11EdgeS004G004082P05AtanH6 q11EdgeS004G004082P05AtanH5 q11EdgeS004G004082P05AtanH6_exact hBridge33
private theorem root158SharedFracBridge_7d90768357172c0a : q11EdgeS004G004082P05AtanH4 = N3.frac (13273607245031787584033567) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G004082P05AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G004082P05AtanH4_exact : hsum (-q11EdgeS004G004082P05AtanDown ^ 2) 4 2 = q11EdgeS004G004082P05AtanH4 := by
  have hBridge1 : q11EdgeS004G004082P05AtanDown = N3.frac (-52256600571) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-52256600571 : Int) * (-52256600571 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2730752303237037526041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G004082P05AtanDown * q11EdgeS004G004082P05AtanDown) = N3.frac (2730752303237037526041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G004082P05AtanDown ^ 2) = (q11EdgeS004G004082P05AtanDown * q11EdgeS004G004082P05AtanDown) := pow_two q11EdgeS004G004082P05AtanDown
  have hBridge8 : (q11EdgeS004G004082P05AtanDown ^ 2) = N3.frac (2730752303237037526041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G004082P05AtanDown ^ 2)) = N3.frac (-2730752303237037526041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2730752303237037526041) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G004082P05AtanH4 = N3.frac (13273607245031787584033567) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_7d90768357172c0a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G004082P05AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-2730752303237037526041 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-2730752303237037526041 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G004082P05AtanDown ^ 2)) * q11EdgeS004G004082P05AtanH5) = N3.frac (-2730752303237037526041) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-2730752303237037526041 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13273607245031787584033567 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G004082P05AtanDown ^ 2)) * q11EdgeS004G004082P05AtanH5)) = N3.frac (13273607245031787584033567) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13273607245031787584033567 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13273607245031787584033567 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G004082P05AtanDown ^ 2)) * q11EdgeS004G004082P05AtanH5)) = q11EdgeS004G004082P05AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G004082P05AtanDown ^ 2) 4 1 q11EdgeS004G004082P05AtanH5 q11EdgeS004G004082P05AtanH4 q11EdgeS004G004082P05AtanH5_exact hBridge33
private theorem root158SharedFracBridge_ccc62a2c41ca37bd : q11EdgeS004G004082P05AtanH3 = N3.frac (16048325951206994247358959728309874819904695269655) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G004082P05AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G004082P05AtanH3_exact : hsum (-q11EdgeS004G004082P05AtanDown ^ 2) 3 3 = q11EdgeS004G004082P05AtanH3 := by
  have hBridge1 : q11EdgeS004G004082P05AtanDown = N3.frac (-52256600571) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-52256600571 : Int) * (-52256600571 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2730752303237037526041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G004082P05AtanDown * q11EdgeS004G004082P05AtanDown) = N3.frac (2730752303237037526041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G004082P05AtanDown ^ 2) = (q11EdgeS004G004082P05AtanDown * q11EdgeS004G004082P05AtanDown) := pow_two q11EdgeS004G004082P05AtanDown
  have hBridge8 : (q11EdgeS004G004082P05AtanDown ^ 2) = N3.frac (2730752303237037526041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G004082P05AtanDown ^ 2)) = N3.frac (-2730752303237037526041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2730752303237037526041) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G004082P05AtanH3 = N3.frac (16048325951206994247358959728309874819904695269655) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_ccc62a2c41ca37bd
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G004082P05AtanH4 = N3.frac (13273607245031787584033567) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_7d90768357172c0a
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-2730752303237037526041 : Int) * (13273607245031787584033567 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-4027437061848264697367633081319770901508957583 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G004082P05AtanDown ^ 2)) * q11EdgeS004G004082P05AtanH4) = N3.frac (-4027437061848264697367633081319770901508957583) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-4027437061848264697367633081319770901508957583 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16048325951206994247358959728309874819904695269655 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G004082P05AtanDown ^ 2)) * q11EdgeS004G004082P05AtanH4)) = N3.frac (16048325951206994247358959728309874819904695269655) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16048325951206994247358959728309874819904695269655 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16048325951206994247358959728309874819904695269655 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G004082P05AtanDown ^ 2)) * q11EdgeS004G004082P05AtanH4)) = q11EdgeS004G004082P05AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G004082P05AtanDown ^ 2) 3 2 q11EdgeS004G004082P05AtanH4 q11EdgeS004G004082P05AtanH3 q11EdgeS004G004082P05AtanH4_exact hBridge33
private theorem root158SharedFracBridge_a58d9768509748fe : q11EdgeS004G004082P05AtanH2 = N3.frac (19404014853237686753522517568929206437263629737713476963155108202376256211) (((55 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G004082P05AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G004082P05AtanH2_exact : hsum (-q11EdgeS004G004082P05AtanDown ^ 2) 2 4 = q11EdgeS004G004082P05AtanH2 := by
  have hBridge1 : q11EdgeS004G004082P05AtanDown = N3.frac (-52256600571) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-52256600571 : Int) * (-52256600571 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2730752303237037526041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G004082P05AtanDown * q11EdgeS004G004082P05AtanDown) = N3.frac (2730752303237037526041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G004082P05AtanDown ^ 2) = (q11EdgeS004G004082P05AtanDown * q11EdgeS004G004082P05AtanDown) := pow_two q11EdgeS004G004082P05AtanDown
  have hBridge8 : (q11EdgeS004G004082P05AtanDown ^ 2) = N3.frac (2730752303237037526041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G004082P05AtanDown ^ 2)) = N3.frac (-2730752303237037526041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2730752303237037526041) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G004082P05AtanH2 = N3.frac (19404014853237686753522517568929206437263629737713476963155108202376256211) (((55 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_a58d9768509748fe
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G004082P05AtanH3 = N3.frac (16048325951206994247358959728309874819904695269655) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_ccc62a2c41ca37bd
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((11 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-2730752303237037526041 : Int) * (16048325951206994247358959728309874819904695269655 : Int) * (((11 * 2 ^ 240 : Nat) : Int) : Int) = (-6260571864908174378750987848579447367738625583666315236512002368512265 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G004082P05AtanDown ^ 2)) * q11EdgeS004G004082P05AtanH3) = N3.frac (-6260571864908174378750987848579447367738625583666315236512002368512265) (((11 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((55 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 240 : Nat) : Int) + (-6260571864908174378750987848579447367738625583666315236512002368512265 : Int) * 5) * (((55 * 2 ^ 240 : Nat) : Int) : Int) = (19404014853237686753522517568929206437263629737713476963155108202376256211 : Int) * 5 * ((11 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G004082P05AtanDown ^ 2)) * q11EdgeS004G004082P05AtanH3)) = N3.frac (19404014853237686753522517568929206437263629737713476963155108202376256211) (((55 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((55 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt31 : (((55 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt32 : (19404014853237686753522517568929206437263629737713476963155108202376256211 : Int) * ((55 * 2 ^ 240 : Nat) : Int) = (19404014853237686753522517568929206437263629737713476963155108202376256211 : Int) * ((55 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G004082P05AtanDown ^ 2)) * q11EdgeS004G004082P05AtanH3)) = q11EdgeS004G004082P05AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G004082P05AtanDown ^ 2) 2 3 q11EdgeS004G004082P05AtanH3 q11EdgeS004G004082P05AtanH2 q11EdgeS004G004082P05AtanH3_exact hBridge33
private theorem root158SharedFracBridge_6bcb4ccbb7db1da8 : q11EdgeS004G004082P05AtanH1 = N3.frac (117320324300892481032372248377783230044461013673492626230173262335726173865098982535874829780039727) (((165 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G004082P05AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G004082P05AtanH1_exact : hsum (-q11EdgeS004G004082P05AtanDown ^ 2) 1 5 = q11EdgeS004G004082P05AtanH1 := by
  have hBridge1 : q11EdgeS004G004082P05AtanDown = N3.frac (-52256600571) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-52256600571 : Int) * (-52256600571 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2730752303237037526041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G004082P05AtanDown * q11EdgeS004G004082P05AtanDown) = N3.frac (2730752303237037526041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G004082P05AtanDown ^ 2) = (q11EdgeS004G004082P05AtanDown * q11EdgeS004G004082P05AtanDown) := pow_two q11EdgeS004G004082P05AtanDown
  have hBridge8 : (q11EdgeS004G004082P05AtanDown ^ 2) = N3.frac (2730752303237037526041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G004082P05AtanDown ^ 2)) = N3.frac (-2730752303237037526041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2730752303237037526041) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G004082P05AtanH1 = N3.frac (117320324300892481032372248377783230044461013673492626230173262335726173865098982535874829780039727) (((165 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_6bcb4ccbb7db1da8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G004082P05AtanH2 = N3.frac (19404014853237686753522517568929206437263629737713476963155108202376256211) (((55 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_a58d9768509748fe
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((55 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt22 : (((55 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt23 : (-2730752303237037526041 : Int) * (19404014853237686753522517568929206437263629737713476963155108202376256211 : Int) * (((55 * 2 ^ 320 : Nat) : Int) : Int) = (-52987558252524499784648487180712086229245018707758705638008698165303684278749238462695000490651 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((55 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G004082P05AtanDown ^ 2)) * q11EdgeS004G004082P05AtanH2) = N3.frac (-52987558252524499784648487180712086229245018707758705638008698165303684278749238462695000490651) (((55 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((55 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt27 : (((165 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt28 : ((1 : Int) * ((55 * 2 ^ 320 : Nat) : Int) + (-52987558252524499784648487180712086229245018707758705638008698165303684278749238462695000490651 : Int) * 3) * (((165 * 2 ^ 320 : Nat) : Int) : Int) = (117320324300892481032372248377783230044461013673492626230173262335726173865098982535874829780039727 : Int) * 3 * ((55 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G004082P05AtanDown ^ 2)) * q11EdgeS004G004082P05AtanH2)) = N3.frac (117320324300892481032372248377783230044461013673492626230173262335726173865098982535874829780039727) (((165 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((165 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt31 : (((165 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt32 : (117320324300892481032372248377783230044461013673492626230173262335726173865098982535874829780039727 : Int) * ((165 * 2 ^ 320 : Nat) : Int) = (117320324300892481032372248377783230044461013673492626230173262335726173865098982535874829780039727 : Int) * ((165 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G004082P05AtanDown ^ 2)) * q11EdgeS004G004082P05AtanH2)) = q11EdgeS004G004082P05AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G004082P05AtanDown ^ 2) 1 4 q11EdgeS004G004082P05AtanH2 q11EdgeS004G004082P05AtanH1 q11EdgeS004G004082P05AtanH2_exact hBridge33
private theorem root158SharedFracBridge_b7f32853e8c3f24d : q11EdgeS004G004082P05AtanH0 = N3.frac (141916952379512912988755172559697929219844636866313919372270263406511031349996151012862164208662425228268859828470853125411) (((55 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G004082P05AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G004082P05AtanH0_exact : hsum (-q11EdgeS004G004082P05AtanDown ^ 2) 0 6 = q11EdgeS004G004082P05AtanH0 := by
  have hBridge1 : q11EdgeS004G004082P05AtanDown = N3.frac (-52256600571) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-52256600571 : Int) * (-52256600571 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2730752303237037526041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G004082P05AtanDown * q11EdgeS004G004082P05AtanDown) = N3.frac (2730752303237037526041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G004082P05AtanDown ^ 2) = (q11EdgeS004G004082P05AtanDown * q11EdgeS004G004082P05AtanDown) := pow_two q11EdgeS004G004082P05AtanDown
  have hBridge8 : (q11EdgeS004G004082P05AtanDown ^ 2) = N3.frac (2730752303237037526041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G004082P05AtanDown ^ 2)) = N3.frac (-2730752303237037526041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2730752303237037526041) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G004082P05AtanH0 = N3.frac (141916952379512912988755172559697929219844636866313919372270263406511031349996151012862164208662425228268859828470853125411) (((55 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_b7f32853e8c3f24d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G004082P05AtanH1 = N3.frac (117320324300892481032372248377783230044461013673492626230173262335726173865098982535874829780039727) (((165 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_6bcb4ccbb7db1da8
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((165 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt22 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt23 : (-2730752303237037526041 : Int) * (117320324300892481032372248377783230044461013673492626230173262335726173865098982535874829780039727 : Int) * (((55 * 2 ^ 400 : Nat) : Int) : Int) = (-106790915267059442320381900467723868289181739293373833416001203224587860930114691768330221745155500705814630030259010269 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((165 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G004082P05AtanDown ^ 2)) * q11EdgeS004G004082P05AtanH1) = N3.frac (-106790915267059442320381900467723868289181739293373833416001203224587860930114691768330221745155500705814630030259010269) (((55 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt27 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt28 : ((1 : Int) * ((55 * 2 ^ 400 : Nat) : Int) + (-106790915267059442320381900467723868289181739293373833416001203224587860930114691768330221745155500705814630030259010269 : Int) * 1) * (((55 * 2 ^ 400 : Nat) : Int) : Int) = (141916952379512912988755172559697929219844636866313919372270263406511031349996151012862164208662425228268859828470853125411 : Int) * 1 * ((55 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G004082P05AtanDown ^ 2)) * q11EdgeS004G004082P05AtanH1)) = N3.frac (141916952379512912988755172559697929219844636866313919372270263406511031349996151012862164208662425228268859828470853125411) (((55 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt31 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt32 : (141916952379512912988755172559697929219844636866313919372270263406511031349996151012862164208662425228268859828470853125411 : Int) * ((55 * 2 ^ 400 : Nat) : Int) = (141916952379512912988755172559697929219844636866313919372270263406511031349996151012862164208662425228268859828470853125411 : Int) * ((55 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G004082P05AtanDown ^ 2)) * q11EdgeS004G004082P05AtanH1)) = q11EdgeS004G004082P05AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G004082P05AtanDown ^ 2) 0 5 q11EdgeS004G004082P05AtanH1 q11EdgeS004G004082P05AtanH0 q11EdgeS004G004082P05AtanH1_exact hBridge33
theorem q11EdgeS004G004082P05AtanP0_exact : (q11EdgeS004G004082P05AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G004082P05AtanP0 := by
  have hBridge1 : q11EdgeS004G004082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G004082P05AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_18d356196481993a : q11EdgeS004G004082P05AtanP1 = N3.frac (2730752303237037526041) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G004082P05AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G004082P05AtanP1_exact : (q11EdgeS004G004082P05AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G004082P05AtanP1 := by
  have hBridge1 : q11EdgeS004G004082P05AtanP1 = N3.frac (2730752303237037526041) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_18d356196481993a
  have hBridge2 : q11EdgeS004G004082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G004082P05AtanDown = N3.frac (-52256600571) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-52256600571 : Int) * (-52256600571 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2730752303237037526041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G004082P05AtanDown * q11EdgeS004G004082P05AtanDown) = N3.frac (2730752303237037526041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G004082P05AtanDown ^ 2) = (q11EdgeS004G004082P05AtanDown * q11EdgeS004G004082P05AtanDown) := pow_two q11EdgeS004G004082P05AtanDown
  have hBridge10 : (q11EdgeS004G004082P05AtanDown ^ 2) = N3.frac (2730752303237037526041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (2730752303237037526041 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2730752303237037526041 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G004082P05AtanP0 * (q11EdgeS004G004082P05AtanDown ^ 2)) = N3.frac (2730752303237037526041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2730752303237037526041 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (2730752303237037526041 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G004082P05AtanP0 * (q11EdgeS004G004082P05AtanDown ^ 2)) = q11EdgeS004G004082P05AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G004082P05AtanDown ^ 2) 0 q11EdgeS004G004082P05AtanP0 q11EdgeS004G004082P05AtanP1 q11EdgeS004G004082P05AtanP0_exact hBridge19
private theorem root158SharedFracBridge_c53bb7bc4843d769 : q11EdgeS004G004082P05AtanP2 = N3.frac (7457008141634385349323953233597637753133681) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G004082P05AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G004082P05AtanP2_exact : (q11EdgeS004G004082P05AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G004082P05AtanP2 := by
  have hBridge1 : q11EdgeS004G004082P05AtanP2 = N3.frac (7457008141634385349323953233597637753133681) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_c53bb7bc4843d769
  have hBridge2 : q11EdgeS004G004082P05AtanP1 = N3.frac (2730752303237037526041) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_18d356196481993a
  have hBridge3 : q11EdgeS004G004082P05AtanDown = N3.frac (-52256600571) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-52256600571 : Int) * (-52256600571 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2730752303237037526041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G004082P05AtanDown * q11EdgeS004G004082P05AtanDown) = N3.frac (2730752303237037526041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G004082P05AtanDown ^ 2) = (q11EdgeS004G004082P05AtanDown * q11EdgeS004G004082P05AtanDown) := pow_two q11EdgeS004G004082P05AtanDown
  have hBridge10 : (q11EdgeS004G004082P05AtanDown ^ 2) = N3.frac (2730752303237037526041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2730752303237037526041 : Int) * (2730752303237037526041 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (7457008141634385349323953233597637753133681 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G004082P05AtanP1 * (q11EdgeS004G004082P05AtanDown ^ 2)) = N3.frac (7457008141634385349323953233597637753133681) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7457008141634385349323953233597637753133681 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (7457008141634385349323953233597637753133681 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G004082P05AtanP1 * (q11EdgeS004G004082P05AtanDown ^ 2)) = q11EdgeS004G004082P05AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G004082P05AtanDown ^ 2) 1 q11EdgeS004G004082P05AtanP1 q11EdgeS004G004082P05AtanP2 q11EdgeS004G004082P05AtanP1_exact hBridge19
private theorem root158SharedFracBridge_015bc7411733c5c3 : q11EdgeS004G004082P05AtanP3 = N3.frac (20363242158025438738216454419252451716083511072641852639391686921) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G004082P05AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G004082P05AtanP3_exact : (q11EdgeS004G004082P05AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G004082P05AtanP3 := by
  have hBridge1 : q11EdgeS004G004082P05AtanP3 = N3.frac (20363242158025438738216454419252451716083511072641852639391686921) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_015bc7411733c5c3
  have hBridge2 : q11EdgeS004G004082P05AtanP2 = N3.frac (7457008141634385349323953233597637753133681) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_c53bb7bc4843d769
  have hBridge3 : q11EdgeS004G004082P05AtanDown = N3.frac (-52256600571) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-52256600571 : Int) * (-52256600571 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2730752303237037526041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G004082P05AtanDown * q11EdgeS004G004082P05AtanDown) = N3.frac (2730752303237037526041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G004082P05AtanDown ^ 2) = (q11EdgeS004G004082P05AtanDown * q11EdgeS004G004082P05AtanDown) := pow_two q11EdgeS004G004082P05AtanDown
  have hBridge10 : (q11EdgeS004G004082P05AtanDown ^ 2) = N3.frac (2730752303237037526041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7457008141634385349323953233597637753133681 : Int) * (2730752303237037526041 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (20363242158025438738216454419252451716083511072641852639391686921 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G004082P05AtanP2 * (q11EdgeS004G004082P05AtanDown ^ 2)) = N3.frac (20363242158025438738216454419252451716083511072641852639391686921) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (20363242158025438738216454419252451716083511072641852639391686921 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (20363242158025438738216454419252451716083511072641852639391686921 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G004082P05AtanP2 * (q11EdgeS004G004082P05AtanDown ^ 2)) = q11EdgeS004G004082P05AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G004082P05AtanDown ^ 2) 2 q11EdgeS004G004082P05AtanP2 q11EdgeS004G004082P05AtanP3 q11EdgeS004G004082P05AtanP2_exact hBridge19
private theorem root158SharedFracBridge_597defbad5ae5e26 : q11EdgeS004G004082P05AtanP4 = N3.frac (55606970424401509310282140989918593058389592557346979783617532566252020633935456609761) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G004082P05AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G004082P05AtanP4_exact : (q11EdgeS004G004082P05AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G004082P05AtanP4 := by
  have hBridge1 : q11EdgeS004G004082P05AtanP4 = N3.frac (55606970424401509310282140989918593058389592557346979783617532566252020633935456609761) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_597defbad5ae5e26
  have hBridge2 : q11EdgeS004G004082P05AtanP3 = N3.frac (20363242158025438738216454419252451716083511072641852639391686921) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_015bc7411733c5c3
  have hBridge3 : q11EdgeS004G004082P05AtanDown = N3.frac (-52256600571) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-52256600571 : Int) * (-52256600571 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2730752303237037526041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G004082P05AtanDown * q11EdgeS004G004082P05AtanDown) = N3.frac (2730752303237037526041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G004082P05AtanDown ^ 2) = (q11EdgeS004G004082P05AtanDown * q11EdgeS004G004082P05AtanDown) := pow_two q11EdgeS004G004082P05AtanDown
  have hBridge10 : (q11EdgeS004G004082P05AtanDown ^ 2) = N3.frac (2730752303237037526041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (20363242158025438738216454419252451716083511072641852639391686921 : Int) * (2730752303237037526041 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (55606970424401509310282140989918593058389592557346979783617532566252020633935456609761 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G004082P05AtanP3 * (q11EdgeS004G004082P05AtanDown ^ 2)) = N3.frac (55606970424401509310282140989918593058389592557346979783617532566252020633935456609761) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (55606970424401509310282140989918593058389592557346979783617532566252020633935456609761 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (55606970424401509310282140989918593058389592557346979783617532566252020633935456609761 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G004082P05AtanP3 * (q11EdgeS004G004082P05AtanDown ^ 2)) = q11EdgeS004G004082P05AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G004082P05AtanDown ^ 2) 3 q11EdgeS004G004082P05AtanP3 q11EdgeS004G004082P05AtanP4 q11EdgeS004G004082P05AtanP3_exact hBridge19
private theorem root158SharedFracBridge_7ef3898d6e0a1a8e : q11EdgeS004G004082P05AtanP5 = N3.frac (151848862562468247645764087672966604720672255367755029493543533232802146845379896989246768154032448612286201) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G004082P05AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G004082P05AtanP5_exact : (q11EdgeS004G004082P05AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G004082P05AtanP5 := by
  have hBridge1 : q11EdgeS004G004082P05AtanP5 = N3.frac (151848862562468247645764087672966604720672255367755029493543533232802146845379896989246768154032448612286201) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_7ef3898d6e0a1a8e
  have hBridge2 : q11EdgeS004G004082P05AtanP4 = N3.frac (55606970424401509310282140989918593058389592557346979783617532566252020633935456609761) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_597defbad5ae5e26
  have hBridge3 : q11EdgeS004G004082P05AtanDown = N3.frac (-52256600571) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-52256600571 : Int) * (-52256600571 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2730752303237037526041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G004082P05AtanDown * q11EdgeS004G004082P05AtanDown) = N3.frac (2730752303237037526041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G004082P05AtanDown ^ 2) = (q11EdgeS004G004082P05AtanDown * q11EdgeS004G004082P05AtanDown) := pow_two q11EdgeS004G004082P05AtanDown
  have hBridge10 : (q11EdgeS004G004082P05AtanDown ^ 2) = N3.frac (2730752303237037526041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (55606970424401509310282140989918593058389592557346979783617532566252020633935456609761 : Int) * (2730752303237037526041 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (151848862562468247645764087672966604720672255367755029493543533232802146845379896989246768154032448612286201 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G004082P05AtanP4 * (q11EdgeS004G004082P05AtanDown ^ 2)) = N3.frac (151848862562468247645764087672966604720672255367755029493543533232802146845379896989246768154032448612286201) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (151848862562468247645764087672966604720672255367755029493543533232802146845379896989246768154032448612286201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (151848862562468247645764087672966604720672255367755029493543533232802146845379896989246768154032448612286201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G004082P05AtanP4 * (q11EdgeS004G004082P05AtanDown ^ 2)) = q11EdgeS004G004082P05AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G004082P05AtanDown ^ 2) 4 q11EdgeS004G004082P05AtanP4 q11EdgeS004G004082P05AtanP5 q11EdgeS004G004082P05AtanP4_exact hBridge19
private theorem root158SharedFracBridge_804a0ef137e79601 : q11EdgeS004G004082P05AtanP6 = N3.frac (414661631186384527336991907848215908558189861711900861992087361841516045941402826411550821705057646088016253512964687682082460241) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS004G004082P05AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G004082P05AtanP6_exact : (q11EdgeS004G004082P05AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G004082P05AtanP6 := by
  have hBridge1 : q11EdgeS004G004082P05AtanP6 = N3.frac (414661631186384527336991907848215908558189861711900861992087361841516045941402826411550821705057646088016253512964687682082460241) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_804a0ef137e79601
  have hBridge2 : q11EdgeS004G004082P05AtanP5 = N3.frac (151848862562468247645764087672966604720672255367755029493543533232802146845379896989246768154032448612286201) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_7ef3898d6e0a1a8e
  have hBridge3 : q11EdgeS004G004082P05AtanDown = N3.frac (-52256600571) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-52256600571 : Int) * (-52256600571 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2730752303237037526041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G004082P05AtanDown * q11EdgeS004G004082P05AtanDown) = N3.frac (2730752303237037526041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G004082P05AtanDown ^ 2) = (q11EdgeS004G004082P05AtanDown * q11EdgeS004G004082P05AtanDown) := pow_two q11EdgeS004G004082P05AtanDown
  have hBridge10 : (q11EdgeS004G004082P05AtanDown ^ 2) = N3.frac (2730752303237037526041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (151848862562468247645764087672966604720672255367755029493543533232802146845379896989246768154032448612286201 : Int) * (2730752303237037526041 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (414661631186384527336991907848215908558189861711900861992087361841516045941402826411550821705057646088016253512964687682082460241 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G004082P05AtanP5 * (q11EdgeS004G004082P05AtanDown ^ 2)) = N3.frac (414661631186384527336991907848215908558189861711900861992087361841516045941402826411550821705057646088016253512964687682082460241) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (414661631186384527336991907848215908558189861711900861992087361841516045941402826411550821705057646088016253512964687682082460241 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (414661631186384527336991907848215908558189861711900861992087361841516045941402826411550821705057646088016253512964687682082460241 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G004082P05AtanP5 * (q11EdgeS004G004082P05AtanDown ^ 2)) = q11EdgeS004G004082P05AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G004082P05AtanDown ^ 2) 5 q11EdgeS004G004082P05AtanP5 q11EdgeS004G004082P05AtanP6 q11EdgeS004G004082P05AtanP5_exact hBridge19
def q11EdgeS004G004082P05AtanSeries : QI := ⟨((-116551652648371740835655128450800964954139929098095747245480914715372749715492000470435033649696555802968585488445331677774362028479602928242281181025186836733 : Rat) / (715 * 2 ^ 520)), ((-116551652646139688238610398372479682081818006670305028439224767773850194039538350345361289268121488107403528173182251385418488638993519660293424644149395623683 : Rat) / (715 * 2 ^ 520))⟩
def q11EdgeS004G004082P05AtanShifted : QI := ⟨((97400298833841550625055829466601975265414541852412670890408128094535983733815430531048285023319695502618672459172751493953417710828280867896022699122870465065588816228508051 : Rat) / (68187713623046875 * 2 ^ 520)), ((19480059766810883149751363937941251831140539900547351928658216539571484072809308236255215477671899033503296724553963108081765100790086594925814182761007692737181545272260937 : Rat) / (13637542724609375 * 2 ^ 520))⟩
def q11EdgeS004G004082P05AtanPositive : QI := ⟨((54048108418777995993019965039409219460698929350030192699556965449865395781745300184724485943597584622009963040518586397982454630828110533350705728282214352162770580861535927 : Rat) / (13637542724609375 * 2 ^ 520)), ((270240542094102845089971052562473251912312519717090918947585231384108811201197888237944589915242393928318395424196506772549122936838307498872372025308393787450736763053678189 : Rat) / (68187713623046875 * 2 ^ 520))⟩
def q11EdgeS004G004082P05AtanValue : QI := ⟨((1269540196523 : Rat) / 1099511627776), ((1269540196525 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_c98cfa54fbbb154c : q11EdgeS004G004082P05AtanSeries.lo = N3.frac (-116551652648371740835655128450800964954139929098095747245480914715372749715492000470435033649696555802968585488445331677774362028479602928242281181025186836733) (((715 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G004082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_485c90db8d6a3af2 : q11EdgeS004G004082P05AtanSeries.hi = N3.frac (-116551652646139688238610398372479682081818006670305028439224767773850194039538350345361289268121488107403528173182251385418488638993519660293424644149395623683) (((715 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G004082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G004082P05AtanSeries_exact : atser q11EdgeS004G004082P05AtanRatio = q11EdgeS004G004082P05AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G004082P05AtanRatio q11EdgeS004G004082P05AtanDown q11EdgeS004G004082P05AtanUp q11EdgeS004G004082P05AtanH0 q11EdgeS004G004082P05AtanP6 q11EdgeS004G004082P05AtanSeries
    q11EdgeS004G004082P05AtanDown_exact q11EdgeS004G004082P05AtanUp_exact q11EdgeS004G004082P05AtanH0_exact q11EdgeS004G004082P05AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G004082P05AtanDown = N3.frac (-52256600571) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G004082P05AtanUp = N3.frac (-26128300285) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G004082P05AtanH0 = N3.frac (141916952379512912988755172559697929219844636866313919372270263406511031349996151012862164208662425228268859828470853125411) (((55 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_b7f32853e8c3f24d
  have hBridge7 : q11EdgeS004G004082P05AtanP6 = N3.frac (414661631186384527336991907848215908558189861711900861992087361841516045941402826411550821705057646088016253512964687682082460241) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_804a0ef137e79601
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-52256600571 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 52256600570 rfl
  have hBridge11 : q11EdgeS004G004082P05AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt14 : (((55 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt15 : (-52256600571 : Int) * (141916952379512912988755172559697929219844636866313919372270263406511031349996151012862164208662425228268859828470853125411 : Int) * (((55 * 2 ^ 440 : Nat) : Int) : Int) = (-7416097494749834297590056866962314339657250835399507609734226208295004765962007765866535198530684653329799305853988945490209597209681 : Int) * 1099511627776 * ((55 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G004082P05AtanDown * q11EdgeS004G004082P05AtanH0) = N3.frac (-7416097494749834297590056866962314339657250835399507609734226208295004765962007765866535198530684653329799305853988945490209597209681) (((55 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS004G004082P05AtanDown) = N3.frac (52256600571) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-52256600571) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (52256600571 : Int) * (414661631186384527336991907848215908558189861711900861992087361841516045941402826411550821705057646088016253512964687682082460241 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (21668807233026213098663816441083458828493188114260529622271104630289251017847173171198860550508034582150946069582871254230346958298925397611 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS004G004082P05AtanDown) * q11EdgeS004G004082P05AtanP6) = N3.frac (21668807233026213098663816441083458828493188114260529622271104630289251017847173171198860550508034582150946069582871254230346958298925397611) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (21668807233026213098663816441083458828493188114260529622271104630289251017847173171198860550508034582150946069582871254230346958298925397611 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (21668807233026213098663816441083458828493188114260529622271104630289251017847173171198860550508034582150946069582871254230346958298925397611 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS004G004082P05AtanDown) * q11EdgeS004G004082P05AtanP6) / (13 : Rat)) = N3.frac (21668807233026213098663816441083458828493188114260529622271104630289251017847173171198860550508034582150946069582871254230346958298925397611) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((55 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt33 : ((-7416097494749834297590056866962314339657250835399507609734226208295004765962007765866535198530684653329799305853988945490209597209681 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (21668807233026213098663816441083458828493188114260529622271104630289251017847173171198860550508034582150946069582871254230346958298925397611 : Int) * ((55 * 2 ^ 440 : Nat) : Int)) * (((715 * 2 ^ 520 : Nat) : Int) : Int) = (-116551652648371740835655128450800964954139929098095747245480914715372749715492000470435033649696555802968585488445331677774362028479602928242281181025186836733 : Int) * ((55 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS004G004082P05AtanDown * q11EdgeS004G004082P05AtanH0) - (((-q11EdgeS004G004082P05AtanDown) * q11EdgeS004G004082P05AtanP6) / (13 : Rat))) = N3.frac (-116551652648371740835655128450800964954139929098095747245480914715372749715492000470435033649696555802968585488445331677774362028479602928242281181025186836733) (((715 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((55 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt38 : ((-7416097494749834297590056866962314339657250835399507609734226208295004765962007765866535198530684653329799305853988945490209597209681 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (21668807233026213098663816441083458828493188114260529622271104630289251017847173171198860550508034582150946069582871254230346958298925397611 : Int) * ((55 * 2 ^ 440 : Nat) : Int)) * (((715 * 2 ^ 520 : Nat) : Int) : Int) = (-116551652648371738452086332817917524101120120578915276111230222146714491265670491138617421686507506971093924932561527641170294374363764962904115768143393099523 : Int) * ((55 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS004G004082P05AtanDown * q11EdgeS004G004082P05AtanH0) + (((-q11EdgeS004G004082P05AtanDown) * q11EdgeS004G004082P05AtanP6) / (13 : Rat))) = N3.frac (-116551652648371738452086332817917524101120120578915276111230222146714491265670491138617421686507506971093924932561527641170294374363764962904115768143393099523) (((715 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-26128300285 : Int) * 1099511627776 - (-52256600571 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS004G004082P05AtanUp - q11EdgeS004G004082P05AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt48 : ((-116551652648371738452086332817917524101120120578915276111230222146714491265670491138617421686507506971093924932561527641170294374363764962904115768143393099523 : Int) * 1099511627776 + (1 : Int) * ((715 * 2 ^ 520 : Nat) : Int)) * (((715 * 2 ^ 520 : Nat) : Int) : Int) = (-116551652646139688238610398372479682081818006670305028439224767773850194039538350345361289268121488107403528173182251385418488638993519660293424644149395623683 : Int) * ((715 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS004G004082P05AtanDown * q11EdgeS004G004082P05AtanH0) + (((-q11EdgeS004G004082P05AtanDown) * q11EdgeS004G004082P05AtanP6) / (13 : Rat))) + (q11EdgeS004G004082P05AtanUp - q11EdgeS004G004082P05AtanDown)) = N3.frac (-116551652646139688238610398372479682081818006670305028439224767773850194039538350345361289268121488107403528173182251385418488638993519660293424644149395623683) (((715 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS004G004082P05AtanSeries.lo = N3.frac (-116551652648371740835655128450800964954139929098095747245480914715372749715492000470435033649696555802968585488445331677774362028479602928242281181025186836733) (((715 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c98cfa54fbbb154c
  have hBridge53 : q11EdgeS004G004082P05AtanSeries.hi = N3.frac (-116551652646139688238610398372479682081818006670305028439224767773850194039538350345361289268121488107403528173182251385418488638993519660293424644149395623683) (((715 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_485c90db8d6a3af2
  have hInt54 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt55 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt56 : (-116551652648371740835655128450800964954139929098095747245480914715372749715492000470435033649696555802968585488445331677774362028479602928242281181025186836733 : Int) * ((715 * 2 ^ 520 : Nat) : Int) = (-116551652648371740835655128450800964954139929098095747245480914715372749715492000470435033649696555802968585488445331677774362028479602928242281181025186836733 : Int) * ((715 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS004G004082P05AtanDown * q11EdgeS004G004082P05AtanH0) - (((-q11EdgeS004G004082P05AtanDown) * q11EdgeS004G004082P05AtanP6) / (13 : Rat))) = q11EdgeS004G004082P05AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt59 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt60 : (-116551652646139688238610398372479682081818006670305028439224767773850194039538350345361289268121488107403528173182251385418488638993519660293424644149395623683 : Int) * ((715 * 2 ^ 520 : Nat) : Int) = (-116551652646139688238610398372479682081818006670305028439224767773850194039538350345361289268121488107403528173182251385418488638993519660293424644149395623683 : Int) * ((715 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS004G004082P05AtanDown * q11EdgeS004G004082P05AtanH0) + (((-q11EdgeS004G004082P05AtanDown) * q11EdgeS004G004082P05AtanP6) / (13 : Rat))) + (q11EdgeS004G004082P05AtanUp - q11EdgeS004G004082P05AtanDown)) = q11EdgeS004G004082P05AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_3ac151546a456ca2 : q11EdgeS004G004082P05AtanShifted.lo = N3.frac (97400298833841550625055829466601975265414541852412670890408128094535983733815430531048285023319695502618672459172751493953417710828280867896022699122870465065588816228508051) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G004082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_5c350a448d78d1df : q11EdgeS004G004082P05AtanShifted.hi = N3.frac (19480059766810883149751363937941251831140539900547351928658216539571484072809308236255215477671899033503296724553963108081765100790086594925814182761007692737181545272260937) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G004082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G004082P05AtanShifted_exact : atanS q11EdgeS004G004082P05AtanReduced = q11EdgeS004G004082P05AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G004082P05AtanReduced q11EdgeS004G004082P05AtanRatio q11EdgeS004G004082P05AtanIndex q11EdgeS004G004082P05AtanSeries q11EdgeS004G004082P05AtanShifted
    q11EdgeS004G004082P05AtanIndex_exact q11EdgeS004G004082P05AtanRatio_exact q11EdgeS004G004082P05AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G004082P05AtanSeries.lo = N3.frac (-116551652648371740835655128450800964954139929098095747245480914715372749715492000470435033649696555802968585488445331677774362028479602928242281181025186836733) (((715 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c98cfa54fbbb154c
  have hBridge9 : q11EdgeS004G004082P05AtanSeries.hi = N3.frac (-116551652646139688238610398372479682081818006670305028439224767773850194039538350345361289268121488107403528173182251385418488638993519660293424644149395623683) (((715 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_485c90db8d6a3af2
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt12 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt13 : ((463647609000806116214 : Int) * ((715 * 2 ^ 520 : Nat) : Int) + (-116551652648371740835655128450800964954139929098095747245480914715372749715492000470435033649696555802968585488445331677774362028479602928242281181025186836733 : Int) * 1000000000000000000000) * (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) = (97400298833841550625055829466601975265414541852412670890408128094535983733815430531048285023319695502618672459172751493953417710828280867896022699122870465065588816228508051 : Int) * 1000000000000000000000 * ((715 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS004G004082P05AtanSeries.lo) = N3.frac (97400298833841550625055829466601975265414541852412670890408128094535983733815430531048285023319695502618672459172751493953417710828280867896022699122870465065588816228508051) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt17 : (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt18 : ((463647609000806116215 : Int) * ((715 * 2 ^ 520 : Nat) : Int) + (-116551652646139688238610398372479682081818006670305028439224767773850194039538350345361289268121488107403528173182251385418488638993519660293424644149395623683 : Int) * 1000000000000000000000) * (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) = (19480059766810883149751363937941251831140539900547351928658216539571484072809308236255215477671899033503296724553963108081765100790086594925814182761007692737181545272260937 : Int) * 1000000000000000000000 * ((715 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS004G004082P05AtanSeries.hi) = N3.frac (19480059766810883149751363937941251831140539900547351928658216539571484072809308236255215477671899033503296724553963108081765100790086594925814182761007692737181545272260937) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G004082P05AtanShifted.lo = N3.frac (97400298833841550625055829466601975265414541852412670890408128094535983733815430531048285023319695502618672459172751493953417710828280867896022699122870465065588816228508051) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3ac151546a456ca2
  have hBridge21 : q11EdgeS004G004082P05AtanShifted.hi = N3.frac (19480059766810883149751363937941251831140539900547351928658216539571484072809308236255215477671899033503296724553963108081765100790086594925814182761007692737181545272260937) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5c350a448d78d1df
  have hInt22 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt23 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt24 : (97400298833841550625055829466601975265414541852412670890408128094535983733815430531048285023319695502618672459172751493953417710828280867896022699122870465065588816228508051 : Int) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) = (97400298833841550625055829466601975265414541852412670890408128094535983733815430531048285023319695502618672459172751493953417710828280867896022699122870465065588816228508051 : Int) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS004G004082P05AtanSeries.lo) = q11EdgeS004G004082P05AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt27 : (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt28 : (19480059766810883149751363937941251831140539900547351928658216539571484072809308236255215477671899033503296724553963108081765100790086594925814182761007692737181545272260937 : Int) * ((13637542724609375 * 2 ^ 520 : Nat) : Int) = (19480059766810883149751363937941251831140539900547351928658216539571484072809308236255215477671899033503296724553963108081765100790086594925814182761007692737181545272260937 : Int) * ((13637542724609375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS004G004082P05AtanSeries.hi) = q11EdgeS004G004082P05AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G004082P05AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_2bf56230c0c61a86 : q11EdgeS004G004082P05AtanPositive.lo = N3.frac (54048108418777995993019965039409219460698929350030192699556965449865395781745300184724485943597584622009963040518586397982454630828110533350705728282214352162770580861535927) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G004082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_de07da84a464efce : q11EdgeS004G004082P05AtanPositive.hi = N3.frac (270240542094102845089971052562473251912312519717090918947585231384108811201197888237944589915242393928318395424196506772549122936838307498872372025308393787450736763053678189) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G004082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G004082P05AtanPositive_exact : atanP q11EdgeS004G004082P05AtanMagnitude = q11EdgeS004G004082P05AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G004082P05AtanMagnitude q11EdgeS004G004082P05AtanReduced q11EdgeS004G004082P05AtanShifted q11EdgeS004G004082P05AtanPositive
    q11EdgeS004G004082P05AtanReduced_exact q11EdgeS004G004082P05AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G004082P05AtanMagnitude = N3.frac (226718692029938205437) (100202887368750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (100202887368750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 100202887368749999999 rfl
  have hInt7 : (1 : Int) * 100202887368750000000 < (226718692029938205437 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 126515804661188205436 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G004082P05AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G004082P05AtanShifted.lo = N3.frac (97400298833841550625055829466601975265414541852412670890408128094535983733815430531048285023319695502618672459172751493953417710828280867896022699122870465065588816228508051) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3ac151546a456ca2
  have hBridge24 : q11EdgeS004G004082P05AtanShifted.hi = N3.frac (19480059766810883149751363937941251831140539900547351928658216539571484072809308236255215477671899033503296724553963108081765100790086594925814182761007692737181545272260937) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5c350a448d78d1df
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt32 : (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt33 : ((157079632679489661923 : Int) * ((13637542724609375 * 2 ^ 520 : Nat) : Int) - (19480059766810883149751363937941251831140539900547351928658216539571484072809308236255215477671899033503296724553963108081765100790086594925814182761007692737181545272260937 : Int) * 100000000000000000000) * (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) = (54048108418777995993019965039409219460698929350030192699556965449865395781745300184724485943597584622009963040518586397982454630828110533350705728282214352162770580861535927 : Int) * 100000000000000000000 * ((13637542724609375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G004082P05AtanShifted.hi) = N3.frac (54048108418777995993019965039409219460698929350030192699556965449865395781745300184724485943597584622009963040518586397982454630828110533350705728282214352162770580861535927) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt42 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt43 : ((314159265358979323847 : Int) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) - (97400298833841550625055829466601975265414541852412670890408128094535983733815430531048285023319695502618672459172751493953417710828280867896022699122870465065588816228508051 : Int) * 200000000000000000000) * (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) = (270240542094102845089971052562473251912312519717090918947585231384108811201197888237944589915242393928318395424196506772549122936838307498872372025308393787450736763053678189 : Int) * 200000000000000000000 * ((68187713623046875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G004082P05AtanShifted.lo) = N3.frac (270240542094102845089971052562473251912312519717090918947585231384108811201197888237944589915242393928318395424196506772549122936838307498872372025308393787450736763053678189) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G004082P05AtanPositive.lo = N3.frac (54048108418777995993019965039409219460698929350030192699556965449865395781745300184724485943597584622009963040518586397982454630828110533350705728282214352162770580861535927) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2bf56230c0c61a86
  have hBridge46 : q11EdgeS004G004082P05AtanPositive.hi = N3.frac (270240542094102845089971052562473251912312519717090918947585231384108811201197888237944589915242393928318395424196506772549122936838307498872372025308393787450736763053678189) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_de07da84a464efce
  have hInt47 : (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt48 : (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt49 : (54048108418777995993019965039409219460698929350030192699556965449865395781745300184724485943597584622009963040518586397982454630828110533350705728282214352162770580861535927 : Int) * ((13637542724609375 * 2 ^ 520 : Nat) : Int) = (54048108418777995993019965039409219460698929350030192699556965449865395781745300184724485943597584622009963040518586397982454630828110533350705728282214352162770580861535927 : Int) * ((13637542724609375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G004082P05AtanShifted.hi) = q11EdgeS004G004082P05AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt52 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt53 : (270240542094102845089971052562473251912312519717090918947585231384108811201197888237944589915242393928318395424196506772549122936838307498872372025308393787450736763053678189 : Int) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) = (270240542094102845089971052562473251912312519717090918947585231384108811201197888237944589915242393928318395424196506772549122936838307498872372025308393787450736763053678189 : Int) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G004082P05AtanShifted.lo) = q11EdgeS004G004082P05AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G004082P05AtanValue_exact : atanI q11EdgeS004G004082P05AtanArgument = q11EdgeS004G004082P05AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G004082P05AtanArgument q11EdgeS004G004082P05AtanMagnitude q11EdgeS004G004082P05AtanPositive q11EdgeS004G004082P05AtanValue
    q11EdgeS004G004082P05AtanMagnitude_exact q11EdgeS004G004082P05AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G004082P05AtanArgument = N3.frac (226718692029938205437) (100202887368750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (100202887368750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 100202887368749999999 rfl
  have hInt7 : (0 : Int) * 100202887368750000000 ≤ (226718692029938205437 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 226718692029938205437 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G004082P05AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G004082P05AtanPositive.lo = N3.frac (54048108418777995993019965039409219460698929350030192699556965449865395781745300184724485943597584622009963040518586397982454630828110533350705728282214352162770580861535927) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2bf56230c0c61a86
  have hBridge10 : q11EdgeS004G004082P05AtanPositive.hi = N3.frac (270240542094102845089971052562473251912312519717090918947585231384108811201197888237944589915242393928318395424196506772549122936838307498872372025308393787450736763053678189) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_de07da84a464efce
  have hInt11 : 0 < ((13637542724609375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 13637542724609375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt12 : (1269540196523 : Int) * ((13637542724609375 * 2 ^ 520 : Nat) : Int) ≤ (54048108418777995993019965039409219460698929350030192699556965449865395781745300184724485943597584622009963040518586397982454630828110533350705728282214352162770580861535927 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 20675350267107267677419930432706409185519640562528132610309614990734777378364078520482528236189338316797119529909248708657587468289480310034589493000221069112399563275108352 rfl
  have hInt13 : (54048108418777995993019965039409219460698929350030192699556965449865395781745300184724485943597584622009963040518586397982454630828110533350705728282214352162770580861535927 : Int) * 1099511627776 < ((1269540196523 : Int)+1) * ((13637542724609375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 26134135425807561063768682231928258691178340695887693879301451573039935910222767614348234084071091130460560053114860306774219300316680810628008451527855730887600436724891647 rfl
  have hBridge14 : (rdn q11EdgeS004G004082P05AtanPositive.lo) = N3.frac (1269540196523) 1099511627776 := root129_rdn_cert (1269540196523 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((68187713623046875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt16 : ((1269540196525 : Int)-1) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) < (270240542094102845089971052562473251912312519717090918947585231384108811201197888237944589915242393928318395424196506772549122936838307498872372025308393787450736763053678189 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 103377002814866897628963338333718735546245346783526135140106064661857096324201478480159285067621861759482509972013784520929199581975692058212566097140123755634922051457777663 rfl
  have hInt17 : (270240542094102845089971052562473251912312519717090918947585231384108811201197888237944589915242393928318395424196506772549122936838307498872372025308393787450736763053678189 : Int) * 1099511627776 ≤ (1269540196525 : Int) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 130670425649707246076979724989454603837244559508552997307949268157016470118732752193994526533680285476805887943106760556229834261055113545100423625500260244365077948542222336 rfl
  have hBridge18 : (rup q11EdgeS004G004082P05AtanPositive.hi) = N3.frac (1269540196525) 1099511627776 := root129_rup_cert (1269540196525 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G004082P05AtanValue.lo = N3.frac (1269540196523) (1099511627776) := rfl
  have hBridge20 : q11EdgeS004G004082P05AtanValue.hi = N3.frac (1269540196525) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1269540196523 : Int) * 1099511627776 = (1269540196523 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G004082P05AtanPositive.lo) = q11EdgeS004G004082P05AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1269540196525 : Int) * 1099511627776 = (1269540196525 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G004082P05AtanPositive.hi) = q11EdgeS004G004082P05AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G004082P05 : EV := ⟨⟨((-153436581461 : Rat) / 1099511627776), ((-153436581457 : Rat) / 1099511627776)⟩, ⟨((848748751663 : Rat) / 2199023255552), ((848748751665 : Rat) / 2199023255552)⟩, ⟨((1269540196523 : Rat) / 1099511627776), ((1269540196525 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS004G004082P05AtU_exact : edge q11EdgeS004G004082P05U q11EdgeS004G004082Y = q11EdgeS004G004082P05 := by
  refine q11Edge082_exact q11EdgeS004G004082P05U q11EdgeS004G004082Y q11EdgeS004G004082P05LogArgument q11EdgeS004G004082P05AtanArgument q11EdgeS004G004082P05LogValue q11EdgeS004G004082P05AtanValue q11EdgeS004G004082P05
    q11EdgeS004G004082P05LogArgument_exact q11EdgeS004G004082P05AtanArgument_exact q11EdgeS004G004082P05LogValue_exact q11EdgeS004G004082P05AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G004082P05U = N3.frac (226718692029938205437) (168503763138960002500) := rfl
  have hBridge5 : q11EdgeS004G004082Y = N3.frac (40081154947500000) (67401505255584001) := rfl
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
  have hInt17 : 0 < (168503763138960002500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 168503763138960002499 rfl
  have hInt18 : (0 : Int) * 168503763138960002500 ≤ (226718692029938205437 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 226718692029938205437 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G004082P05U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (67401505255584001 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 67401505255584000 rfl
  have hInt22 : (0 : Int) * 67401505255584001 ≤ (40081154947500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 40081154947500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G004082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G004082P05LogValue.lo = N3.frac (848748751663) (1099511627776) := rfl
  have hBridge25 : q11EdgeS004G004082P05LogValue.hi = N3.frac (848748751665) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (848748751663 : Int) * (2199023255552 : Int) = (848748751663 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G004082P05LogValue.lo) = N3.frac (848748751663) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (848748751665 : Int) * (2199023255552 : Int) = (848748751665 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G004082P05LogValue.hi) = N3.frac (848748751665) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G004082P05AtanValue.lo = N3.frac (1269540196523) (1099511627776) := rfl
  have hBridge37 : q11EdgeS004G004082P05AtanValue.hi = N3.frac (1269540196525) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((848748751663 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1350274503889 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G004082P05LogValue.lo) - (1 : Rat)) = N3.frac (-1350274503889) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (168503763138960002500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (370543693790598919265064058880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (226718692029938205437 : Int) * (-1350274503889 : Int) * (370543693790598919265064058880000 : Int) = (-306132469403087788681772137444493 : Int) * 168503763138960002500 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS004G004082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G004082P05LogValue.lo) - (1 : Rat))) = N3.frac (-306132469403087788681772137444493) (370543693790598919265064058880000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (67401505255584001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2315898086191243245406650368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (40081154947500000 : Int) * (1269540196523 : Int) * (2315898086191243245406650368 : Int) = (1590144916528686367110703125 : Int) * 67401505255584001 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS004G004082Y * q11EdgeS004G004082P05AtanValue.lo) = N3.frac (1590144916528686367110703125) (2315898086191243245406650368) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (370543693790598919265064058880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2315898086191243245406650368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (370543693790598919265064058880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-306132469403087788681772137444493 : Int) * 2315898086191243245406650368 + (1590144916528686367110703125 : Int) * 370543693790598919265064058880000) * (370543693790598919265064058880000 : Int) = (-51709282758497969944059637444493 : Int) * 370543693790598919265064058880000 * 2315898086191243245406650368 := rfl
  have hBridge57 : ((q11EdgeS004G004082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G004082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS004G004082Y * q11EdgeS004G004082P05AtanValue.lo)) = N3.frac (-51709282758497969944059637444493) (370543693790598919265064058880000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((848748751665 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1350274503887 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G004082P05LogValue.hi) - (1 : Rat)) = N3.frac (-1350274503887) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (168503763138960002500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (370543693790598919265064058880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (226718692029938205437 : Int) * (-1350274503887 : Int) * (370543693790598919265064058880000 : Int) = (-306132469402634351297712261033619 : Int) * 168503763138960002500 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS004G004082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G004082P05LogValue.hi) - (1 : Rat))) = N3.frac (-306132469402634351297712261033619) (370543693790598919265064058880000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (67401505255584001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2315898086191243245406650368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (40081154947500000 : Int) * (1269540196525 : Int) * (2315898086191243245406650368 : Int) = (1590144916531191439294921875 : Int) * 67401505255584001 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS004G004082Y * q11EdgeS004G004082P05AtanValue.hi) = N3.frac (1590144916531191439294921875) (2315898086191243245406650368) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (370543693790598919265064058880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2315898086191243245406650368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (370543693790598919265064058880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-306132469402634351297712261033619 : Int) * 2315898086191243245406650368 + (1590144916531191439294921875 : Int) * 370543693790598919265064058880000) * (370543693790598919265064058880000 : Int) = (-51709282757643721010524761033619 : Int) * 370543693790598919265064058880000 * 2315898086191243245406650368 := rfl
  have hBridge77 : ((q11EdgeS004G004082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G004082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS004G004082Y * q11EdgeS004G004082P05AtanValue.hi)) = N3.frac (-51709282757643721010524761033619) (370543693790598919265064058880000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (370543693790598919265064058880000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-153436581461 : Int) * 370543693790598919265064058880000 ≤ (-51709282758497969944059637444493 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 235516521808028093509521146642432 rfl
  have hInt80 : (-51709282758497969944059637444493 : Int) * 1099511627776 < ((-153436581461 : Int)+1) * 370543693790598919265064058880000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 135027171982570825755542912237567 rfl
  have hBridge81 : (rdn ((q11EdgeS004G004082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G004082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS004G004082Y * q11EdgeS004G004082P05AtanValue.lo))) = N3.frac (-153436581461) 1099511627776 := root129_rdn_cert (-153436581461 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (370543693790598919265064058880000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-153436581457 : Int)-1) * 370543693790598919265064058880000 < (-51709282757643721010524761033619 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 63142075873075331901385296838655 rfl
  have hInt84 : (-51709282757643721010524761033619 : Int) * 1099511627776 ≤ (-153436581457 : Int) * 370543693790598919265064058880000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 307401617917523587363678762041344 rfl
  have hBridge85 : (rup ((q11EdgeS004G004082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G004082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS004G004082Y * q11EdgeS004G004082P05AtanValue.hi))) = N3.frac (-153436581457) 1099511627776 := root129_rup_cert (-153436581457 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G004082P05.g.lo = N3.frac (-153436581461) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-153436581461 : Int) * 1099511627776 = (-153436581461 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G004082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G004082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS004G004082Y * q11EdgeS004G004082P05AtanValue.lo))) = q11EdgeS004G004082P05.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G004082P05.g.hi = N3.frac (-153436581457) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-153436581457 : Int) * 1099511627776 = (-153436581457 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G004082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G004082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS004G004082Y * q11EdgeS004G004082P05AtanValue.hi))) = q11EdgeS004G004082P05.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G004082P05.l.lo = N3.frac (848748751663) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (848748751663 : Int) * 2199023255552 = (848748751663 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G004082P05LogValue.lo) = q11EdgeS004G004082P05.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G004082P05.l.hi = N3.frac (848748751665) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (848748751665 : Int) * 2199023255552 = (848748751665 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G004082P05LogValue.hi) = q11EdgeS004G004082P05.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G004082P05.a.lo = N3.frac (1269540196523) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1269540196523 : Int) * 1099511627776 = (1269540196523 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS004G004082P05AtanValue.lo = q11EdgeS004G004082P05.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G004082P05.a.hi = N3.frac (1269540196525) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1269540196525 : Int) * 1099511627776 = (1269540196525 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS004G004082P05AtanValue.hi = q11EdgeS004G004082P05.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G004082P05_exact : edge (q11EdgeS004G004082X - pinnedEdge 5) q11EdgeS004G004082Y = q11EdgeS004G004082P05 := by
  rw [q11EdgeS004G004082P05U_exact]
  exact q11EdgeS004G004082P05AtU_exact

end Li2Lean.P0.Q11Data
end
