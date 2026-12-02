/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S002G013.Coordinates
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
def q11EdgeS002G013082F00U : Rat := ((227203527463653200949 : Rat) / 78528165991004005000)
def q11EdgeS002G013082F00LogArgument : Rat := ((51786618108600772353105947496253774500601 : Rat) / 6166672853910678022690587926040025000000)
def q11EdgeS002G013082F00AtanArgument : Rat := ((227203527463653200949 : Rat) / 12852051068750000000)
theorem q11EdgeS002G013082F00U_exact : q11EdgeS002G013082X + frequencyEdge 0 = q11EdgeS002G013082F00U := by
  have hBridge1 : q11EdgeS002G013082X = N3.frac (187939444468151198449) (78528165991004005000) := rfl
  have hBridge2 : frequencyEdge 0 = N3.frac (1) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, Nat.cast_one, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (78528165991004005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (78528165991004005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((187939444468151198449 : Int) * 2 + (1 : Int) * 78528165991004005000) * (78528165991004005000 : Int) = (227203527463653200949 : Int) * 78528165991004005000 * 2 := rfl
  have hBridge7 : (q11EdgeS002G013082X + frequencyEdge 0) = N3.frac (227203527463653200949) (78528165991004005000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G013082F00U = N3.frac (227203527463653200949) (78528165991004005000) := rfl
  have hInt9 : (78528165991004005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (78528165991004005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (227203527463653200949 : Int) * 78528165991004005000 = (227203527463653200949 : Int) * 78528165991004005000 := rfl
  have hBridge12 : (q11EdgeS002G013082X + frequencyEdge 0) = q11EdgeS002G013082F00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G013082F00LogArgument_exact : q11EdgeS002G013082F00U ^ 2 + q11EdgeS002G013082Y ^ 2 = q11EdgeS002G013082F00LogArgument := by
  have hBridge1 : q11EdgeS002G013082F00U = N3.frac (227203527463653200949) (78528165991004005000) := rfl
  have hInt2 : (78528165991004005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (78528165991004005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6166672853910678022690587926040025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (227203527463653200949 : Int) * (227203527463653200949 : Int) * (6166672853910678022690587926040025000000 : Int) = (51621442891927014335879384996253774500601 : Int) * 78528165991004005000 * 78528165991004005000 := rfl
  have hBridge6 : (q11EdgeS002G013082F00U * q11EdgeS002G013082F00U) = N3.frac (51621442891927014335879384996253774500601) (6166672853910678022690587926040025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G013082F00U ^ 2) = (q11EdgeS002G013082F00U * q11EdgeS002G013082F00U) := pow_two q11EdgeS002G013082F00U
  have hBridge8 : (q11EdgeS002G013082F00U ^ 2) = N3.frac (51621442891927014335879384996253774500601) (6166672853910678022690587926040025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G013082Y = N3.frac (2570410213750000) (15705633198200801) := rfl
  have hInt10 : (15705633198200801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (15705633198200801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (246666914156427120907623517041601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2570410213750000 : Int) * (2570410213750000 : Int) * (246666914156427120907623517041601 : Int) = (6607008666950320689062500000000 : Int) * 15705633198200801 * 15705633198200801 := rfl
  have hBridge14 : (q11EdgeS002G013082Y * q11EdgeS002G013082Y) = N3.frac (6607008666950320689062500000000) (246666914156427120907623517041601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G013082Y ^ 2) = (q11EdgeS002G013082Y * q11EdgeS002G013082Y) := pow_two q11EdgeS002G013082Y
  have hBridge16 : (q11EdgeS002G013082Y ^ 2) = N3.frac (6607008666950320689062500000000) (246666914156427120907623517041601) := hBridge15.trans hBridge14
  have hInt17 : (6166672853910678022690587926040025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (246666914156427120907623517041601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6166672853910678022690587926040025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((51621442891927014335879384996253774500601 : Int) * 246666914156427120907623517041601 + (6607008666950320689062500000000 : Int) * 6166672853910678022690587926040025000000) * (6166672853910678022690587926040025000000 : Int) = (51786618108600772353105947496253774500601 : Int) * 6166672853910678022690587926040025000000 * 246666914156427120907623517041601 := rfl
  have hBridge21 : ((q11EdgeS002G013082F00U ^ 2) + (q11EdgeS002G013082Y ^ 2)) = N3.frac (51786618108600772353105947496253774500601) (6166672853910678022690587926040025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G013082F00LogArgument = N3.frac (51786618108600772353105947496253774500601) (6166672853910678022690587926040025000000) := rfl
  have hInt23 : (6166672853910678022690587926040025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6166672853910678022690587926040025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (51786618108600772353105947496253774500601 : Int) * 6166672853910678022690587926040025000000 = (51786618108600772353105947496253774500601 : Int) * 6166672853910678022690587926040025000000 := rfl
  have hBridge26 : ((q11EdgeS002G013082F00U ^ 2) + (q11EdgeS002G013082Y ^ 2)) = q11EdgeS002G013082F00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G013082F00AtanArgument_exact : q11EdgeS002G013082F00U / q11EdgeS002G013082Y = q11EdgeS002G013082F00AtanArgument := by
  have hBridge1 : q11EdgeS002G013082F00U = N3.frac (227203527463653200949) (78528165991004005000) := rfl
  have hBridge2 : q11EdgeS002G013082Y = N3.frac (2570410213750000) (15705633198200801) := rfl
  have hInt3 : (78528165991004005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (15705633198200801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (12852051068750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (2570410213750000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (227203527463653200949 : Int) * 15705633198200801 * (12852051068750000000 : Int) = (227203527463653200949 : Int) * 78528165991004005000 * (2570410213750000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G013082F00U / q11EdgeS002G013082Y) = N3.frac (227203527463653200949) (12852051068750000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G013082F00AtanArgument = N3.frac (227203527463653200949) (12852051068750000000) := rfl
  have hInt10 : (12852051068750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (12852051068750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (227203527463653200949 : Int) * 12852051068750000000 = (227203527463653200949 : Int) * 12852051068750000000 := rfl
  have hBridge13 : (q11EdgeS002G013082F00U / q11EdgeS002G013082Y) = q11EdgeS002G013082F00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G013082F00LogK : Int := 3
def q11EdgeS002G013082F00LogDown : Rat := ((1154187803587 : Rat) / 1099511627776)
def q11EdgeS002G013082F00LogUp : Rat := ((288546950897 : Rat) / 274877906944)
def q11EdgeS002G013082F00LogY : Rat := ((54676175811 : Rat) / 2253699431363)
theorem q11EdgeS002G013082F00LogK_exact : logRed q11EdgeS002G013082F00LogArgument = q11EdgeS002G013082F00LogK := by
  have hBridge1 : q11EdgeS002G013082F00LogArgument = N3.frac (51786618108600772353105947496253774500601) (6166672853910678022690587926040025000000) := rfl
  have hInt2 : (6166672853910678022690587926040025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (510994850253776697623134444478809859401 : Int) * 51786618108600772353105947496253774500601 + (-4291243559121561058077113663510758009752 : Int) * 6166672853910678022690587926040025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G013082F00LogArgument.num = (51786618108600772353105947496253774500601 : Int) ∧ q11EdgeS002G013082F00LogArgument.den = (6166672853910678022690587926040025000000 : Nat) := N3.canonical hInt2 (510994850253776697623134444478809859401) (-4291243559121561058077113663510758009752) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 135 ≤ 51786618108600772353105947496253774500601 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (51786618108600772353105947496253774500601 : Nat) < 2 ^ (135 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 51786618108600772353105947496253774500601 = 135 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 132 ≤ 6166672853910678022690587926040025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (6166672853910678022690587926040025000000 : Nat) < 2 ^ (132 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 6166672853910678022690587926040025000000 = 132 := N3.log2 hInt8 hInt9
  have hBridge11 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt12 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt13 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge14 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (3 : Int) = (8 : Rat) := hBridge14
  have hBridge16 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge15.trans hBridge11
  have hInt17 : (6166672853910678022690587926040025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (49333382831285424181524703408320200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (51786618108600772353105947496253774500601 : Int) * 1 * (49333382831285424181524703408320200000000 : Int) = (51786618108600772353105947496253774500601 : Int) * 6166672853910678022690587926040025000000 * (8 : Int) := rfl
  have hBridge22 : (q11EdgeS002G013082F00LogArgument / pow2z (3 : Int)) = N3.frac (51786618108600772353105947496253774500601) (49333382831285424181524703408320200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (49333382831285424181524703408320200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 49333382831285424181524703408320199999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (51786618108600772353105947496253774500601 : Int) * 3 ≤ (4 : Int) * 49333382831285424181524703408320200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 41973676999339379666780971144519476498197 rfl
  have hBridge42 : (q11EdgeS002G013082F00LogArgument / pow2z (3 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (49333382831285424181524703408320200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 49333382831285424181524703408320199999999 rfl
  have hInt45 : (2 : Int) * 49333382831285424181524703408320200000000 ≤ (51786618108600772353105947496253774500601 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 56693088663231468696268435672120923501803 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G013082F00LogArgument / pow2z (3 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (135 : Int) - 132 = 3 := rfl
  have he : (Nat.log2 q11EdgeS002G013082F00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G013082F00LogArgument.den : Int) = 3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 51786618108600772353105947496253774500601 : Int) - (Nat.log2 6166672853910678022690587926040025000000 : Int)) = 3
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G013082F00LogArgument (3) he hBridge42 hBridge46
theorem q11EdgeS002G013082F00LogDown_exact : rdn (q11EdgeS002G013082F00LogArgument / pow2z q11EdgeS002G013082F00LogK) = q11EdgeS002G013082F00LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G013082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS002G013082F00LogK]
  have hBridge8 : pow2z q11EdgeS002G013082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G013082F00LogArgument = N3.frac (51786618108600772353105947496253774500601) (6166672853910678022690587926040025000000) := rfl
  have hInt10 : (6166672853910678022690587926040025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (49333382831285424181524703408320200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (51786618108600772353105947496253774500601 : Int) * 1 * (49333382831285424181524703408320200000000 : Int) = (51786618108600772353105947496253774500601 : Int) * 6166672853910678022690587926040025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS002G013082F00LogArgument / pow2z q11EdgeS002G013082F00LogK) = N3.frac (51786618108600772353105947496253774500601) (49333382831285424181524703408320200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (49333382831285424181524703408320200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1154187803587 : Int) * 49333382831285424181524703408320200000000 ≤ (51786618108600772353105947496253774500601 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 43774431732723569362074803935289600293376 rfl
  have hInt18 : (51786618108600772353105947496253774500601 : Int) * 1099511627776 < ((1154187803587 : Int)+1) * 49333382831285424181524703408320200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5558951098561854819449899473030599706623 rfl
  have hBridge19 : (rdn (q11EdgeS002G013082F00LogArgument / pow2z q11EdgeS002G013082F00LogK)) = N3.frac (1154187803587) 1099511627776 := root129_rdn_cert (1154187803587 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G013082F00LogDown = N3.frac (1154187803587) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1154187803587 : Int) * 1099511627776 = (1154187803587 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G013082F00LogArgument / pow2z q11EdgeS002G013082F00LogK)) = q11EdgeS002G013082F00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G013082F00LogUp_exact : rup (q11EdgeS002G013082F00LogArgument / pow2z q11EdgeS002G013082F00LogK) = q11EdgeS002G013082F00LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G013082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS002G013082F00LogK]
  have hBridge8 : pow2z q11EdgeS002G013082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G013082F00LogArgument = N3.frac (51786618108600772353105947496253774500601) (6166672853910678022690587926040025000000) := rfl
  have hInt10 : (6166672853910678022690587926040025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (49333382831285424181524703408320200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (51786618108600772353105947496253774500601 : Int) * 1 * (49333382831285424181524703408320200000000 : Int) = (51786618108600772353105947496253774500601 : Int) * 6166672853910678022690587926040025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS002G013082F00LogArgument / pow2z q11EdgeS002G013082F00LogK) = N3.frac (51786618108600772353105947496253774500601) (49333382831285424181524703408320200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (49333382831285424181524703408320200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1154187803588 : Int)-1) * 49333382831285424181524703408320200000000 < (51786618108600772353105947496253774500601 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 43774431732723569362074803935289600293375 rfl
  have hInt18 : (51786618108600772353105947496253774500601 : Int) * 1099511627776 ≤ (1154187803588 : Int) * 49333382831285424181524703408320200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5558951098561854819449899473030599706624 rfl
  have hBridge19 : (rup (q11EdgeS002G013082F00LogArgument / pow2z q11EdgeS002G013082F00LogK)) = N3.frac (1154187803588) 1099511627776 := root129_rup_cert (1154187803588 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G013082F00LogUp = N3.frac (288546950897) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1154187803588 : Int) * 274877906944 = (288546950897 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G013082F00LogArgument / pow2z q11EdgeS002G013082F00LogK)) = q11EdgeS002G013082F00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G013082F00LogY_exact : logCoordinate q11EdgeS002G013082F00LogDown = q11EdgeS002G013082F00LogY := by
  have hBridge1 : q11EdgeS002G013082F00LogDown = N3.frac (1154187803587) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1154187803587 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (54676175811 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS002G013082F00LogDown - (1 : Rat)) = N3.frac (54676175811) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1154187803587 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2253699431363 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS002G013082F00LogDown + (1 : Rat)) = N3.frac (2253699431363) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2253699431363 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2253699431363 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (54676175811 : Int) * 1099511627776 * (2253699431363 : Int) = (54676175811 : Int) * 1099511627776 * (2253699431363 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G013082F00LogDown - (1 : Rat)) / (q11EdgeS002G013082F00LogDown + (1 : Rat))) = N3.frac (54676175811) (2253699431363) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G013082F00LogDown = ((q11EdgeS002G013082F00LogDown - (1 : Rat)) / (q11EdgeS002G013082F00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G013082F00LogDown = N3.frac (54676175811) (2253699431363) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G013082F00LogY = N3.frac (54676175811) (2253699431363) := rfl
  have hInt23 : (2253699431363 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2253699431363 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (54676175811 : Int) * 2253699431363 = (54676175811 : Int) * 2253699431363 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G013082F00LogDown = q11EdgeS002G013082F00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G013082F00LogH0 : Rat := ((1301685022682935111052134278964991573853261901552755960409528051948247119517646371384787917278520831068058550484689770540928748 : Rat) / 1301429601386125986249761242249490663314850852508045964729099533011606197646814253068537073403866969824209647845925930189341865)
def q11EdgeS002G013082F00LogH1 : Rat := ((256319765827903063373176336302793744124280486981434552996004232257656985703681270217375697320301499969 : Rat) / 768687723541740356291774270381858393444569815490397121063911222919683069048061718344001614267498790755)
def q11EdgeS002G013082F00LogH2 : Rat := ((10093675165670553722721606020825363219763726596302149763673014969277393315168 : Rat) / 50447157469024662320190778884490290925450544597392435189073174464557188629465)
def q11EdgeS002G013082F00LogH3 : Rat := ((283906626016222534612776312407671236395568925969255 : Rat) / 1986436587002196209036205300041813611776745288296797)
def q11EdgeS002G013082F00LogH4 : Rat := ((55897677753996843461984948 : Rat) / 502836951565665045255739131)
def q11EdgeS002G013082F00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G013082F00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G013082F00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G013082F00LogP1 : Rat := ((2989484201315381507721 : Rat) / 5079161126925909548037769)
def q11EdgeS002G013082F00LogP2 : Rat := ((8937015789914264470338443527254371182613841 : Rat) / 25797877753275275442028640260283293659438250497361)
def q11EdgeS002G013082F00LogP3 : Rat := ((26717067510854798292961954561637735361387660492486567996302966361 : Rat) / 131031577841622499532963062037637119286884531421798532958631621985862827609)
def q11EdgeS002G013082F00LogP4 : Rat := ((79870251229176884535308663475237568840827839083922911402545223552658778045836924773281 : Rat) / 665530496572935373412791576088189085233393779645365472782607119410981012162823998566235163867964321)
def q11EdgeS002G013082F00LogP5 : Rat := ((238770854204714726807419335468195641518238536712040670891909676248157123872919665890490599815772417876002601 : Rat) / 3380336626976950613635743486362313411207404811709210297997661124705470643238478579398797593256797324218726358041366052439849)
def q11EdgeS002G013082F00LogP6 : Rat := ((713801696379573007501725275891306335124881191715426967329172752663453508699786049196568611319119655298155702710346153727897582321 : Rat) / 17169274391665176413300258723193259765461185413520575100439188510314869571449382767293287065195581593213775483689950306936742976843963239212852656881)
theorem q11EdgeS002G013082F00LogH6_exact : hsum (q11EdgeS002G013082F00LogY ^ 2) 6 0 = q11EdgeS002G013082F00LogH6 := by
  have hBridge1 : q11EdgeS002G013082F00LogY = N3.frac (54676175811) (2253699431363) := rfl
  have hInt2 : (2253699431363 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2253699431363 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5079161126925909548037769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (54676175811 : Int) * (54676175811 : Int) * (5079161126925909548037769 : Int) = (2989484201315381507721 : Int) * 2253699431363 * 2253699431363 := rfl
  have hBridge6 : (q11EdgeS002G013082F00LogY * q11EdgeS002G013082F00LogY) = N3.frac (2989484201315381507721) (5079161126925909548037769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G013082F00LogY ^ 2) = (q11EdgeS002G013082F00LogY * q11EdgeS002G013082F00LogY) := pow_two q11EdgeS002G013082F00LogY
  have hBridge8 : (q11EdgeS002G013082F00LogY ^ 2) = N3.frac (2989484201315381507721) (5079161126925909548037769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G013082F00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G013082F00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G013082F00LogH5_exact : hsum (q11EdgeS002G013082F00LogY ^ 2) 5 1 = q11EdgeS002G013082F00LogH5 := by
  have hBridge1 : q11EdgeS002G013082F00LogY = N3.frac (54676175811) (2253699431363) := rfl
  have hInt2 : (2253699431363 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2253699431363 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5079161126925909548037769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (54676175811 : Int) * (54676175811 : Int) * (5079161126925909548037769 : Int) = (2989484201315381507721 : Int) * 2253699431363 * 2253699431363 := rfl
  have hBridge6 : (q11EdgeS002G013082F00LogY * q11EdgeS002G013082F00LogY) = N3.frac (2989484201315381507721) (5079161126925909548037769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G013082F00LogY ^ 2) = (q11EdgeS002G013082F00LogY * q11EdgeS002G013082F00LogY) := pow_two q11EdgeS002G013082F00LogY
  have hBridge8 : (q11EdgeS002G013082F00LogY ^ 2) = N3.frac (2989484201315381507721) (5079161126925909548037769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G013082F00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G013082F00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5079161126925909548037769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2989484201315381507721 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5079161126925909548037769 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G013082F00LogY ^ 2) * q11EdgeS002G013082F00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G013082F00LogY ^ 2) * q11EdgeS002G013082F00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G013082F00LogY ^ 2) * q11EdgeS002G013082F00LogH6)) = q11EdgeS002G013082F00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G013082F00LogY ^ 2) 5 0 q11EdgeS002G013082F00LogH6 q11EdgeS002G013082F00LogH5 q11EdgeS002G013082F00LogH6_exact hBridge32
theorem q11EdgeS002G013082F00LogH4_exact : hsum (q11EdgeS002G013082F00LogY ^ 2) 4 2 = q11EdgeS002G013082F00LogH4 := by
  have hBridge1 : q11EdgeS002G013082F00LogY = N3.frac (54676175811) (2253699431363) := rfl
  have hInt2 : (2253699431363 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2253699431363 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5079161126925909548037769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (54676175811 : Int) * (54676175811 : Int) * (5079161126925909548037769 : Int) = (2989484201315381507721 : Int) * 2253699431363 * 2253699431363 := rfl
  have hBridge6 : (q11EdgeS002G013082F00LogY * q11EdgeS002G013082F00LogY) = N3.frac (2989484201315381507721) (5079161126925909548037769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G013082F00LogY ^ 2) = (q11EdgeS002G013082F00LogY * q11EdgeS002G013082F00LogY) := pow_two q11EdgeS002G013082F00LogY
  have hBridge8 : (q11EdgeS002G013082F00LogY ^ 2) = N3.frac (2989484201315381507721) (5079161126925909548037769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G013082F00LogH4 = N3.frac (55897677753996843461984948) (502836951565665045255739131) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G013082F00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5079161126925909548037769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (55870772396185005028415459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2989484201315381507721 : Int) * (1 : Int) * (55870772396185005028415459 : Int) = (2989484201315381507721 : Int) * 5079161126925909548037769 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G013082F00LogY ^ 2) * q11EdgeS002G013082F00LogH5) = N3.frac (2989484201315381507721) (55870772396185005028415459) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (55870772396185005028415459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (502836951565665045255739131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 55870772396185005028415459 + (2989484201315381507721 : Int) * 9) * (502836951565665045255739131 : Int) = (55897677753996843461984948 : Int) * 9 * 55870772396185005028415459 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G013082F00LogY ^ 2) * q11EdgeS002G013082F00LogH5)) = N3.frac (55897677753996843461984948) (502836951565665045255739131) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (502836951565665045255739131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (502836951565665045255739131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (55897677753996843461984948 : Int) * 502836951565665045255739131 = (55897677753996843461984948 : Int) * 502836951565665045255739131 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G013082F00LogY ^ 2) * q11EdgeS002G013082F00LogH5)) = q11EdgeS002G013082F00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G013082F00LogY ^ 2) 4 1 q11EdgeS002G013082F00LogH5 q11EdgeS002G013082F00LogH4 q11EdgeS002G013082F00LogH5_exact hBridge32
theorem q11EdgeS002G013082F00LogH3_exact : hsum (q11EdgeS002G013082F00LogY ^ 2) 3 3 = q11EdgeS002G013082F00LogH3 := by
  have hBridge1 : q11EdgeS002G013082F00LogY = N3.frac (54676175811) (2253699431363) := rfl
  have hInt2 : (2253699431363 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2253699431363 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5079161126925909548037769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (54676175811 : Int) * (54676175811 : Int) * (5079161126925909548037769 : Int) = (2989484201315381507721 : Int) * 2253699431363 * 2253699431363 := rfl
  have hBridge6 : (q11EdgeS002G013082F00LogY * q11EdgeS002G013082F00LogY) = N3.frac (2989484201315381507721) (5079161126925909548037769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G013082F00LogY ^ 2) = (q11EdgeS002G013082F00LogY * q11EdgeS002G013082F00LogY) := pow_two q11EdgeS002G013082F00LogY
  have hBridge8 : (q11EdgeS002G013082F00LogY ^ 2) = N3.frac (2989484201315381507721) (5079161126925909548037769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G013082F00LogH3 = N3.frac (283906626016222534612776312407671236395568925969255) (1986436587002196209036205300041813611776745288296797) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G013082F00LogH4 = N3.frac (55897677753996843461984948) (502836951565665045255739131) := rfl
  have hInt19 : (5079161126925909548037769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (502836951565665045255739131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (283776655286028029862315042863116230253820755470971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2989484201315381507721 : Int) * (55897677753996843461984948 : Int) * (283776655286028029862315042863116230253820755470971 : Int) = (18567247170643535780181363507858020249738642612 : Int) * 5079161126925909548037769 * 502836951565665045255739131 := rfl
  have hBridge23 : ((q11EdgeS002G013082F00LogY ^ 2) * q11EdgeS002G013082F00LogH4) = N3.frac (18567247170643535780181363507858020249738642612) (283776655286028029862315042863116230253820755470971) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (283776655286028029862315042863116230253820755470971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1986436587002196209036205300041813611776745288296797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 283776655286028029862315042863116230253820755470971 + (18567247170643535780181363507858020249738642612 : Int) * 7) * (1986436587002196209036205300041813611776745288296797 : Int) = (283906626016222534612776312407671236395568925969255 : Int) * 7 * 283776655286028029862315042863116230253820755470971 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G013082F00LogY ^ 2) * q11EdgeS002G013082F00LogH4)) = N3.frac (283906626016222534612776312407671236395568925969255) (1986436587002196209036205300041813611776745288296797) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1986436587002196209036205300041813611776745288296797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1986436587002196209036205300041813611776745288296797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (283906626016222534612776312407671236395568925969255 : Int) * 1986436587002196209036205300041813611776745288296797 = (283906626016222534612776312407671236395568925969255 : Int) * 1986436587002196209036205300041813611776745288296797 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G013082F00LogY ^ 2) * q11EdgeS002G013082F00LogH4)) = q11EdgeS002G013082F00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G013082F00LogY ^ 2) 3 2 q11EdgeS002G013082F00LogH4 q11EdgeS002G013082F00LogH3 q11EdgeS002G013082F00LogH4_exact hBridge32
theorem q11EdgeS002G013082F00LogH2_exact : hsum (q11EdgeS002G013082F00LogY ^ 2) 2 4 = q11EdgeS002G013082F00LogH2 := by
  have hBridge1 : q11EdgeS002G013082F00LogY = N3.frac (54676175811) (2253699431363) := rfl
  have hInt2 : (2253699431363 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2253699431363 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5079161126925909548037769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (54676175811 : Int) * (54676175811 : Int) * (5079161126925909548037769 : Int) = (2989484201315381507721 : Int) * 2253699431363 * 2253699431363 := rfl
  have hBridge6 : (q11EdgeS002G013082F00LogY * q11EdgeS002G013082F00LogY) = N3.frac (2989484201315381507721) (5079161126925909548037769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G013082F00LogY ^ 2) = (q11EdgeS002G013082F00LogY * q11EdgeS002G013082F00LogY) := pow_two q11EdgeS002G013082F00LogY
  have hBridge8 : (q11EdgeS002G013082F00LogY ^ 2) = N3.frac (2989484201315381507721) (5079161126925909548037769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G013082F00LogH2 = N3.frac (10093675165670553722721606020825363219763726596302149763673014969277393315168) (50447157469024662320190778884490290925450544597392435189073174464557188629465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G013082F00LogH3 = N3.frac (283906626016222534612776312407671236395568925969255) (1986436587002196209036205300041813611776745288296797) := rfl
  have hInt19 : (5079161126925909548037769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1986436587002196209036205300041813611776745288296797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10089431493804932464038155776898058185090108919478487037814634892911437725893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2989484201315381507721 : Int) * (283906626016222534612776312407671236395568925969255 : Int) * (10089431493804932464038155776898058185090108919478487037814634892911437725893 : Int) = (848734373124251736690048785461006934723535364732545171676015273191117855 : Int) * 5079161126925909548037769 * 1986436587002196209036205300041813611776745288296797 := rfl
  have hBridge23 : ((q11EdgeS002G013082F00LogY ^ 2) * q11EdgeS002G013082F00LogH3) = N3.frac (848734373124251736690048785461006934723535364732545171676015273191117855) (10089431493804932464038155776898058185090108919478487037814634892911437725893) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10089431493804932464038155776898058185090108919478487037814634892911437725893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (50447157469024662320190778884490290925450544597392435189073174464557188629465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10089431493804932464038155776898058185090108919478487037814634892911437725893 + (848734373124251736690048785461006934723535364732545171676015273191117855 : Int) * 5) * (50447157469024662320190778884490290925450544597392435189073174464557188629465 : Int) = (10093675165670553722721606020825363219763726596302149763673014969277393315168 : Int) * 5 * 10089431493804932464038155776898058185090108919478487037814634892911437725893 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G013082F00LogY ^ 2) * q11EdgeS002G013082F00LogH3)) = N3.frac (10093675165670553722721606020825363219763726596302149763673014969277393315168) (50447157469024662320190778884490290925450544597392435189073174464557188629465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (50447157469024662320190778884490290925450544597392435189073174464557188629465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (50447157469024662320190778884490290925450544597392435189073174464557188629465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (10093675165670553722721606020825363219763726596302149763673014969277393315168 : Int) * 50447157469024662320190778884490290925450544597392435189073174464557188629465 = (10093675165670553722721606020825363219763726596302149763673014969277393315168 : Int) * 50447157469024662320190778884490290925450544597392435189073174464557188629465 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G013082F00LogY ^ 2) * q11EdgeS002G013082F00LogH3)) = q11EdgeS002G013082F00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G013082F00LogY ^ 2) 2 3 q11EdgeS002G013082F00LogH3 q11EdgeS002G013082F00LogH2 q11EdgeS002G013082F00LogH3_exact hBridge32
theorem q11EdgeS002G013082F00LogH1_exact : hsum (q11EdgeS002G013082F00LogY ^ 2) 1 5 = q11EdgeS002G013082F00LogH1 := by
  have hBridge1 : q11EdgeS002G013082F00LogY = N3.frac (54676175811) (2253699431363) := rfl
  have hInt2 : (2253699431363 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2253699431363 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5079161126925909548037769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (54676175811 : Int) * (54676175811 : Int) * (5079161126925909548037769 : Int) = (2989484201315381507721 : Int) * 2253699431363 * 2253699431363 := rfl
  have hBridge6 : (q11EdgeS002G013082F00LogY * q11EdgeS002G013082F00LogY) = N3.frac (2989484201315381507721) (5079161126925909548037769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G013082F00LogY ^ 2) = (q11EdgeS002G013082F00LogY * q11EdgeS002G013082F00LogY) := pow_two q11EdgeS002G013082F00LogY
  have hBridge8 : (q11EdgeS002G013082F00LogY ^ 2) = N3.frac (2989484201315381507721) (5079161126925909548037769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G013082F00LogH1 = N3.frac (256319765827903063373176336302793744124280486981434552996004232257656985703681270217375697320301499969) (768687723541740356291774270381858393444569815490397121063911222919683069048061718344001614267498790755) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G013082F00LogH2 = N3.frac (10093675165670553722721606020825363219763726596302149763673014969277393315168) (50447157469024662320190778884490290925450544597392435189073174464557188629465) := rfl
  have hInt19 : (5079161126925909548037769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (50447157469024662320190778884490290925450544597392435189073174464557188629465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (256229241180580118763924756793952797814856605163465707021303740973227689682687239448000538089166263585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2989484201315381507721 : Int) * (10093675165670553722721606020825363219763726596302149763673014969277393315168 : Int) * (256229241180580118763924756793952797814856605163465707021303740973227689682687239448000538089166263585 : Int) = (30174882440981536417193169613648769807960605989615324900163761476432006998010256458386410378412128 : Int) * 5079161126925909548037769 * 50447157469024662320190778884490290925450544597392435189073174464557188629465 := rfl
  have hBridge23 : ((q11EdgeS002G013082F00LogY ^ 2) * q11EdgeS002G013082F00LogH2) = N3.frac (30174882440981536417193169613648769807960605989615324900163761476432006998010256458386410378412128) (256229241180580118763924756793952797814856605163465707021303740973227689682687239448000538089166263585) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (256229241180580118763924756793952797814856605163465707021303740973227689682687239448000538089166263585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (768687723541740356291774270381858393444569815490397121063911222919683069048061718344001614267498790755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 256229241180580118763924756793952797814856605163465707021303740973227689682687239448000538089166263585 + (30174882440981536417193169613648769807960605989615324900163761476432006998010256458386410378412128 : Int) * 3) * (768687723541740356291774270381858393444569815490397121063911222919683069048061718344001614267498790755 : Int) = (256319765827903063373176336302793744124280486981434552996004232257656985703681270217375697320301499969 : Int) * 3 * 256229241180580118763924756793952797814856605163465707021303740973227689682687239448000538089166263585 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G013082F00LogY ^ 2) * q11EdgeS002G013082F00LogH2)) = N3.frac (256319765827903063373176336302793744124280486981434552996004232257656985703681270217375697320301499969) (768687723541740356291774270381858393444569815490397121063911222919683069048061718344001614267498790755) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (768687723541740356291774270381858393444569815490397121063911222919683069048061718344001614267498790755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (768687723541740356291774270381858393444569815490397121063911222919683069048061718344001614267498790755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (256319765827903063373176336302793744124280486981434552996004232257656985703681270217375697320301499969 : Int) * 768687723541740356291774270381858393444569815490397121063911222919683069048061718344001614267498790755 = (256319765827903063373176336302793744124280486981434552996004232257656985703681270217375697320301499969 : Int) * 768687723541740356291774270381858393444569815490397121063911222919683069048061718344001614267498790755 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G013082F00LogY ^ 2) * q11EdgeS002G013082F00LogH2)) = q11EdgeS002G013082F00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G013082F00LogY ^ 2) 1 4 q11EdgeS002G013082F00LogH2 q11EdgeS002G013082F00LogH1 q11EdgeS002G013082F00LogH2_exact hBridge32
theorem q11EdgeS002G013082F00LogH0_exact : hsum (q11EdgeS002G013082F00LogY ^ 2) 0 6 = q11EdgeS002G013082F00LogH0 := by
  have hBridge1 : q11EdgeS002G013082F00LogY = N3.frac (54676175811) (2253699431363) := rfl
  have hInt2 : (2253699431363 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2253699431363 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5079161126925909548037769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (54676175811 : Int) * (54676175811 : Int) * (5079161126925909548037769 : Int) = (2989484201315381507721 : Int) * 2253699431363 * 2253699431363 := rfl
  have hBridge6 : (q11EdgeS002G013082F00LogY * q11EdgeS002G013082F00LogY) = N3.frac (2989484201315381507721) (5079161126925909548037769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G013082F00LogY ^ 2) = (q11EdgeS002G013082F00LogY * q11EdgeS002G013082F00LogY) := pow_two q11EdgeS002G013082F00LogY
  have hBridge8 : (q11EdgeS002G013082F00LogY ^ 2) = N3.frac (2989484201315381507721) (5079161126925909548037769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G013082F00LogH0 = N3.frac (1301685022682935111052134278964991573853261901552755960409528051948247119517646371384787917278520831068058550484689770540928748) (1301429601386125986249761242249490663314850852508045964729099533011606197646814253068537073403866969824209647845925930189341865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G013082F00LogH1 = N3.frac (256319765827903063373176336302793744124280486981434552996004232257656985703681270217375697320301499969) (768687723541740356291774270381858393444569815490397121063911222919683069048061718344001614267498790755) := rfl
  have hInt19 : (5079161126925909548037769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (768687723541740356291774270381858393444569815490397121063911222919683069048061718344001614267498790755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1301429601386125986249761242249490663314850852508045964729099533011606197646814253068537073403866969824209647845925930189341865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2989484201315381507721 : Int) * (256319765827903063373176336302793744124280486981434552996004232257656985703681270217375697320301499969 : Int) * (1301429601386125986249761242249490663314850852508045964729099533011606197646814253068537073403866969824209647845925930189341865 : Int) = (255421296809124802373036715500910538411049044709995680428518936640921870832118316250843874653861243848902638763840351586883 : Int) * 5079161126925909548037769 * 768687723541740356291774270381858393444569815490397121063911222919683069048061718344001614267498790755 := rfl
  have hBridge23 : ((q11EdgeS002G013082F00LogY ^ 2) * q11EdgeS002G013082F00LogH1) = N3.frac (255421296809124802373036715500910538411049044709995680428518936640921870832118316250843874653861243848902638763840351586883) (1301429601386125986249761242249490663314850852508045964729099533011606197646814253068537073403866969824209647845925930189341865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1301429601386125986249761242249490663314850852508045964729099533011606197646814253068537073403866969824209647845925930189341865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1301429601386125986249761242249490663314850852508045964729099533011606197646814253068537073403866969824209647845925930189341865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1301429601386125986249761242249490663314850852508045964729099533011606197646814253068537073403866969824209647845925930189341865 + (255421296809124802373036715500910538411049044709995680428518936640921870832118316250843874653861243848902638763840351586883 : Int) * 1) * (1301429601386125986249761242249490663314850852508045964729099533011606197646814253068537073403866969824209647845925930189341865 : Int) = (1301685022682935111052134278964991573853261901552755960409528051948247119517646371384787917278520831068058550484689770540928748 : Int) * 1 * 1301429601386125986249761242249490663314850852508045964729099533011606197646814253068537073403866969824209647845925930189341865 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G013082F00LogY ^ 2) * q11EdgeS002G013082F00LogH1)) = N3.frac (1301685022682935111052134278964991573853261901552755960409528051948247119517646371384787917278520831068058550484689770540928748) (1301429601386125986249761242249490663314850852508045964729099533011606197646814253068537073403866969824209647845925930189341865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1301429601386125986249761242249490663314850852508045964729099533011606197646814253068537073403866969824209647845925930189341865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1301429601386125986249761242249490663314850852508045964729099533011606197646814253068537073403866969824209647845925930189341865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1301685022682935111052134278964991573853261901552755960409528051948247119517646371384787917278520831068058550484689770540928748 : Int) * 1301429601386125986249761242249490663314850852508045964729099533011606197646814253068537073403866969824209647845925930189341865 = (1301685022682935111052134278964991573853261901552755960409528051948247119517646371384787917278520831068058550484689770540928748 : Int) * 1301429601386125986249761242249490663314850852508045964729099533011606197646814253068537073403866969824209647845925930189341865 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G013082F00LogY ^ 2) * q11EdgeS002G013082F00LogH1)) = q11EdgeS002G013082F00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G013082F00LogY ^ 2) 0 5 q11EdgeS002G013082F00LogH1 q11EdgeS002G013082F00LogH0 q11EdgeS002G013082F00LogH1_exact hBridge32
theorem q11EdgeS002G013082F00LogP0_exact : (q11EdgeS002G013082F00LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G013082F00LogP0 := by
  have hBridge1 : q11EdgeS002G013082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G013082F00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G013082F00LogP1_exact : (q11EdgeS002G013082F00LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G013082F00LogP1 := by
  have hBridge1 : q11EdgeS002G013082F00LogP1 = N3.frac (2989484201315381507721) (5079161126925909548037769) := rfl
  have hBridge2 : q11EdgeS002G013082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G013082F00LogY = N3.frac (54676175811) (2253699431363) := rfl
  have hInt4 : (2253699431363 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2253699431363 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5079161126925909548037769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (54676175811 : Int) * (54676175811 : Int) * (5079161126925909548037769 : Int) = (2989484201315381507721 : Int) * 2253699431363 * 2253699431363 := rfl
  have hBridge8 : (q11EdgeS002G013082F00LogY * q11EdgeS002G013082F00LogY) = N3.frac (2989484201315381507721) (5079161126925909548037769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G013082F00LogY ^ 2) = (q11EdgeS002G013082F00LogY * q11EdgeS002G013082F00LogY) := pow_two q11EdgeS002G013082F00LogY
  have hBridge10 : (q11EdgeS002G013082F00LogY ^ 2) = N3.frac (2989484201315381507721) (5079161126925909548037769) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5079161126925909548037769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5079161126925909548037769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (2989484201315381507721 : Int) * (5079161126925909548037769 : Int) = (2989484201315381507721 : Int) * 1 * 5079161126925909548037769 := rfl
  have hBridge15 : (q11EdgeS002G013082F00LogP0 * (q11EdgeS002G013082F00LogY ^ 2)) = N3.frac (2989484201315381507721) (5079161126925909548037769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5079161126925909548037769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5079161126925909548037769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2989484201315381507721 : Int) * 5079161126925909548037769 = (2989484201315381507721 : Int) * 5079161126925909548037769 := rfl
  have hBridge19 : (q11EdgeS002G013082F00LogP0 * (q11EdgeS002G013082F00LogY ^ 2)) = q11EdgeS002G013082F00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G013082F00LogY ^ 2) 0 q11EdgeS002G013082F00LogP0 q11EdgeS002G013082F00LogP1 q11EdgeS002G013082F00LogP0_exact hBridge19
theorem q11EdgeS002G013082F00LogP2_exact : (q11EdgeS002G013082F00LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G013082F00LogP2 := by
  have hBridge1 : q11EdgeS002G013082F00LogP2 = N3.frac (8937015789914264470338443527254371182613841) (25797877753275275442028640260283293659438250497361) := rfl
  have hBridge2 : q11EdgeS002G013082F00LogP1 = N3.frac (2989484201315381507721) (5079161126925909548037769) := rfl
  have hBridge3 : q11EdgeS002G013082F00LogY = N3.frac (54676175811) (2253699431363) := rfl
  have hInt4 : (2253699431363 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2253699431363 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5079161126925909548037769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (54676175811 : Int) * (54676175811 : Int) * (5079161126925909548037769 : Int) = (2989484201315381507721 : Int) * 2253699431363 * 2253699431363 := rfl
  have hBridge8 : (q11EdgeS002G013082F00LogY * q11EdgeS002G013082F00LogY) = N3.frac (2989484201315381507721) (5079161126925909548037769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G013082F00LogY ^ 2) = (q11EdgeS002G013082F00LogY * q11EdgeS002G013082F00LogY) := pow_two q11EdgeS002G013082F00LogY
  have hBridge10 : (q11EdgeS002G013082F00LogY ^ 2) = N3.frac (2989484201315381507721) (5079161126925909548037769) := hBridge9.trans hBridge8
  have hInt11 : (5079161126925909548037769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5079161126925909548037769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (25797877753275275442028640260283293659438250497361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2989484201315381507721 : Int) * (2989484201315381507721 : Int) * (25797877753275275442028640260283293659438250497361 : Int) = (8937015789914264470338443527254371182613841 : Int) * 5079161126925909548037769 * 5079161126925909548037769 := rfl
  have hBridge15 : (q11EdgeS002G013082F00LogP1 * (q11EdgeS002G013082F00LogY ^ 2)) = N3.frac (8937015789914264470338443527254371182613841) (25797877753275275442028640260283293659438250497361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (25797877753275275442028640260283293659438250497361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (25797877753275275442028640260283293659438250497361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8937015789914264470338443527254371182613841 : Int) * 25797877753275275442028640260283293659438250497361 = (8937015789914264470338443527254371182613841 : Int) * 25797877753275275442028640260283293659438250497361 := rfl
  have hBridge19 : (q11EdgeS002G013082F00LogP1 * (q11EdgeS002G013082F00LogY ^ 2)) = q11EdgeS002G013082F00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G013082F00LogY ^ 2) 1 q11EdgeS002G013082F00LogP1 q11EdgeS002G013082F00LogP2 q11EdgeS002G013082F00LogP1_exact hBridge19
theorem q11EdgeS002G013082F00LogP3_exact : (q11EdgeS002G013082F00LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G013082F00LogP3 := by
  have hBridge1 : q11EdgeS002G013082F00LogP3 = N3.frac (26717067510854798292961954561637735361387660492486567996302966361) (131031577841622499532963062037637119286884531421798532958631621985862827609) := rfl
  have hBridge2 : q11EdgeS002G013082F00LogP2 = N3.frac (8937015789914264470338443527254371182613841) (25797877753275275442028640260283293659438250497361) := rfl
  have hBridge3 : q11EdgeS002G013082F00LogY = N3.frac (54676175811) (2253699431363) := rfl
  have hInt4 : (2253699431363 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2253699431363 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5079161126925909548037769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (54676175811 : Int) * (54676175811 : Int) * (5079161126925909548037769 : Int) = (2989484201315381507721 : Int) * 2253699431363 * 2253699431363 := rfl
  have hBridge8 : (q11EdgeS002G013082F00LogY * q11EdgeS002G013082F00LogY) = N3.frac (2989484201315381507721) (5079161126925909548037769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G013082F00LogY ^ 2) = (q11EdgeS002G013082F00LogY * q11EdgeS002G013082F00LogY) := pow_two q11EdgeS002G013082F00LogY
  have hBridge10 : (q11EdgeS002G013082F00LogY ^ 2) = N3.frac (2989484201315381507721) (5079161126925909548037769) := hBridge9.trans hBridge8
  have hInt11 : (25797877753275275442028640260283293659438250497361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5079161126925909548037769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (131031577841622499532963062037637119286884531421798532958631621985862827609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8937015789914264470338443527254371182613841 : Int) * (2989484201315381507721 : Int) * (131031577841622499532963062037637119286884531421798532958631621985862827609 : Int) = (26717067510854798292961954561637735361387660492486567996302966361 : Int) * 25797877753275275442028640260283293659438250497361 * 5079161126925909548037769 := rfl
  have hBridge15 : (q11EdgeS002G013082F00LogP2 * (q11EdgeS002G013082F00LogY ^ 2)) = N3.frac (26717067510854798292961954561637735361387660492486567996302966361) (131031577841622499532963062037637119286884531421798532958631621985862827609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (131031577841622499532963062037637119286884531421798532958631621985862827609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (131031577841622499532963062037637119286884531421798532958631621985862827609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (26717067510854798292961954561637735361387660492486567996302966361 : Int) * 131031577841622499532963062037637119286884531421798532958631621985862827609 = (26717067510854798292961954561637735361387660492486567996302966361 : Int) * 131031577841622499532963062037637119286884531421798532958631621985862827609 := rfl
  have hBridge19 : (q11EdgeS002G013082F00LogP2 * (q11EdgeS002G013082F00LogY ^ 2)) = q11EdgeS002G013082F00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G013082F00LogY ^ 2) 2 q11EdgeS002G013082F00LogP2 q11EdgeS002G013082F00LogP3 q11EdgeS002G013082F00LogP2_exact hBridge19
theorem q11EdgeS002G013082F00LogP4_exact : (q11EdgeS002G013082F00LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G013082F00LogP4 := by
  have hBridge1 : q11EdgeS002G013082F00LogP4 = N3.frac (79870251229176884535308663475237568840827839083922911402545223552658778045836924773281) (665530496572935373412791576088189085233393779645365472782607119410981012162823998566235163867964321) := rfl
  have hBridge2 : q11EdgeS002G013082F00LogP3 = N3.frac (26717067510854798292961954561637735361387660492486567996302966361) (131031577841622499532963062037637119286884531421798532958631621985862827609) := rfl
  have hBridge3 : q11EdgeS002G013082F00LogY = N3.frac (54676175811) (2253699431363) := rfl
  have hInt4 : (2253699431363 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2253699431363 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5079161126925909548037769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (54676175811 : Int) * (54676175811 : Int) * (5079161126925909548037769 : Int) = (2989484201315381507721 : Int) * 2253699431363 * 2253699431363 := rfl
  have hBridge8 : (q11EdgeS002G013082F00LogY * q11EdgeS002G013082F00LogY) = N3.frac (2989484201315381507721) (5079161126925909548037769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G013082F00LogY ^ 2) = (q11EdgeS002G013082F00LogY * q11EdgeS002G013082F00LogY) := pow_two q11EdgeS002G013082F00LogY
  have hBridge10 : (q11EdgeS002G013082F00LogY ^ 2) = N3.frac (2989484201315381507721) (5079161126925909548037769) := hBridge9.trans hBridge8
  have hInt11 : (131031577841622499532963062037637119286884531421798532958631621985862827609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5079161126925909548037769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (665530496572935373412791576088189085233393779645365472782607119410981012162823998566235163867964321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (26717067510854798292961954561637735361387660492486567996302966361 : Int) * (2989484201315381507721 : Int) * (665530496572935373412791576088189085233393779645365472782607119410981012162823998566235163867964321 : Int) = (79870251229176884535308663475237568840827839083922911402545223552658778045836924773281 : Int) * 131031577841622499532963062037637119286884531421798532958631621985862827609 * 5079161126925909548037769 := rfl
  have hBridge15 : (q11EdgeS002G013082F00LogP3 * (q11EdgeS002G013082F00LogY ^ 2)) = N3.frac (79870251229176884535308663475237568840827839083922911402545223552658778045836924773281) (665530496572935373412791576088189085233393779645365472782607119410981012162823998566235163867964321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (665530496572935373412791576088189085233393779645365472782607119410981012162823998566235163867964321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (665530496572935373412791576088189085233393779645365472782607119410981012162823998566235163867964321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (79870251229176884535308663475237568840827839083922911402545223552658778045836924773281 : Int) * 665530496572935373412791576088189085233393779645365472782607119410981012162823998566235163867964321 = (79870251229176884535308663475237568840827839083922911402545223552658778045836924773281 : Int) * 665530496572935373412791576088189085233393779645365472782607119410981012162823998566235163867964321 := rfl
  have hBridge19 : (q11EdgeS002G013082F00LogP3 * (q11EdgeS002G013082F00LogY ^ 2)) = q11EdgeS002G013082F00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G013082F00LogY ^ 2) 3 q11EdgeS002G013082F00LogP3 q11EdgeS002G013082F00LogP4 q11EdgeS002G013082F00LogP3_exact hBridge19
theorem q11EdgeS002G013082F00LogP5_exact : (q11EdgeS002G013082F00LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G013082F00LogP5 := by
  have hBridge1 : q11EdgeS002G013082F00LogP5 = N3.frac (238770854204714726807419335468195641518238536712040670891909676248157123872919665890490599815772417876002601) (3380336626976950613635743486362313411207404811709210297997661124705470643238478579398797593256797324218726358041366052439849) := rfl
  have hBridge2 : q11EdgeS002G013082F00LogP4 = N3.frac (79870251229176884535308663475237568840827839083922911402545223552658778045836924773281) (665530496572935373412791576088189085233393779645365472782607119410981012162823998566235163867964321) := rfl
  have hBridge3 : q11EdgeS002G013082F00LogY = N3.frac (54676175811) (2253699431363) := rfl
  have hInt4 : (2253699431363 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2253699431363 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5079161126925909548037769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (54676175811 : Int) * (54676175811 : Int) * (5079161126925909548037769 : Int) = (2989484201315381507721 : Int) * 2253699431363 * 2253699431363 := rfl
  have hBridge8 : (q11EdgeS002G013082F00LogY * q11EdgeS002G013082F00LogY) = N3.frac (2989484201315381507721) (5079161126925909548037769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G013082F00LogY ^ 2) = (q11EdgeS002G013082F00LogY * q11EdgeS002G013082F00LogY) := pow_two q11EdgeS002G013082F00LogY
  have hBridge10 : (q11EdgeS002G013082F00LogY ^ 2) = N3.frac (2989484201315381507721) (5079161126925909548037769) := hBridge9.trans hBridge8
  have hInt11 : (665530496572935373412791576088189085233393779645365472782607119410981012162823998566235163867964321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5079161126925909548037769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3380336626976950613635743486362313411207404811709210297997661124705470643238478579398797593256797324218726358041366052439849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (79870251229176884535308663475237568840827839083922911402545223552658778045836924773281 : Int) * (2989484201315381507721 : Int) * (3380336626976950613635743486362313411207404811709210297997661124705470643238478579398797593256797324218726358041366052439849 : Int) = (238770854204714726807419335468195641518238536712040670891909676248157123872919665890490599815772417876002601 : Int) * 665530496572935373412791576088189085233393779645365472782607119410981012162823998566235163867964321 * 5079161126925909548037769 := rfl
  have hBridge15 : (q11EdgeS002G013082F00LogP4 * (q11EdgeS002G013082F00LogY ^ 2)) = N3.frac (238770854204714726807419335468195641518238536712040670891909676248157123872919665890490599815772417876002601) (3380336626976950613635743486362313411207404811709210297997661124705470643238478579398797593256797324218726358041366052439849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3380336626976950613635743486362313411207404811709210297997661124705470643238478579398797593256797324218726358041366052439849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3380336626976950613635743486362313411207404811709210297997661124705470643238478579398797593256797324218726358041366052439849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (238770854204714726807419335468195641518238536712040670891909676248157123872919665890490599815772417876002601 : Int) * 3380336626976950613635743486362313411207404811709210297997661124705470643238478579398797593256797324218726358041366052439849 = (238770854204714726807419335468195641518238536712040670891909676248157123872919665890490599815772417876002601 : Int) * 3380336626976950613635743486362313411207404811709210297997661124705470643238478579398797593256797324218726358041366052439849 := rfl
  have hBridge19 : (q11EdgeS002G013082F00LogP4 * (q11EdgeS002G013082F00LogY ^ 2)) = q11EdgeS002G013082F00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G013082F00LogY ^ 2) 4 q11EdgeS002G013082F00LogP4 q11EdgeS002G013082F00LogP5 q11EdgeS002G013082F00LogP4_exact hBridge19
theorem q11EdgeS002G013082F00LogP6_exact : (q11EdgeS002G013082F00LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G013082F00LogP6 := by
  have hBridge1 : q11EdgeS002G013082F00LogP6 = N3.frac (713801696379573007501725275891306335124881191715426967329172752663453508699786049196568611319119655298155702710346153727897582321) (17169274391665176413300258723193259765461185413520575100439188510314869571449382767293287065195581593213775483689950306936742976843963239212852656881) := rfl
  have hBridge2 : q11EdgeS002G013082F00LogP5 = N3.frac (238770854204714726807419335468195641518238536712040670891909676248157123872919665890490599815772417876002601) (3380336626976950613635743486362313411207404811709210297997661124705470643238478579398797593256797324218726358041366052439849) := rfl
  have hBridge3 : q11EdgeS002G013082F00LogY = N3.frac (54676175811) (2253699431363) := rfl
  have hInt4 : (2253699431363 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2253699431363 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5079161126925909548037769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (54676175811 : Int) * (54676175811 : Int) * (5079161126925909548037769 : Int) = (2989484201315381507721 : Int) * 2253699431363 * 2253699431363 := rfl
  have hBridge8 : (q11EdgeS002G013082F00LogY * q11EdgeS002G013082F00LogY) = N3.frac (2989484201315381507721) (5079161126925909548037769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G013082F00LogY ^ 2) = (q11EdgeS002G013082F00LogY * q11EdgeS002G013082F00LogY) := pow_two q11EdgeS002G013082F00LogY
  have hBridge10 : (q11EdgeS002G013082F00LogY ^ 2) = N3.frac (2989484201315381507721) (5079161126925909548037769) := hBridge9.trans hBridge8
  have hInt11 : (3380336626976950613635743486362313411207404811709210297997661124705470643238478579398797593256797324218726358041366052439849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5079161126925909548037769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (17169274391665176413300258723193259765461185413520575100439188510314869571449382767293287065195581593213775483689950306936742976843963239212852656881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (238770854204714726807419335468195641518238536712040670891909676248157123872919665890490599815772417876002601 : Int) * (2989484201315381507721 : Int) * (17169274391665176413300258723193259765461185413520575100439188510314869571449382767293287065195581593213775483689950306936742976843963239212852656881 : Int) = (713801696379573007501725275891306335124881191715426967329172752663453508699786049196568611319119655298155702710346153727897582321 : Int) * 3380336626976950613635743486362313411207404811709210297997661124705470643238478579398797593256797324218726358041366052439849 * 5079161126925909548037769 := rfl
  have hBridge15 : (q11EdgeS002G013082F00LogP5 * (q11EdgeS002G013082F00LogY ^ 2)) = N3.frac (713801696379573007501725275891306335124881191715426967329172752663453508699786049196568611319119655298155702710346153727897582321) (17169274391665176413300258723193259765461185413520575100439188510314869571449382767293287065195581593213775483689950306936742976843963239212852656881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (17169274391665176413300258723193259765461185413520575100439188510314869571449382767293287065195581593213775483689950306936742976843963239212852656881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (17169274391665176413300258723193259765461185413520575100439188510314869571449382767293287065195581593213775483689950306936742976843963239212852656881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (713801696379573007501725275891306335124881191715426967329172752663453508699786049196568611319119655298155702710346153727897582321 : Int) * 17169274391665176413300258723193259765461185413520575100439188510314869571449382767293287065195581593213775483689950306936742976843963239212852656881 = (713801696379573007501725275891306335124881191715426967329172752663453508699786049196568611319119655298155702710346153727897582321 : Int) * 17169274391665176413300258723193259765461185413520575100439188510314869571449382767293287065195581593213775483689950306936742976843963239212852656881 := rfl
  have hBridge19 : (q11EdgeS002G013082F00LogP5 * (q11EdgeS002G013082F00LogY ^ 2)) = q11EdgeS002G013082F00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G013082F00LogY ^ 2) 5 q11EdgeS002G013082F00LogP5 q11EdgeS002G013082F00LogP6 q11EdgeS002G013082F00LogP5_exact hBridge19
def q11EdgeS002G013082F00LogPositive : QI := ⟨((2339730322031 : Rat) / 1099511627776), ((2339730322033 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G013082F00LogPositive_exact : logPos q11EdgeS002G013082F00LogArgument q11EdgeS002G013082F00LogK = q11EdgeS002G013082F00LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G013082F00LogArgument q11EdgeS002G013082F00LogK q11EdgeS002G013082F00LogDown q11EdgeS002G013082F00LogUp q11EdgeS002G013082F00LogY q11EdgeS002G013082F00LogH0 q11EdgeS002G013082F00LogP6 q11EdgeS002G013082F00LogPositive
    q11EdgeS002G013082F00LogDown_exact q11EdgeS002G013082F00LogUp_exact q11EdgeS002G013082F00LogY_exact q11EdgeS002G013082F00LogH0_exact q11EdgeS002G013082F00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G013082F00LogDown = N3.frac (1154187803587) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G013082F00LogUp = N3.frac (288546950897) (274877906944) := rfl
  have hBridge6 : q11EdgeS002G013082F00LogY = N3.frac (54676175811) (2253699431363) := rfl
  have hBridge7 : q11EdgeS002G013082F00LogH0 = N3.frac (1301685022682935111052134278964991573853261901552755960409528051948247119517646371384787917278520831068058550484689770540928748) (1301429601386125986249761242249490663314850852508045964729099533011606197646814253068537073403866969824209647845925930189341865) := rfl
  have hBridge8 : q11EdgeS002G013082F00LogP6 = N3.frac (713801696379573007501725275891306335124881191715426967329172752663453508699786049196568611319119655298155702710346153727897582321) (17169274391665176413300258723193259765461185413520575100439188510314869571449382767293287065195581593213775483689950306936742976843963239212852656881) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1154187803587 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1154187803586 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G013082F00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2253699431363 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2253699431362 rfl
  have hInt15 : (0 : Int) * 2253699431363 ≤ (54676175811 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 54676175811 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS002G013082F00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2253699431363 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1301429601386125986249761242249490663314850852508045964729099533011606197646814253068537073403866969824209647845925930189341865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2933031152602887891808564468552193598889057050930538973092238371887285734515911870849045580196579180738119163421261746703936596073709911995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (54676175811 : Int) * (1301685022682935111052134278964991573853261901552755960409528051948247119517646371384787917278520831068058550484689770540928748 : Int) * (2933031152602887891808564468552193598889057050930538973092238371887285734515911870849045580196579180738119163421261746703936596073709911995 : Int) = (71171159150757683041391303023469598406134538445126658782929511327858700580021162518760863696068929613503000212742717157889068796872114628 : Int) * 2253699431363 * 1301429601386125986249761242249490663314850852508045964729099533011606197646814253068537073403866969824209647845925930189341865 := rfl
  have hBridge21 : (q11EdgeS002G013082F00LogY * q11EdgeS002G013082F00LogH0) = N3.frac (71171159150757683041391303023469598406134538445126658782929511327858700580021162518760863696068929613503000212742717157889068796872114628) (2933031152602887891808564468552193598889057050930538973092238371887285734515911870849045580196579180738119163421261746703936596073709911995) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (2933031152602887891808564468552193598889057050930538973092238371887285734515911870849045580196579180738119163421261746703936596073709911995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2933031152602887891808564468552193598889057050930538973092238371887285734515911870849045580196579180738119163421261746703936596073709911995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (71171159150757683041391303023469598406134538445126658782929511327858700580021162518760863696068929613503000212742717157889068796872114628 : Int) * (2933031152602887891808564468552193598889057050930538973092238371887285734515911870849045580196579180738119163421261746703936596073709911995 : Int) = (142342318301515366082782606046939196812269076890253317565859022655717401160042325037521727392137859227006000425485434315778137593744229256 : Int) * 1 * 2933031152602887891808564468552193598889057050930538973092238371887285734515911870849045580196579180738119163421261746703936596073709911995 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS002G013082F00LogY * q11EdgeS002G013082F00LogH0)) = N3.frac (142342318301515366082782606046939196812269076890253317565859022655717401160042325037521727392137859227006000425485434315778137593744229256) (2933031152602887891808564468552193598889057050930538973092238371887285734515911870849045580196579180738119163421261746703936596073709911995) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2253699431363 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (17169274391665176413300258723193259765461185413520575100439188510314869571449382767293287065195581593213775483689950306936742976843963239212852656881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (38694383933411125829343872954641429952974220313899230115760535757257784613258985442386212413478405345005955387290391287741064961324523828593281576533813449158803 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (54676175811 : Int) * (713801696379573007501725275891306335124881191715426967329172752663453508699786049196568611319119655298155702710346153727897582321 : Int) * (38694383933411125829343872954641429952974220313899230115760535757257784613258985442386212413478405345005955387290391287741064961324523828593281576533813449158803 : Int) = (39027947045439575947274353070455544905746088678719881546620402533817802556094320043956680690408310898827678825443135509894161266384841437331 : Int) * 2253699431363 * 17169274391665176413300258723193259765461185413520575100439188510314869571449382767293287065195581593213775483689950306936742976843963239212852656881 := rfl
  have hBridge31 : (q11EdgeS002G013082F00LogY * q11EdgeS002G013082F00LogP6) = N3.frac (39027947045439575947274353070455544905746088678719881546620402533817802556094320043956680690408310898827678825443135509894161266384841437331) (38694383933411125829343872954641429952974220313899230115760535757257784613258985442386212413478405345005955387290391287741064961324523828593281576533813449158803) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2253699431363 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2253699431363 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5079161126925909548037769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (54676175811 : Int) * (54676175811 : Int) * (5079161126925909548037769 : Int) = (2989484201315381507721 : Int) * 2253699431363 * 2253699431363 := rfl
  have hBridge36 : (q11EdgeS002G013082F00LogY * q11EdgeS002G013082F00LogY) = N3.frac (2989484201315381507721) (5079161126925909548037769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS002G013082F00LogY ^ 2) = (q11EdgeS002G013082F00LogY * q11EdgeS002G013082F00LogY) := pow_two q11EdgeS002G013082F00LogY
  have hBridge38 : (q11EdgeS002G013082F00LogY ^ 2) = N3.frac (2989484201315381507721) (5079161126925909548037769) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5079161126925909548037769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5079161126925909548037769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5079161126925909548037769 - (2989484201315381507721 : Int) * 1) * (5079161126925909548037769 : Int) = (5076171642724594166530048 : Int) * 1 * 5079161126925909548037769 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS002G013082F00LogY ^ 2)) = N3.frac (5076171642724594166530048) (5079161126925909548037769) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (38694383933411125829343872954641429952974220313899230115760535757257784613258985442386212413478405345005955387290391287741064961324523828593281576533813449158803 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5079161126925909548037769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (38671609257326263031508453572791757058700545542177817091002602068956849588730578841357034394169781745633128428539505713500351602880856961218627373697735617150976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5076171642724594166530048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (39027947045439575947274353070455544905746088678719881546620402533817802556094320043956680690408310898827678825443135509894161266384841437331 : Int) * 5079161126925909548037769 * (38671609257326263031508453572791757058700545542177817091002602068956849588730578841357034394169781745633128428539505713500351602880856961218627373697735617150976 : Int) = (39027947045439575947274353070455544905746088678719881546620402533817802556094320043956680690408310898827678825443135509894161266384841437331 : Int) * 38694383933411125829343872954641429952974220313899230115760535757257784613258985442386212413478405345005955387290391287741064961324523828593281576533813449158803 * (5076171642724594166530048 : Int) := rfl
  have hBridge49 : ((q11EdgeS002G013082F00LogY * q11EdgeS002G013082F00LogP6) / ((1 : Rat) - (q11EdgeS002G013082F00LogY ^ 2))) = N3.frac (39027947045439575947274353070455544905746088678719881546620402533817802556094320043956680690408310898827678825443135509894161266384841437331) (38671609257326263031508453572791757058700545542177817091002602068956849588730578841357034394169781745633128428539505713500351602880856961218627373697735617150976) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (38671609257326263031508453572791757058700545542177817091002602068956849588730578841357034394169781745633128428539505713500351602880856961218627373697735617150976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (19335804628663131515754226786395878529350272771088908545501301034478424794365289420678517197084890872816564214269752856750175801440428480609313686848867808575488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (39027947045439575947274353070455544905746088678719881546620402533817802556094320043956680690408310898827678825443135509894161266384841437331 : Int) * (19335804628663131515754226786395878529350272771088908545501301034478424794365289420678517197084890872816564214269752856750175801440428480609313686848867808575488 : Int) = (39027947045439575947274353070455544905746088678719881546620402533817802556094320043956680690408310898827678825443135509894161266384841437331 : Int) * 1 * 38671609257326263031508453572791757058700545542177817091002602068956849588730578841357034394169781745633128428539505713500351602880856961218627373697735617150976 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS002G013082F00LogY * q11EdgeS002G013082F00LogP6) / ((1 : Rat) - (q11EdgeS002G013082F00LogY ^ 2)))) = N3.frac (39027947045439575947274353070455544905746088678719881546620402533817802556094320043956680690408310898827678825443135509894161266384841437331) (19335804628663131515754226786395878529350272771088908545501301034478424794365289420678517197084890872816564214269752856750175801440428480609313686848867808575488) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge60 : (q11EdgeS002G013082F00LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS002G013082F00LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS002G013082F00LogK : Rat) = N3.frac (3) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (3 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS002G013082F00LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((288546950897 : Int) * 1099511627776 - (1154187803587 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS002G013082F00LogUp - q11EdgeS002G013082F00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1154187803587 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1154187803587 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1154187803587 : Int) = (1 : Int) * 1099511627776 * (1154187803587 : Int) := rfl
  have hBridge76 : ((q11EdgeS002G013082F00LogUp - q11EdgeS002G013082F00LogDown) / q11EdgeS002G013082F00LogDown) = N3.frac (1) (1154187803587) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (2933031152602887891808564468552193598889057050930538973092238371887285734515911870849045580196579180738119163421261746703936596073709911995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (19335804628663131515754226786395878529350272771088908545501301034478424794365289420678517197084890872816564214269752856750175801440428480609313686848867808575488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1063469254576472233366482473251773319114265002409889970002571556896313363690090918137318445839668998004911031784836407121259669079223566433512252776687729471651840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((142342318301515366082782606046939196812269076890253317565859022655717401160042325037521727392137859227006000425485434315778137593744229256 : Int) * 19335804628663131515754226786395878529350272771088908545501301034478424794365289420678517197084890872816564214269752856750175801440428480609313686848867808575488 - (39027947045439575947274353070455544905746088678719881546620402533817802556094320043956680690408310898827678825443135509894161266384841437331 : Int) * 2933031152602887891808564468552193598889057050930538973092238371887285734515911870849045580196579180738119163421261746703936596073709911995) * (1063469254576472233366482473251773319114265002409889970002571556896313363690090918137318445839668998004911031784836407121259669079223566433512252776687729471651840 : Int) = (51611002837273594314161392456811583173330789489745333212545866123576117943399295899288619190283876956924504244031457280611834461290293039058383647659766701281387 : Int) * 2933031152602887891808564468552193598889057050930538973092238371887285734515911870849045580196579180738119163421261746703936596073709911995 * 19335804628663131515754226786395878529350272771088908545501301034478424794365289420678517197084890872816564214269752856750175801440428480609313686848867808575488 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS002G013082F00LogY * q11EdgeS002G013082F00LogH0)) - ((2 : Rat) * ((q11EdgeS002G013082F00LogY * q11EdgeS002G013082F00LogP6) / ((1 : Rat) - (q11EdgeS002G013082F00LogY ^ 2))))) = N3.frac (51611002837273594314161392456811583173330789489745333212545866123576117943399295899288619190283876956924504244031457280611834461290293039058383647659766701281387) (1063469254576472233366482473251773319114265002409889970002571556896313363690090918137318445839668998004911031784836407121259669079223566433512252776687729471651840) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS002G013082F00LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (1063469254576472233366482473251773319114265002409889970002571556896313363690090918137318445839668998004911031784836407121259669079223566433512252776687729471651840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (101420331437728141152046439480950672065187931290616032600648074807769142502793399633151859840361499596110442331775322639585463436052662509299493100804112384000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((51611002837273594314161392456811583173330789489745333212545866123576117943399295899288619190283876956924504244031457280611834461290293039058383647659766701281387 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 1063469254576472233366482473251773319114265002409889970002571556896313363690090918137318445839668998004911031784836407121259669079223566433512252776687729471651840) * (101420331437728141152046439480950672065187931290616032600648074807769142502793399633151859840361499596110442331775322639585463436052662509299493100804112384000000000000000000000 : Int) = (215819659147537128969275126936016090557939944650193904411703809556797784366004071932305150588733573399503580868134252022539314149284583182521821246021117743513666130409950107259 : Int) * 1063469254576472233366482473251773319114265002409889970002571556896313363690090918137318445839668998004911031784836407121259669079223566433512252776687729471651840 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS002G013082F00LogY * q11EdgeS002G013082F00LogH0)) - ((2 : Rat) * ((q11EdgeS002G013082F00LogY * q11EdgeS002G013082F00LogP6) / ((1 : Rat) - (q11EdgeS002G013082F00LogY ^ 2))))) + ((q11EdgeS002G013082F00LogK : Rat) * L2.lo)) = N3.frac (215819659147537128969275126936016090557939944650193904411703809556797784366004071932305150588733573399503580868134252022539314149284583182521821246021117743513666130409950107259) (101420331437728141152046439480950672065187931290616032600648074807769142502793399633151859840361499596110442331775322639585463436052662509299493100804112384000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (2933031152602887891808564468552193598889057050930538973092238371887285734515911870849045580196579180738119163421261746703936596073709911995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (19335804628663131515754226786395878529350272771088908545501301034478424794365289420678517197084890872816564214269752856750175801440428480609313686848867808575488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (151924179225210319052354639035967617016323571772841424286081650985187623384298702591045492262809856857844433112119486731608524154174795204787464682383961353093120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((142342318301515366082782606046939196812269076890253317565859022655717401160042325037521727392137859227006000425485434315778137593744229256 : Int) * 19335804628663131515754226786395878529350272771088908545501301034478424794365289420678517197084890872816564214269752856750175801440428480609313686848867808575488 + (39027947045439575947274353070455544905746088678719881546620402533817802556094320043956680690408310898827678825443135509894161266384841437331 : Int) * 2933031152602887891808564468552193598889057050930538973092238371887285734515911870849045580196579180738119163421261746703936596073709911995) * (151924179225210319052354639035967617016323571772841424286081650985187623384298702591045492262809856857844433112119486731608524154174795204787464682383961353093120 : Int) = (7373000405324799188350638090258562361075852618213634736025419411176472130503934311144082495922036023108534159996624497068982733155576849306677340994585608483971 : Int) * 2933031152602887891808564468552193598889057050930538973092238371887285734515911870849045580196579180738119163421261746703936596073709911995 * 19335804628663131515754226786395878529350272771088908545501301034478424794365289420678517197084890872816564214269752856750175801440428480609313686848867808575488 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS002G013082F00LogY * q11EdgeS002G013082F00LogH0)) + ((2 : Rat) * ((q11EdgeS002G013082F00LogY * q11EdgeS002G013082F00LogP6) / ((1 : Rat) - (q11EdgeS002G013082F00LogY ^ 2))))) = N3.frac (7373000405324799188350638090258562361075852618213634736025419411176472130503934311144082495922036023108534159996624497068982733155576849306677340994585608483971) (151924179225210319052354639035967617016323571772841424286081650985187623384298702591045492262809856857844433112119486731608524154174795204787464682383961353093120) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (151924179225210319052354639035967617016323571772841424286081650985187623384298702591045492262809856857844433112119486731608524154174795204787464682383961353093120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1154187803587 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1063469254576472233366482473251773319114265002409889970002571556896313363690090918137318445839668998004911031784836407121259669079223566433512252776687729471651840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((7373000405324799188350638090258562361075852618213634736025419411176472130503934311144082495922036023108534159996624497068982733155576849306677340994585608483971 : Int) * 1154187803587 + (1 : Int) * 151924179225210319052354639035967617016323571772841424286081650985187623384298702591045492262809856857844433112119486731608524154174795204787464682383961353093120) * (1063469254576472233366482473251773319114265002409889970002571556896313363690090918137318445839668998004911031784836407121259669079223566433512252776687729471651840 : Int) = (51611002838194994849001929124735901011929727969189727364550040747324920478231882342338867199594308044347727441427869167067442235039382610717056071481198732980117 : Int) * 151924179225210319052354639035967617016323571772841424286081650985187623384298702591045492262809856857844433112119486731608524154174795204787464682383961353093120 * 1154187803587 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS002G013082F00LogY * q11EdgeS002G013082F00LogH0)) + ((2 : Rat) * ((q11EdgeS002G013082F00LogY * q11EdgeS002G013082F00LogP6) / ((1 : Rat) - (q11EdgeS002G013082F00LogY ^ 2))))) + ((q11EdgeS002G013082F00LogUp - q11EdgeS002G013082F00LogDown) / q11EdgeS002G013082F00LogDown)) = N3.frac (51611002838194994849001929124735901011929727969189727364550040747324920478231882342338867199594308044347727441427869167067442235039382610717056071481198732980117) (1063469254576472233366482473251773319114265002409889970002571556896313363690090918137318445839668998004911031784836407121259669079223566433512252776687729471651840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS002G013082F00LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (1063469254576472233366482473251773319114265002409889970002571556896313363690090918137318445839668998004911031784836407121259669079223566433512252776687729471651840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (101420331437728141152046439480950672065187931290616032600648074807769142502793399633151859840361499596110442331775322639585463436052662509299493100804112384000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((51611002838194994849001929124735901011929727969189727364550040747324920478231882342338867199594308044347727441427869167067442235039382610717056071481198732980117 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 1063469254576472233366482473251773319114265002409889970002571556896313363690090918137318445839668998004911031784836407121259669079223566433512252776687729471651840) * (101420331437728141152046439480950672065187931290616032600648074807769142502793399633151859840361499596110442331775322639585463436052662509299493100804112384000000000000000000000 : Int) = (215819659147625000572099428124642736078979753486100859568921499989439621719218364564764713662881818623677620569111140572388856849966612791536566141103505928156387951081991350661 : Int) * 1063469254576472233366482473251773319114265002409889970002571556896313363690090918137318445839668998004911031784836407121259669079223566433512252776687729471651840 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS002G013082F00LogY * q11EdgeS002G013082F00LogH0)) + ((2 : Rat) * ((q11EdgeS002G013082F00LogY * q11EdgeS002G013082F00LogP6) / ((1 : Rat) - (q11EdgeS002G013082F00LogY ^ 2))))) + ((q11EdgeS002G013082F00LogUp - q11EdgeS002G013082F00LogDown) / q11EdgeS002G013082F00LogDown)) + ((q11EdgeS002G013082F00LogK : Rat) * L2.hi)) = N3.frac (215819659147625000572099428124642736078979753486100859568921499989439621719218364564764713662881818623677620569111140572388856849966612791536566141103505928156387951081991350661) (101420331437728141152046439480950672065187931290616032600648074807769142502793399633151859840361499596110442331775322639585463436052662509299493100804112384000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (101420331437728141152046439480950672065187931290616032600648074807769142502793399633151859840361499596110442331775322639585463436052662509299493100804112384000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (2339730322031 : Int) * 101420331437728141152046439480950672065187931290616032600648074807769142502793399633151859840361499596110442331775322639585463436052662509299493100804112384000000000000000000000 ≤ (215819659147537128969275126936016090557939944650193904411703809556797784366004071932305150588733573399503580868134252022539314149284583182521821246021117743513666130409950107259 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 83620293696700726776406688780338280458291348659488822093162805569851046197351515951668313407794478696612465946200227652648892517978665883311120176231980844443336619288883625984 rfl
  have hInt114 : (215819659147537128969275126936016090557939944650193904411703809556797784366004071932305150588733573399503580868134252022539314149284583182521821246021117743513666130409950107259 : Int) * 1099511627776 < ((2339730322031 : Int)+1) * 101420331437728141152046439480950672065187931290616032600648074807769142502793399633151859840361499596110442331775322639585463436052662509299493100804112384000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17800037741027414375639750700612391606896582631127210507485269237918096305441883681483546432567020899497976385575094986936570918073996625988372924572131539556663380711116374015 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS002G013082F00LogY * q11EdgeS002G013082F00LogH0)) - ((2 : Rat) * ((q11EdgeS002G013082F00LogY * q11EdgeS002G013082F00LogP6) / ((1 : Rat) - (q11EdgeS002G013082F00LogY ^ 2))))) + ((q11EdgeS002G013082F00LogK : Rat) * L2.lo))) = N3.frac (2339730322031) 1099511627776 := root129_rdn_cert (2339730322031 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (101420331437728141152046439480950672065187931290616032600648074807769142502793399633151859840361499596110442331775322639585463436052662509299493100804112384000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((2339730322033 : Int)-1) * 101420331437728141152046439480950672065187931290616032600648074807769142502793399633151859840361499596110442331775322639585463436052662509299493100804112384000000000000000000000 < (215819659147625000572099428124642736078979753486100859568921499989439621719218364564764713662881818623677620569111140572388856849966612791536566141103505928156387951081991350661 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 78815811315606144460934884064407477657027359561133592269803002994168261758576406472996144733049395843249050415231719729180949881157006551434597601456582498713770404828923559935 rfl
  have hInt118 : (215819659147625000572099428124642736078979753486100859568921499989439621719218364564764713662881818623677620569111140572388856849966612791536566141103505928156387951081991350661 : Int) * 1099511627776 ≤ (2339730322033 : Int) * 101420331437728141152046439480950672065187931290616032600648074807769142502793399633151859840361499596110442331775322639585463436052662509299493100804112384000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 22604520122121996691111555416543194408160571729482440330845071813600880744216993160155715107312103752861391916543602910404513554895655957864895499347529885286229595171076440064 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS002G013082F00LogY * q11EdgeS002G013082F00LogH0)) + ((2 : Rat) * ((q11EdgeS002G013082F00LogY * q11EdgeS002G013082F00LogP6) / ((1 : Rat) - (q11EdgeS002G013082F00LogY ^ 2))))) + ((q11EdgeS002G013082F00LogUp - q11EdgeS002G013082F00LogDown) / q11EdgeS002G013082F00LogDown)) + ((q11EdgeS002G013082F00LogK : Rat) * L2.hi))) = N3.frac (2339730322033) 1099511627776 := root129_rup_cert (2339730322033 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS002G013082F00LogPositive.lo = N3.frac (2339730322031) (1099511627776) := rfl
  have hBridge121 : q11EdgeS002G013082F00LogPositive.hi = N3.frac (2339730322033) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (2339730322031 : Int) * 1099511627776 = (2339730322031 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS002G013082F00LogY * q11EdgeS002G013082F00LogH0)) - ((2 : Rat) * ((q11EdgeS002G013082F00LogY * q11EdgeS002G013082F00LogP6) / ((1 : Rat) - (q11EdgeS002G013082F00LogY ^ 2))))) + ((q11EdgeS002G013082F00LogK : Rat) * L2.lo))) = q11EdgeS002G013082F00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (2339730322033 : Int) * 1099511627776 = (2339730322033 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS002G013082F00LogY * q11EdgeS002G013082F00LogH0)) + ((2 : Rat) * ((q11EdgeS002G013082F00LogY * q11EdgeS002G013082F00LogP6) / ((1 : Rat) - (q11EdgeS002G013082F00LogY ^ 2))))) + ((q11EdgeS002G013082F00LogUp - q11EdgeS002G013082F00LogDown) / q11EdgeS002G013082F00LogDown)) + ((q11EdgeS002G013082F00LogK : Rat) * L2.hi))) = q11EdgeS002G013082F00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS002G013082F00LogValue : QI := ⟨((2339730322031 : Rat) / 1099511627776), ((2339730322033 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G013082F00LogValue_exact : logI q11EdgeS002G013082F00LogArgument = q11EdgeS002G013082F00LogValue := by
  refine q11LogI082_exact q11EdgeS002G013082F00LogArgument q11EdgeS002G013082F00LogK q11EdgeS002G013082F00LogPositive q11EdgeS002G013082F00LogValue q11EdgeS002G013082F00LogK_exact q11EdgeS002G013082F00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G013082F00LogArgument = N3.frac (51786618108600772353105947496253774500601) (6166672853910678022690587926040025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6166672853910678022690587926040025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6166672853910678022690587926040024999999 rfl
  have hInt7 : (0 : Int) * 6166672853910678022690587926040025000000 < (51786618108600772353105947496253774500601 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 51786618108600772353105947496253774500600 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G013082F00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G013082F00LogPositive.lo = N3.frac (2339730322031) (1099511627776) := rfl
  have hBridge10 : q11EdgeS002G013082F00LogPositive.hi = N3.frac (2339730322033) (1099511627776) := rfl
  have hBridge11 : q11EdgeS002G013082F00LogValue.lo = N3.frac (2339730322031) (1099511627776) := rfl
  have hBridge12 : q11EdgeS002G013082F00LogValue.hi = N3.frac (2339730322033) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2339730322031 : Int) * 1099511627776 = (2339730322031 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS002G013082F00LogPositive.lo = q11EdgeS002G013082F00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2339730322033 : Int) * 1099511627776 = (2339730322033 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS002G013082F00LogPositive.hi = q11EdgeS002G013082F00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G013082F00AtanMagnitude : Rat := ((227203527463653200949 : Rat) / 12852051068750000000)
def q11EdgeS002G013082F00AtanReduced : Rat := ((12852051068750000000 : Rat) / 227203527463653200949)
def q11EdgeS002G013082F00AtanRatio : Rat := ((12852051068750000000 : Rat) / 227203527463653200949)
def q11EdgeS002G013082F00AtanDown : Rat := ((15548811839 : Rat) / 274877906944)
def q11EdgeS002G013082F00AtanUp : Rat := ((62195247357 : Rat) / 1099511627776)
def q11EdgeS002G013082F00AtanIndex : Nat := 0
theorem q11EdgeS002G013082F00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G013082F00AtanArgument = q11EdgeS002G013082F00AtanMagnitude := by
  have hBridge1 : q11EdgeS002G013082F00AtanArgument = N3.frac (227203527463653200949) (12852051068750000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (12852051068750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12852051068749999999 rfl
  have hInt5 : (0 : Int) * 12852051068750000000 ≤ (227203527463653200949 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 227203527463653200949 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G013082F00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G013082F00AtanMagnitude = N3.frac (227203527463653200949) (12852051068750000000) := rfl
  have hInt8 : (12852051068750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (12852051068750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (227203527463653200949 : Int) * 12852051068750000000 = (227203527463653200949 : Int) * 12852051068750000000 := rfl
  have hBridge11 : q11EdgeS002G013082F00AtanArgument = q11EdgeS002G013082F00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G013082F00AtanReduced_exact : q11AtanPArg082 q11EdgeS002G013082F00AtanMagnitude = q11EdgeS002G013082F00AtanReduced := by
  have hBridge1 : q11EdgeS002G013082F00AtanMagnitude = N3.frac (227203527463653200949) (12852051068750000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (12852051068750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12852051068749999999 rfl
  have hInt5 : (1 : Int) * 12852051068750000000 < (227203527463653200949 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 214351476394903200948 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G013082F00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (12852051068750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (227203527463653200949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (227203527463653200949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 12852051068750000000 * (227203527463653200949 : Int) = (12852051068750000000 : Int) * 1 * (227203527463653200949 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G013082F00AtanMagnitude) = N3.frac (12852051068750000000) (227203527463653200949) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G013082F00AtanReduced = N3.frac (12852051068750000000) (227203527463653200949) := rfl
  have hInt14 : (227203527463653200949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (227203527463653200949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (12852051068750000000 : Int) * 227203527463653200949 = (12852051068750000000 : Int) * 227203527463653200949 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G013082F00AtanMagnitude) = q11EdgeS002G013082F00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G013082F00AtanIndex_exact : atIdx q11EdgeS002G013082F00AtanReduced = q11EdgeS002G013082F00AtanIndex := by
  have hBridge1 : q11EdgeS002G013082F00AtanReduced = N3.frac (12852051068750000000) (227203527463653200949) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (227203527463653200949 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 227203527463653200948 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (12852051068750000000 : Int) * 8 < (1 : Int) * 227203527463653200949 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 124387118913653200948 rfl
  have hBridge13 : q11EdgeS002G013082F00AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G013082F00AtanIndex]
theorem q11EdgeS002G013082F00AtanRatio_exact : (q11EdgeS002G013082F00AtanReduced - (q11EdgeS002G013082F00AtanIndex : Rat) / 4) / (1 + q11EdgeS002G013082F00AtanReduced * ((q11EdgeS002G013082F00AtanIndex : Rat) / 4)) = q11EdgeS002G013082F00AtanRatio := by
  have hBridge1 : q11EdgeS002G013082F00AtanReduced = N3.frac (12852051068750000000) (227203527463653200949) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G013082F00AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G013082F00AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G013082F00AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G013082F00AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (227203527463653200949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (227203527463653200949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((12852051068750000000 : Int) * 1 - (0 : Int) * 227203527463653200949) * (227203527463653200949 : Int) = (12852051068750000000 : Int) * 227203527463653200949 * 1 := rfl
  have hBridge16 : (q11EdgeS002G013082F00AtanReduced - ((q11EdgeS002G013082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (12852051068750000000) (227203527463653200949) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (227203527463653200949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (12852051068750000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 227203527463653200949 * 1 := rfl
  have hBridge22 : (q11EdgeS002G013082F00AtanReduced * ((q11EdgeS002G013082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G013082F00AtanReduced * ((q11EdgeS002G013082F00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (227203527463653200949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (227203527463653200949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (12852051068750000000 : Int) * 1 * (227203527463653200949 : Int) = (12852051068750000000 : Int) * 227203527463653200949 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G013082F00AtanReduced - ((q11EdgeS002G013082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G013082F00AtanReduced * ((q11EdgeS002G013082F00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (12852051068750000000) (227203527463653200949) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G013082F00AtanRatio = N3.frac (12852051068750000000) (227203527463653200949) := rfl
  have hInt35 : (227203527463653200949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (227203527463653200949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (12852051068750000000 : Int) * 227203527463653200949 = (12852051068750000000 : Int) * 227203527463653200949 := rfl
  have hBridge38 : ((q11EdgeS002G013082F00AtanReduced - ((q11EdgeS002G013082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G013082F00AtanReduced * ((q11EdgeS002G013082F00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G013082F00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G013082F00AtanDown_exact : rdn q11EdgeS002G013082F00AtanRatio = q11EdgeS002G013082F00AtanDown := by
  have hBridge1 : q11EdgeS002G013082F00AtanRatio = N3.frac (12852051068750000000) (227203527463653200949) := rfl
  have hInt2 : 0 < (227203527463653200949 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (62195247356 : Int) * 227203527463653200949 ≤ (12852051068750000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 103942853175771059156 rfl
  have hInt4 : (12852051068750000000 : Int) * 1099511627776 < ((62195247356 : Int)+1) * 227203527463653200949 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 123260674287882141792 rfl
  have hBridge5 : (rdn q11EdgeS002G013082F00AtanRatio) = N3.frac (62195247356) 1099511627776 := root129_rdn_cert (62195247356 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G013082F00AtanDown = N3.frac (15548811839) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (62195247356 : Int) * 274877906944 = (15548811839 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G013082F00AtanRatio) = q11EdgeS002G013082F00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G013082F00AtanUp_exact : rup q11EdgeS002G013082F00AtanRatio = q11EdgeS002G013082F00AtanUp := by
  have hBridge1 : q11EdgeS002G013082F00AtanRatio = N3.frac (12852051068750000000) (227203527463653200949) := rfl
  have hInt2 : 0 < (227203527463653200949 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((62195247357 : Int)-1) * 227203527463653200949 < (12852051068750000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 103942853175771059155 rfl
  have hInt4 : (12852051068750000000 : Int) * 1099511627776 ≤ (62195247357 : Int) * 227203527463653200949 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 123260674287882141793 rfl
  have hBridge5 : (rup q11EdgeS002G013082F00AtanRatio) = N3.frac (62195247357) 1099511627776 := root129_rup_cert (62195247357 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G013082F00AtanUp = N3.frac (62195247357) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (62195247357 : Int) * 1099511627776 = (62195247357 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G013082F00AtanRatio) = q11EdgeS002G013082F00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G013082F00AtanH0 : Rat := ((774901206795661232152787996818294148468863865730919888540952020022556252658875097466186260181988579157234939119135983 : Rat) / (315 * 2 ^ 380))
def q11EdgeS002G013082F00AtanH1 : Rat := ((3415665288977443922782705059985887216147839575307972014696297732406400609889897833788470140817 : Rat) / (315 * 2 ^ 304))
def q11EdgeS002G013082F00AtanH2 : Rat := ((27113669731741048172746995560195547972321070781866338099449773764613103 : Rat) / (315 * 2 ^ 228))
def q11EdgeS002G013082F00AtanH3 : Rat := ((51253380680678340600481426212993804061194295325 : Rat) / (63 * 2 ^ 152))
def q11EdgeS002G013082F00AtanH4 : Rat := ((75360055548965083504837 : Rat) / (9 * 2 ^ 76))
def q11EdgeS002G013082F00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G013082F00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G013082F00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G013082F00AtanP1 : Rat := ((241765549604626561921 : Rat) / (1 * 2 ^ 76))
def q11EdgeS002G013082F00AtanP2 : Rat := ((58450580975627146731199398638408847210241 : Rat) / (1 * 2 ^ 152))
def q11EdgeS002G013082F00AtanP3 : Rat := ((14131336834282226566350429665164853375684903733986008091832961 : Rat) / (1 * 2 ^ 228))
def q11EdgeS002G013082F00AtanP4 : Rat := ((3416470416388346132215747330993696228806716518485711527942253466144837848455278081 : Rat) / (1 * 2 ^ 304))
def q11EdgeS002G013082F00AtanP5 : Rat := ((825984847926075861622859755815901090851035989326335065213482351842780073008067785734181075841020553601 : Rat) / (1 * 2 ^ 380))
def q11EdgeS002G013082F00AtanP6 : Rat := ((199694680723941620901281995192894711858221453962094895386707186378374046327564963916636053649888165559846902852668726027521 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS002G013082F00AtanH6_exact : hsum (-q11EdgeS002G013082F00AtanDown ^ 2) 6 0 = q11EdgeS002G013082F00AtanH6 := by
  have hBridge1 : q11EdgeS002G013082F00AtanDown = N3.frac (15548811839) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15548811839 : Int) * (15548811839 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (241765549604626561921 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G013082F00AtanDown * q11EdgeS002G013082F00AtanDown) = N3.frac (241765549604626561921) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G013082F00AtanDown ^ 2) = (q11EdgeS002G013082F00AtanDown * q11EdgeS002G013082F00AtanDown) := pow_two q11EdgeS002G013082F00AtanDown
  have hBridge8 : (q11EdgeS002G013082F00AtanDown ^ 2) = N3.frac (241765549604626561921) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G013082F00AtanDown ^ 2)) = N3.frac (-241765549604626561921) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (241765549604626561921) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G013082F00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G013082F00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G013082F00AtanH5_exact : hsum (-q11EdgeS002G013082F00AtanDown ^ 2) 5 1 = q11EdgeS002G013082F00AtanH5 := by
  have hBridge1 : q11EdgeS002G013082F00AtanDown = N3.frac (15548811839) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15548811839 : Int) * (15548811839 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (241765549604626561921 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G013082F00AtanDown * q11EdgeS002G013082F00AtanDown) = N3.frac (241765549604626561921) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G013082F00AtanDown ^ 2) = (q11EdgeS002G013082F00AtanDown * q11EdgeS002G013082F00AtanDown) := pow_two q11EdgeS002G013082F00AtanDown
  have hBridge8 : (q11EdgeS002G013082F00AtanDown ^ 2) = N3.frac (241765549604626561921) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G013082F00AtanDown ^ 2)) = N3.frac (-241765549604626561921) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (241765549604626561921) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G013082F00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G013082F00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-241765549604626561921 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G013082F00AtanDown ^ 2)) * q11EdgeS002G013082F00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G013082F00AtanDown ^ 2)) * q11EdgeS002G013082F00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G013082F00AtanDown ^ 2)) * q11EdgeS002G013082F00AtanH6)) = q11EdgeS002G013082F00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G013082F00AtanDown ^ 2) 5 0 q11EdgeS002G013082F00AtanH6 q11EdgeS002G013082F00AtanH5 q11EdgeS002G013082F00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_b1cf9410239e5ffd : q11EdgeS002G013082F00AtanH4 = N3.frac (75360055548965083504837) (((9 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS002G013082F00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G013082F00AtanH4_exact : hsum (-q11EdgeS002G013082F00AtanDown ^ 2) 4 2 = q11EdgeS002G013082F00AtanH4 := by
  have hBridge1 : q11EdgeS002G013082F00AtanDown = N3.frac (15548811839) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15548811839 : Int) * (15548811839 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (241765549604626561921 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G013082F00AtanDown * q11EdgeS002G013082F00AtanDown) = N3.frac (241765549604626561921) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G013082F00AtanDown ^ 2) = (q11EdgeS002G013082F00AtanDown * q11EdgeS002G013082F00AtanDown) := pow_two q11EdgeS002G013082F00AtanDown
  have hBridge8 : (q11EdgeS002G013082F00AtanDown ^ 2) = N3.frac (241765549604626561921) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G013082F00AtanDown ^ 2)) = N3.frac (-241765549604626561921) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (241765549604626561921) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G013082F00AtanH4 = N3.frac (75360055548965083504837) (((9 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_b1cf9410239e5ffd
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G013082F00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-241765549604626561921 : Int) * (1 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (-21978686327693323811 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G013082F00AtanDown ^ 2)) * q11EdgeS002G013082F00AtanH5) = N3.frac (-21978686327693323811) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((9 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 76 : Nat) : Int) + (-21978686327693323811 : Int) * 9) * (((9 * 2 ^ 76 : Nat) : Int) : Int) = (75360055548965083504837 : Int) * 9 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G013082F00AtanDown ^ 2)) * q11EdgeS002G013082F00AtanH5)) = N3.frac (75360055548965083504837) (((9 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (75360055548965083504837 : Int) * ((9 * 2 ^ 76 : Nat) : Int) = (75360055548965083504837 : Int) * ((9 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G013082F00AtanDown ^ 2)) * q11EdgeS002G013082F00AtanH5)) = q11EdgeS002G013082F00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G013082F00AtanDown ^ 2) 4 1 q11EdgeS002G013082F00AtanH5 q11EdgeS002G013082F00AtanH4 q11EdgeS002G013082F00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_b692d5d7af7fca2d : q11EdgeS002G013082F00AtanH3 = N3.frac (51253380680678340600481426212993804061194295325) (((63 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS002G013082F00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G013082F00AtanH3_exact : hsum (-q11EdgeS002G013082F00AtanDown ^ 2) 3 3 = q11EdgeS002G013082F00AtanH3 := by
  have hBridge1 : q11EdgeS002G013082F00AtanDown = N3.frac (15548811839) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15548811839 : Int) * (15548811839 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (241765549604626561921 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G013082F00AtanDown * q11EdgeS002G013082F00AtanDown) = N3.frac (241765549604626561921) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G013082F00AtanDown ^ 2) = (q11EdgeS002G013082F00AtanDown * q11EdgeS002G013082F00AtanDown) := pow_two q11EdgeS002G013082F00AtanDown
  have hBridge8 : (q11EdgeS002G013082F00AtanDown ^ 2) = N3.frac (241765549604626561921) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G013082F00AtanDown ^ 2)) = N3.frac (-241765549604626561921) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (241765549604626561921) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G013082F00AtanH3 = N3.frac (51253380680678340600481426212993804061194295325) (((63 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_b692d5d7af7fca2d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G013082F00AtanH4 = N3.frac (75360055548965083504837) (((9 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_b1cf9410239e5ffd
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((9 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt22 : (((9 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt23 : (-241765549604626561921 : Int) * (75360055548965083504837 : Int) * (((9 * 2 ^ 152 : Nat) : Int) : Int) = (-18219465248030731088124098169717264083511877 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((9 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G013082F00AtanDown ^ 2)) * q11EdgeS002G013082F00AtanH4) = N3.frac (-18219465248030731088124098169717264083511877) (((9 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((9 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt27 : (((63 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt28 : ((1 : Int) * ((9 * 2 ^ 152 : Nat) : Int) + (-18219465248030731088124098169717264083511877 : Int) * 7) * (((63 * 2 ^ 152 : Nat) : Int) : Int) = (51253380680678340600481426212993804061194295325 : Int) * 7 * ((9 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G013082F00AtanDown ^ 2)) * q11EdgeS002G013082F00AtanH4)) = N3.frac (51253380680678340600481426212993804061194295325) (((63 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((63 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt31 : (((63 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt32 : (51253380680678340600481426212993804061194295325 : Int) * ((63 * 2 ^ 152 : Nat) : Int) = (51253380680678340600481426212993804061194295325 : Int) * ((63 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G013082F00AtanDown ^ 2)) * q11EdgeS002G013082F00AtanH4)) = q11EdgeS002G013082F00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G013082F00AtanDown ^ 2) 3 2 q11EdgeS002G013082F00AtanH4 q11EdgeS002G013082F00AtanH3 q11EdgeS002G013082F00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_85a450d37921e82c : q11EdgeS002G013082F00AtanH2 = N3.frac (27113669731741048172746995560195547972321070781866338099449773764613103) (((315 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS002G013082F00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G013082F00AtanH2_exact : hsum (-q11EdgeS002G013082F00AtanDown ^ 2) 2 4 = q11EdgeS002G013082F00AtanH2 := by
  have hBridge1 : q11EdgeS002G013082F00AtanDown = N3.frac (15548811839) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15548811839 : Int) * (15548811839 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (241765549604626561921 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G013082F00AtanDown * q11EdgeS002G013082F00AtanDown) = N3.frac (241765549604626561921) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G013082F00AtanDown ^ 2) = (q11EdgeS002G013082F00AtanDown * q11EdgeS002G013082F00AtanDown) := pow_two q11EdgeS002G013082F00AtanDown
  have hBridge8 : (q11EdgeS002G013082F00AtanDown ^ 2) = N3.frac (241765549604626561921) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G013082F00AtanDown ^ 2)) = N3.frac (-241765549604626561921) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (241765549604626561921) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G013082F00AtanH2 = N3.frac (27113669731741048172746995560195547972321070781866338099449773764613103) (((315 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_85a450d37921e82c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G013082F00AtanH3 = N3.frac (51253380680678340600481426212993804061194295325) (((63 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_b692d5d7af7fca2d
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((63 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt22 : (((63 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt23 : (-241765549604626561921 : Int) * (51253380680678340600481426212993804061194295325 : Int) * (((63 * 2 ^ 228 : Nat) : Int) : Int) = (-12391301749359348055471129504047949341034159210911792300533073319325 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((63 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G013082F00AtanDown ^ 2)) * q11EdgeS002G013082F00AtanH3) = N3.frac (-12391301749359348055471129504047949341034159210911792300533073319325) (((63 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((63 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt27 : (((315 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((63 * 2 ^ 228 : Nat) : Int) + (-12391301749359348055471129504047949341034159210911792300533073319325 : Int) * 5) * (((315 * 2 ^ 228 : Nat) : Int) : Int) = (27113669731741048172746995560195547972321070781866338099449773764613103 : Int) * 5 * ((63 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G013082F00AtanDown ^ 2)) * q11EdgeS002G013082F00AtanH3)) = N3.frac (27113669731741048172746995560195547972321070781866338099449773764613103) (((315 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (27113669731741048172746995560195547972321070781866338099449773764613103 : Int) * ((315 * 2 ^ 228 : Nat) : Int) = (27113669731741048172746995560195547972321070781866338099449773764613103 : Int) * ((315 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G013082F00AtanDown ^ 2)) * q11EdgeS002G013082F00AtanH3)) = q11EdgeS002G013082F00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G013082F00AtanDown ^ 2) 2 3 q11EdgeS002G013082F00AtanH3 q11EdgeS002G013082F00AtanH2 q11EdgeS002G013082F00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_bfd79203fbd3aaa2 : q11EdgeS002G013082F00AtanH1 = N3.frac (3415665288977443922782705059985887216147839575307972014696297732406400609889897833788470140817) (((315 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS002G013082F00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G013082F00AtanH1_exact : hsum (-q11EdgeS002G013082F00AtanDown ^ 2) 1 5 = q11EdgeS002G013082F00AtanH1 := by
  have hBridge1 : q11EdgeS002G013082F00AtanDown = N3.frac (15548811839) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15548811839 : Int) * (15548811839 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (241765549604626561921 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G013082F00AtanDown * q11EdgeS002G013082F00AtanDown) = N3.frac (241765549604626561921) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G013082F00AtanDown ^ 2) = (q11EdgeS002G013082F00AtanDown * q11EdgeS002G013082F00AtanDown) := pow_two q11EdgeS002G013082F00AtanDown
  have hBridge8 : (q11EdgeS002G013082F00AtanDown ^ 2) = N3.frac (241765549604626561921) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G013082F00AtanDown ^ 2)) = N3.frac (-241765549604626561921) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (241765549604626561921) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G013082F00AtanH1 = N3.frac (3415665288977443922782705059985887216147839575307972014696297732406400609889897833788470140817) (((315 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_bfd79203fbd3aaa2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G013082F00AtanH2 = N3.frac (27113669731741048172746995560195547972321070781866338099449773764613103) (((315 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_85a450d37921e82c
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((315 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt22 : (((315 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt23 : (-241765549604626561921 : Int) * (27113669731741048172746995560195547972321070781866338099449773764613103 : Int) * (((315 * 2 ^ 304 : Nat) : Int) : Int) = (-6555151264492702148283696541868094418627326050800886372418222508959973712507832599637450863 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((315 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G013082F00AtanDown ^ 2)) * q11EdgeS002G013082F00AtanH2) = N3.frac (-6555151264492702148283696541868094418627326050800886372418222508959973712507832599637450863) (((315 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((315 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt27 : (((315 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((315 * 2 ^ 304 : Nat) : Int) + (-6555151264492702148283696541868094418627326050800886372418222508959973712507832599637450863 : Int) * 3) * (((315 * 2 ^ 304 : Nat) : Int) : Int) = (3415665288977443922782705059985887216147839575307972014696297732406400609889897833788470140817 : Int) * 3 * ((315 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G013082F00AtanDown ^ 2)) * q11EdgeS002G013082F00AtanH2)) = N3.frac (3415665288977443922782705059985887216147839575307972014696297732406400609889897833788470140817) (((315 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (3415665288977443922782705059985887216147839575307972014696297732406400609889897833788470140817 : Int) * ((315 * 2 ^ 304 : Nat) : Int) = (3415665288977443922782705059985887216147839575307972014696297732406400609889897833788470140817 : Int) * ((315 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G013082F00AtanDown ^ 2)) * q11EdgeS002G013082F00AtanH2)) = q11EdgeS002G013082F00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G013082F00AtanDown ^ 2) 1 4 q11EdgeS002G013082F00AtanH2 q11EdgeS002G013082F00AtanH1 q11EdgeS002G013082F00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_9354b43fb9b4b180 : q11EdgeS002G013082F00AtanH0 = N3.frac (774901206795661232152787996818294148468863865730919888540952020022556252658875097466186260181988579157234939119135983) (((315 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS002G013082F00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G013082F00AtanH0_exact : hsum (-q11EdgeS002G013082F00AtanDown ^ 2) 0 6 = q11EdgeS002G013082F00AtanH0 := by
  have hBridge1 : q11EdgeS002G013082F00AtanDown = N3.frac (15548811839) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15548811839 : Int) * (15548811839 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (241765549604626561921 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G013082F00AtanDown * q11EdgeS002G013082F00AtanDown) = N3.frac (241765549604626561921) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G013082F00AtanDown ^ 2) = (q11EdgeS002G013082F00AtanDown * q11EdgeS002G013082F00AtanDown) := pow_two q11EdgeS002G013082F00AtanDown
  have hBridge8 : (q11EdgeS002G013082F00AtanDown ^ 2) = N3.frac (241765549604626561921) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G013082F00AtanDown ^ 2)) = N3.frac (-241765549604626561921) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (241765549604626561921) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G013082F00AtanH0 = N3.frac (774901206795661232152787996818294148468863865730919888540952020022556252658875097466186260181988579157234939119135983) (((315 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_9354b43fb9b4b180
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G013082F00AtanH1 = N3.frac (3415665288977443922782705059985887216147839575307972014696297732406400609889897833788470140817) (((315 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_bfd79203fbd3aaa2
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((315 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt22 : (((315 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt23 : (-241765549604626561921 : Int) * (3415665288977443922782705059985887216147839575307972014696297732406400609889897833788470140817 : Int) * (((315 * 2 ^ 380 : Nat) : Int) : Int) = (-825790195855077338955605153283248318643501156368592734280006373531394717476236446032106711058197521145549440029457 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((315 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G013082F00AtanDown ^ 2)) * q11EdgeS002G013082F00AtanH1) = N3.frac (-825790195855077338955605153283248318643501156368592734280006373531394717476236446032106711058197521145549440029457) (((315 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((315 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt27 : (((315 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((315 * 2 ^ 380 : Nat) : Int) + (-825790195855077338955605153283248318643501156368592734280006373531394717476236446032106711058197521145549440029457 : Int) * 1) * (((315 * 2 ^ 380 : Nat) : Int) : Int) = (774901206795661232152787996818294148468863865730919888540952020022556252658875097466186260181988579157234939119135983 : Int) * 1 * ((315 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G013082F00AtanDown ^ 2)) * q11EdgeS002G013082F00AtanH1)) = N3.frac (774901206795661232152787996818294148468863865730919888540952020022556252658875097466186260181988579157234939119135983) (((315 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (774901206795661232152787996818294148468863865730919888540952020022556252658875097466186260181988579157234939119135983 : Int) * ((315 * 2 ^ 380 : Nat) : Int) = (774901206795661232152787996818294148468863865730919888540952020022556252658875097466186260181988579157234939119135983 : Int) * ((315 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G013082F00AtanDown ^ 2)) * q11EdgeS002G013082F00AtanH1)) = q11EdgeS002G013082F00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G013082F00AtanDown ^ 2) 0 5 q11EdgeS002G013082F00AtanH1 q11EdgeS002G013082F00AtanH0 q11EdgeS002G013082F00AtanH1_exact hBridge33
theorem q11EdgeS002G013082F00AtanP0_exact : (q11EdgeS002G013082F00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G013082F00AtanP0 := by
  have hBridge1 : q11EdgeS002G013082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G013082F00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_360543f390167f7f : q11EdgeS002G013082F00AtanP1 = N3.frac (241765549604626561921) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS002G013082F00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G013082F00AtanP1_exact : (q11EdgeS002G013082F00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G013082F00AtanP1 := by
  have hBridge1 : q11EdgeS002G013082F00AtanP1 = N3.frac (241765549604626561921) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_360543f390167f7f
  have hBridge2 : q11EdgeS002G013082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G013082F00AtanDown = N3.frac (15548811839) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (15548811839 : Int) * (15548811839 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (241765549604626561921 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G013082F00AtanDown * q11EdgeS002G013082F00AtanDown) = N3.frac (241765549604626561921) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G013082F00AtanDown ^ 2) = (q11EdgeS002G013082F00AtanDown * q11EdgeS002G013082F00AtanDown) := pow_two q11EdgeS002G013082F00AtanDown
  have hBridge10 : (q11EdgeS002G013082F00AtanDown ^ 2) = N3.frac (241765549604626561921) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (241765549604626561921 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (241765549604626561921 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G013082F00AtanP0 * (q11EdgeS002G013082F00AtanDown ^ 2)) = N3.frac (241765549604626561921) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (241765549604626561921 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (241765549604626561921 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G013082F00AtanP0 * (q11EdgeS002G013082F00AtanDown ^ 2)) = q11EdgeS002G013082F00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G013082F00AtanDown ^ 2) 0 q11EdgeS002G013082F00AtanP0 q11EdgeS002G013082F00AtanP1 q11EdgeS002G013082F00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_67b53bff47279184 : q11EdgeS002G013082F00AtanP2 = N3.frac (58450580975627146731199398638408847210241) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS002G013082F00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G013082F00AtanP2_exact : (q11EdgeS002G013082F00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G013082F00AtanP2 := by
  have hBridge1 : q11EdgeS002G013082F00AtanP2 = N3.frac (58450580975627146731199398638408847210241) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_67b53bff47279184
  have hBridge2 : q11EdgeS002G013082F00AtanP1 = N3.frac (241765549604626561921) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_360543f390167f7f
  have hBridge3 : q11EdgeS002G013082F00AtanDown = N3.frac (15548811839) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (15548811839 : Int) * (15548811839 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (241765549604626561921 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G013082F00AtanDown * q11EdgeS002G013082F00AtanDown) = N3.frac (241765549604626561921) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G013082F00AtanDown ^ 2) = (q11EdgeS002G013082F00AtanDown * q11EdgeS002G013082F00AtanDown) := pow_two q11EdgeS002G013082F00AtanDown
  have hBridge10 : (q11EdgeS002G013082F00AtanDown ^ 2) = N3.frac (241765549604626561921) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (241765549604626561921 : Int) * (241765549604626561921 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (58450580975627146731199398638408847210241 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G013082F00AtanP1 * (q11EdgeS002G013082F00AtanDown ^ 2)) = N3.frac (58450580975627146731199398638408847210241) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (58450580975627146731199398638408847210241 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (58450580975627146731199398638408847210241 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G013082F00AtanP1 * (q11EdgeS002G013082F00AtanDown ^ 2)) = q11EdgeS002G013082F00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G013082F00AtanDown ^ 2) 1 q11EdgeS002G013082F00AtanP1 q11EdgeS002G013082F00AtanP2 q11EdgeS002G013082F00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_fab6d853f3458db5 : q11EdgeS002G013082F00AtanP3 = N3.frac (14131336834282226566350429665164853375684903733986008091832961) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS002G013082F00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G013082F00AtanP3_exact : (q11EdgeS002G013082F00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G013082F00AtanP3 := by
  have hBridge1 : q11EdgeS002G013082F00AtanP3 = N3.frac (14131336834282226566350429665164853375684903733986008091832961) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_fab6d853f3458db5
  have hBridge2 : q11EdgeS002G013082F00AtanP2 = N3.frac (58450580975627146731199398638408847210241) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_67b53bff47279184
  have hBridge3 : q11EdgeS002G013082F00AtanDown = N3.frac (15548811839) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (15548811839 : Int) * (15548811839 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (241765549604626561921 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G013082F00AtanDown * q11EdgeS002G013082F00AtanDown) = N3.frac (241765549604626561921) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G013082F00AtanDown ^ 2) = (q11EdgeS002G013082F00AtanDown * q11EdgeS002G013082F00AtanDown) := pow_two q11EdgeS002G013082F00AtanDown
  have hBridge10 : (q11EdgeS002G013082F00AtanDown ^ 2) = N3.frac (241765549604626561921) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (58450580975627146731199398638408847210241 : Int) * (241765549604626561921 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (14131336834282226566350429665164853375684903733986008091832961 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G013082F00AtanP2 * (q11EdgeS002G013082F00AtanDown ^ 2)) = N3.frac (14131336834282226566350429665164853375684903733986008091832961) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (14131336834282226566350429665164853375684903733986008091832961 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (14131336834282226566350429665164853375684903733986008091832961 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G013082F00AtanP2 * (q11EdgeS002G013082F00AtanDown ^ 2)) = q11EdgeS002G013082F00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G013082F00AtanDown ^ 2) 2 q11EdgeS002G013082F00AtanP2 q11EdgeS002G013082F00AtanP3 q11EdgeS002G013082F00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_50340b5e13fb5855 : q11EdgeS002G013082F00AtanP4 = N3.frac (3416470416388346132215747330993696228806716518485711527942253466144837848455278081) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS002G013082F00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G013082F00AtanP4_exact : (q11EdgeS002G013082F00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G013082F00AtanP4 := by
  have hBridge1 : q11EdgeS002G013082F00AtanP4 = N3.frac (3416470416388346132215747330993696228806716518485711527942253466144837848455278081) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_50340b5e13fb5855
  have hBridge2 : q11EdgeS002G013082F00AtanP3 = N3.frac (14131336834282226566350429665164853375684903733986008091832961) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_fab6d853f3458db5
  have hBridge3 : q11EdgeS002G013082F00AtanDown = N3.frac (15548811839) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (15548811839 : Int) * (15548811839 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (241765549604626561921 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G013082F00AtanDown * q11EdgeS002G013082F00AtanDown) = N3.frac (241765549604626561921) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G013082F00AtanDown ^ 2) = (q11EdgeS002G013082F00AtanDown * q11EdgeS002G013082F00AtanDown) := pow_two q11EdgeS002G013082F00AtanDown
  have hBridge10 : (q11EdgeS002G013082F00AtanDown ^ 2) = N3.frac (241765549604626561921) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (14131336834282226566350429665164853375684903733986008091832961 : Int) * (241765549604626561921 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (3416470416388346132215747330993696228806716518485711527942253466144837848455278081 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G013082F00AtanP3 * (q11EdgeS002G013082F00AtanDown ^ 2)) = N3.frac (3416470416388346132215747330993696228806716518485711527942253466144837848455278081) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3416470416388346132215747330993696228806716518485711527942253466144837848455278081 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (3416470416388346132215747330993696228806716518485711527942253466144837848455278081 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G013082F00AtanP3 * (q11EdgeS002G013082F00AtanDown ^ 2)) = q11EdgeS002G013082F00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G013082F00AtanDown ^ 2) 3 q11EdgeS002G013082F00AtanP3 q11EdgeS002G013082F00AtanP4 q11EdgeS002G013082F00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_cc89bb85834ca7ec : q11EdgeS002G013082F00AtanP5 = N3.frac (825984847926075861622859755815901090851035989326335065213482351842780073008067785734181075841020553601) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS002G013082F00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G013082F00AtanP5_exact : (q11EdgeS002G013082F00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G013082F00AtanP5 := by
  have hBridge1 : q11EdgeS002G013082F00AtanP5 = N3.frac (825984847926075861622859755815901090851035989326335065213482351842780073008067785734181075841020553601) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_cc89bb85834ca7ec
  have hBridge2 : q11EdgeS002G013082F00AtanP4 = N3.frac (3416470416388346132215747330993696228806716518485711527942253466144837848455278081) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_50340b5e13fb5855
  have hBridge3 : q11EdgeS002G013082F00AtanDown = N3.frac (15548811839) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (15548811839 : Int) * (15548811839 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (241765549604626561921 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G013082F00AtanDown * q11EdgeS002G013082F00AtanDown) = N3.frac (241765549604626561921) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G013082F00AtanDown ^ 2) = (q11EdgeS002G013082F00AtanDown * q11EdgeS002G013082F00AtanDown) := pow_two q11EdgeS002G013082F00AtanDown
  have hBridge10 : (q11EdgeS002G013082F00AtanDown ^ 2) = N3.frac (241765549604626561921) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3416470416388346132215747330993696228806716518485711527942253466144837848455278081 : Int) * (241765549604626561921 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (825984847926075861622859755815901090851035989326335065213482351842780073008067785734181075841020553601 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G013082F00AtanP4 * (q11EdgeS002G013082F00AtanDown ^ 2)) = N3.frac (825984847926075861622859755815901090851035989326335065213482351842780073008067785734181075841020553601) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (825984847926075861622859755815901090851035989326335065213482351842780073008067785734181075841020553601 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (825984847926075861622859755815901090851035989326335065213482351842780073008067785734181075841020553601 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G013082F00AtanP4 * (q11EdgeS002G013082F00AtanDown ^ 2)) = q11EdgeS002G013082F00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G013082F00AtanDown ^ 2) 4 q11EdgeS002G013082F00AtanP4 q11EdgeS002G013082F00AtanP5 q11EdgeS002G013082F00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_8319552af22fe818 : q11EdgeS002G013082F00AtanP6 = N3.frac (199694680723941620901281995192894711858221453962094895386707186378374046327564963916636053649888165559846902852668726027521) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS002G013082F00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G013082F00AtanP6_exact : (q11EdgeS002G013082F00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G013082F00AtanP6 := by
  have hBridge1 : q11EdgeS002G013082F00AtanP6 = N3.frac (199694680723941620901281995192894711858221453962094895386707186378374046327564963916636053649888165559846902852668726027521) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_8319552af22fe818
  have hBridge2 : q11EdgeS002G013082F00AtanP5 = N3.frac (825984847926075861622859755815901090851035989326335065213482351842780073008067785734181075841020553601) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_cc89bb85834ca7ec
  have hBridge3 : q11EdgeS002G013082F00AtanDown = N3.frac (15548811839) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (15548811839 : Int) * (15548811839 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (241765549604626561921 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G013082F00AtanDown * q11EdgeS002G013082F00AtanDown) = N3.frac (241765549604626561921) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G013082F00AtanDown ^ 2) = (q11EdgeS002G013082F00AtanDown * q11EdgeS002G013082F00AtanDown) := pow_two q11EdgeS002G013082F00AtanDown
  have hBridge10 : (q11EdgeS002G013082F00AtanDown ^ 2) = N3.frac (241765549604626561921) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (825984847926075861622859755815901090851035989326335065213482351842780073008067785734181075841020553601 : Int) * (241765549604626561921 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (199694680723941620901281995192894711858221453962094895386707186378374046327564963916636053649888165559846902852668726027521 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G013082F00AtanP5 * (q11EdgeS002G013082F00AtanDown ^ 2)) = N3.frac (199694680723941620901281995192894711858221453962094895386707186378374046327564963916636053649888165559846902852668726027521) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (199694680723941620901281995192894711858221453962094895386707186378374046327564963916636053649888165559846902852668726027521 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (199694680723941620901281995192894711858221453962094895386707186378374046327564963916636053649888165559846902852668726027521 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G013082F00AtanP5 * (q11EdgeS002G013082F00AtanDown ^ 2)) = q11EdgeS002G013082F00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G013082F00AtanDown ^ 2) 5 q11EdgeS002G013082F00AtanP5 q11EdgeS002G013082F00AtanP6 q11EdgeS002G013082F00AtanP5_exact hBridge19
def q11EdgeS002G013082F00AtanSeries : QI := ⟨((11834953831470183134976083366466871764596315006259616074347016507935950709510170968783562560912234487245351904905625303087926283087680273640616679025531 : Rat) / (4095 * 2 ^ 494)), ((11834953831660674983998935990563635011430705628301120587768631520431700637999918068870722106934809920633457488908559845002435767927267823148001719374981 : Rat) / (4095 * 2 ^ 494))⟩
def q11EdgeS002G013082F00AtanShifted : QI := ⟨((11834953831470183134976083366466871764596315006259616074347016507935950709510170968783562560912234487245351904905625303087926283087680273640616679025531 : Rat) / (4095 * 2 ^ 494)), ((11834953831660674983998935990563635011430705628301120587768631520431700637999918068870722106934809920633457488908559845002435767927267823148001719374981 : Rat) / (4095 * 2 ^ 494))⟩
def q11EdgeS002G013082F00AtanPositive : QI := ⟨((6049381664859052520204523350469014469093818864415864421158723036710301699765570440227364169297347484142693990679949652423115680813153342945327664216707045854082139983 : Rat) / (78105926513671875 * 2 ^ 494)), ((6049381664862685863902454294625323344352360287156443484306213987143454538409363965078968437379379252479012040264743905027419342364403978218303337269417878039459887281 : Rat) / (78105926513671875 * 2 ^ 494))⟩
def q11EdgeS002G013082F00AtanValue : QI := ⟨((416244946993 : Rat) / 274877906944), ((832489893987 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_545153955a7b659b : q11EdgeS002G013082F00AtanSeries.lo = N3.frac (11834953831470183134976083366466871764596315006259616074347016507935950709510170968783562560912234487245351904905625303087926283087680273640616679025531) (((4095 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G013082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_93c2834ab948ef2c : q11EdgeS002G013082F00AtanSeries.hi = N3.frac (11834953831660674983998935990563635011430705628301120587768631520431700637999918068870722106934809920633457488908559845002435767927267823148001719374981) (((4095 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G013082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G013082F00AtanSeries_exact : atser q11EdgeS002G013082F00AtanRatio = q11EdgeS002G013082F00AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G013082F00AtanRatio q11EdgeS002G013082F00AtanDown q11EdgeS002G013082F00AtanUp q11EdgeS002G013082F00AtanH0 q11EdgeS002G013082F00AtanP6 q11EdgeS002G013082F00AtanSeries
    q11EdgeS002G013082F00AtanDown_exact q11EdgeS002G013082F00AtanUp_exact q11EdgeS002G013082F00AtanH0_exact q11EdgeS002G013082F00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G013082F00AtanDown = N3.frac (15548811839) (274877906944) := rfl
  have hBridge5 : q11EdgeS002G013082F00AtanUp = N3.frac (62195247357) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G013082F00AtanH0 = N3.frac (774901206795661232152787996818294148468863865730919888540952020022556252658875097466186260181988579157234939119135983) (((315 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_9354b43fb9b4b180
  have hBridge7 : q11EdgeS002G013082F00AtanP6 = N3.frac (199694680723941620901281995192894711858221453962094895386707186378374046327564963916636053649888165559846902852668726027521) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_8319552af22fe818
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt10 : (0 : Int) * 274877906944 ≤ (15548811839 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15548811839 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G013082F00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((315 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt14 : (((315 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt15 : (15548811839 : Int) * (774901206795661232152787996818294148468863865730919888540952020022556252658875097466186260181988579157234939119135983 : Int) * (((315 * 2 ^ 418 : Nat) : Int) : Int) = (12048793058279764620330597461785386387497094198356233551306115205257687708385792343904515824496838314162803263880065803921302737 : Int) * 274877906944 * ((315 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G013082F00AtanDown * q11EdgeS002G013082F00AtanH0) = N3.frac (12048793058279764620330597461785386387497094198356233551306115205257687708385792343904515824496838314162803263880065803921302737) (((315 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (15548811839 : Int) * (199694680723941620901281995192894711858221453962094895386707186378374046327564963916636053649888165559846902852668726027521 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (3105015015825748565814703337132822384421607432849614566630299182786441905108376582988598480045620269682939586103058360001765964621119 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G013082F00AtanDown * q11EdgeS002G013082F00AtanP6) = N3.frac (3105015015825748565814703337132822384421607432849614566630299182786441905108376582988598480045620269682939586103058360001765964621119) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (3105015015825748565814703337132822384421607432849614566630299182786441905108376582988598480045620269682939586103058360001765964621119 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (3105015015825748565814703337132822384421607432849614566630299182786441905108376582988598480045620269682939586103058360001765964621119 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G013082F00AtanDown * q11EdgeS002G013082F00AtanP6) / (13 : Rat)) = N3.frac (3105015015825748565814703337132822384421607432849614566630299182786441905108376582988598480045620269682939586103058360001765964621119) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((315 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt30 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((4095 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt32 : ((12048793058279764620330597461785386387497094198356233551306115205257687708385792343904515824496838314162803263880065803921302737 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (3105015015825748565814703337132822384421607432849614566630299182786441905108376582988598480045620269682939586103058360001765964621119 : Int) * ((315 * 2 ^ 418 : Nat) : Int)) * (((4095 * 2 ^ 494 : Nat) : Int) : Int) = (11834953831470183134976083366466871764596315006259616074347016507935950709510170968783562560912234487245351904905625303087926283087680273640616679025531 : Int) * ((315 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G013082F00AtanDown * q11EdgeS002G013082F00AtanH0) - ((q11EdgeS002G013082F00AtanDown * q11EdgeS002G013082F00AtanP6) / (13 : Rat))) = N3.frac (11834953831470183134976083366466871764596315006259616074347016507935950709510170968783562560912234487245351904905625303087926283087680273640616679025531) (((4095 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((315 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt35 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((4095 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt37 : ((12048793058279764620330597461785386387497094198356233551306115205257687708385792343904515824496838314162803263880065803921302737 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (3105015015825748565814703337132822384421607432849614566630299182786441905108376582988598480045620269682939586103058360001765964621119 : Int) * ((315 * 2 ^ 418 : Nat) : Int)) * (((4095 * 2 ^ 494 : Nat) : Int) : Int) = (11834953831470185091135543336688468227859417399937718259959699203193127686598656124241962779189481770062394333646395203339865528014447074753174390330501 : Int) * ((315 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G013082F00AtanDown * q11EdgeS002G013082F00AtanH0) + ((q11EdgeS002G013082F00AtanDown * q11EdgeS002G013082F00AtanP6) / (13 : Rat))) = N3.frac (11834953831470185091135543336688468227859417399937718259959699203193127686598656124241962779189481770062394333646395203339865528014447074753174390330501) (((4095 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((62195247357 : Int) * 274877906944 - (15548811839 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge43 : (q11EdgeS002G013082F00AtanUp - q11EdgeS002G013082F00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((4095 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((4095 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt47 : ((11834953831470185091135543336688468227859417399937718259959699203193127686598656124241962779189481770062394333646395203339865528014447074753174390330501 : Int) * 1099511627776 + (1 : Int) * ((4095 * 2 ^ 494 : Nat) : Int)) * (((4095 * 2 ^ 494 : Nat) : Int) : Int) = (11834953831660674983998935990563635011430705628301120587768631520431700637999918068870722106934809920633457488908559845002435767927267823148001719374981 : Int) * ((4095 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G013082F00AtanDown * q11EdgeS002G013082F00AtanH0) + ((q11EdgeS002G013082F00AtanDown * q11EdgeS002G013082F00AtanP6) / (13 : Rat))) + (q11EdgeS002G013082F00AtanUp - q11EdgeS002G013082F00AtanDown)) = N3.frac (11834953831660674983998935990563635011430705628301120587768631520431700637999918068870722106934809920633457488908559845002435767927267823148001719374981) (((4095 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G013082F00AtanSeries.lo = N3.frac (11834953831470183134976083366466871764596315006259616074347016507935950709510170968783562560912234487245351904905625303087926283087680273640616679025531) (((4095 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_545153955a7b659b
  have hBridge52 : q11EdgeS002G013082F00AtanSeries.hi = N3.frac (11834953831660674983998935990563635011430705628301120587768631520431700637999918068870722106934809920633457488908559845002435767927267823148001719374981) (((4095 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_93c2834ab948ef2c
  have hInt53 : (((4095 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt54 : (((4095 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt55 : (11834953831470183134976083366466871764596315006259616074347016507935950709510170968783562560912234487245351904905625303087926283087680273640616679025531 : Int) * ((4095 * 2 ^ 494 : Nat) : Int) = (11834953831470183134976083366466871764596315006259616074347016507935950709510170968783562560912234487245351904905625303087926283087680273640616679025531 : Int) * ((4095 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G013082F00AtanDown * q11EdgeS002G013082F00AtanH0) - ((q11EdgeS002G013082F00AtanDown * q11EdgeS002G013082F00AtanP6) / (13 : Rat))) = q11EdgeS002G013082F00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((4095 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt58 : (((4095 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt59 : (11834953831660674983998935990563635011430705628301120587768631520431700637999918068870722106934809920633457488908559845002435767927267823148001719374981 : Int) * ((4095 * 2 ^ 494 : Nat) : Int) = (11834953831660674983998935990563635011430705628301120587768631520431700637999918068870722106934809920633457488908559845002435767927267823148001719374981 : Int) * ((4095 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G013082F00AtanDown * q11EdgeS002G013082F00AtanH0) + ((q11EdgeS002G013082F00AtanDown * q11EdgeS002G013082F00AtanP6) / (13 : Rat))) + (q11EdgeS002G013082F00AtanUp - q11EdgeS002G013082F00AtanDown)) = q11EdgeS002G013082F00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_6c84855ca8a44009 : q11EdgeS002G013082F00AtanShifted.lo = N3.frac (11834953831470183134976083366466871764596315006259616074347016507935950709510170968783562560912234487245351904905625303087926283087680273640616679025531) (((4095 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G013082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_4fa684664544950a : q11EdgeS002G013082F00AtanShifted.hi = N3.frac (11834953831660674983998935990563635011430705628301120587768631520431700637999918068870722106934809920633457488908559845002435767927267823148001719374981) (((4095 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G013082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G013082F00AtanShifted_exact : atanS q11EdgeS002G013082F00AtanReduced = q11EdgeS002G013082F00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G013082F00AtanReduced q11EdgeS002G013082F00AtanRatio q11EdgeS002G013082F00AtanIndex q11EdgeS002G013082F00AtanSeries q11EdgeS002G013082F00AtanShifted
    q11EdgeS002G013082F00AtanIndex_exact q11EdgeS002G013082F00AtanRatio_exact q11EdgeS002G013082F00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G013082F00AtanSeries.lo = N3.frac (11834953831470183134976083366466871764596315006259616074347016507935950709510170968783562560912234487245351904905625303087926283087680273640616679025531) (((4095 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_545153955a7b659b
  have hBridge5 : q11EdgeS002G013082F00AtanSeries.hi = N3.frac (11834953831660674983998935990563635011430705628301120587768631520431700637999918068870722106934809920633457488908559845002435767927267823148001719374981) (((4095 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_93c2834ab948ef2c
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((4095 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt8 : (((4095 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt9 : ((0 : Int) * ((4095 * 2 ^ 494 : Nat) : Int) + (11834953831470183134976083366466871764596315006259616074347016507935950709510170968783562560912234487245351904905625303087926283087680273640616679025531 : Int) * 1) * (((4095 * 2 ^ 494 : Nat) : Int) : Int) = (11834953831470183134976083366466871764596315006259616074347016507935950709510170968783562560912234487245351904905625303087926283087680273640616679025531 : Int) * 1 * ((4095 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G013082F00AtanSeries.lo) = N3.frac (11834953831470183134976083366466871764596315006259616074347016507935950709510170968783562560912234487245351904905625303087926283087680273640616679025531) (((4095 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((4095 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt13 : (((4095 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt14 : ((0 : Int) * ((4095 * 2 ^ 494 : Nat) : Int) + (11834953831660674983998935990563635011430705628301120587768631520431700637999918068870722106934809920633457488908559845002435767927267823148001719374981 : Int) * 1) * (((4095 * 2 ^ 494 : Nat) : Int) : Int) = (11834953831660674983998935990563635011430705628301120587768631520431700637999918068870722106934809920633457488908559845002435767927267823148001719374981 : Int) * 1 * ((4095 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G013082F00AtanSeries.hi) = N3.frac (11834953831660674983998935990563635011430705628301120587768631520431700637999918068870722106934809920633457488908559845002435767927267823148001719374981) (((4095 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G013082F00AtanShifted.lo = N3.frac (11834953831470183134976083366466871764596315006259616074347016507935950709510170968783562560912234487245351904905625303087926283087680273640616679025531) (((4095 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_6c84855ca8a44009
  have hBridge17 : q11EdgeS002G013082F00AtanShifted.hi = N3.frac (11834953831660674983998935990563635011430705628301120587768631520431700637999918068870722106934809920633457488908559845002435767927267823148001719374981) (((4095 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_4fa684664544950a
  have hInt18 : (((4095 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt19 : (((4095 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt20 : (11834953831470183134976083366466871764596315006259616074347016507935950709510170968783562560912234487245351904905625303087926283087680273640616679025531 : Int) * ((4095 * 2 ^ 494 : Nat) : Int) = (11834953831470183134976083366466871764596315006259616074347016507935950709510170968783562560912234487245351904905625303087926283087680273640616679025531 : Int) * ((4095 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G013082F00AtanSeries.lo) = q11EdgeS002G013082F00AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((4095 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt23 : (((4095 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt24 : (11834953831660674983998935990563635011430705628301120587768631520431700637999918068870722106934809920633457488908559845002435767927267823148001719374981 : Int) * ((4095 * 2 ^ 494 : Nat) : Int) = (11834953831660674983998935990563635011430705628301120587768631520431700637999918068870722106934809920633457488908559845002435767927267823148001719374981 : Int) * ((4095 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G013082F00AtanSeries.hi) = q11EdgeS002G013082F00AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G013082F00AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_244f1e427fbfbc8e : q11EdgeS002G013082F00AtanPositive.lo = N3.frac (6049381664859052520204523350469014469093818864415864421158723036710301699765570440227364169297347484142693990679949652423115680813153342945327664216707045854082139983) (((78105926513671875 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G013082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_44857c472842bd85 : q11EdgeS002G013082F00AtanPositive.hi = N3.frac (6049381664862685863902454294625323344352360287156443484306213987143454538409363965078968437379379252479012040264743905027419342364403978218303337269417878039459887281) (((78105926513671875 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G013082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G013082F00AtanPositive_exact : atanP q11EdgeS002G013082F00AtanMagnitude = q11EdgeS002G013082F00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G013082F00AtanMagnitude q11EdgeS002G013082F00AtanReduced q11EdgeS002G013082F00AtanShifted q11EdgeS002G013082F00AtanPositive
    q11EdgeS002G013082F00AtanReduced_exact q11EdgeS002G013082F00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G013082F00AtanMagnitude = N3.frac (227203527463653200949) (12852051068750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (12852051068750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12852051068749999999 rfl
  have hInt7 : (1 : Int) * 12852051068750000000 < (227203527463653200949 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 214351476394903200948 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G013082F00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G013082F00AtanShifted.lo = N3.frac (11834953831470183134976083366466871764596315006259616074347016507935950709510170968783562560912234487245351904905625303087926283087680273640616679025531) (((4095 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_6c84855ca8a44009
  have hBridge24 : q11EdgeS002G013082F00AtanShifted.hi = N3.frac (11834953831660674983998935990563635011430705628301120587768631520431700637999918068870722106934809920633457488908559845002435767927267823148001719374981) (((4095 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_4fa684664544950a
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4095 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt32 : (((78105926513671875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt33 : ((157079632679489661923 : Int) * ((4095 * 2 ^ 494 : Nat) : Int) - (11834953831660674983998935990563635011430705628301120587768631520431700637999918068870722106934809920633457488908559845002435767927267823148001719374981 : Int) * 100000000000000000000) * (((78105926513671875 * 2 ^ 494 : Nat) : Int) : Int) = (6049381664859052520204523350469014469093818864415864421158723036710301699765570440227364169297347484142693990679949652423115680813153342945327664216707045854082139983 : Int) * 100000000000000000000 * ((4095 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G013082F00AtanShifted.hi) = N3.frac (6049381664859052520204523350469014469093818864415864421158723036710301699765570440227364169297347484142693990679949652423115680813153342945327664216707045854082139983) (((78105926513671875 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4095 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt42 : (((78105926513671875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt43 : ((314159265358979323847 : Int) * ((4095 * 2 ^ 494 : Nat) : Int) - (11834953831470183134976083366466871764596315006259616074347016507935950709510170968783562560912234487245351904905625303087926283087680273640616679025531 : Int) * 200000000000000000000) * (((78105926513671875 * 2 ^ 494 : Nat) : Int) : Int) = (6049381664862685863902454294625323344352360287156443484306213987143454538409363965078968437379379252479012040264743905027419342364403978218303337269417878039459887281 : Int) * 200000000000000000000 * ((4095 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G013082F00AtanShifted.lo) = N3.frac (6049381664862685863902454294625323344352360287156443484306213987143454538409363965078968437379379252479012040264743905027419342364403978218303337269417878039459887281) (((78105926513671875 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G013082F00AtanPositive.lo = N3.frac (6049381664859052520204523350469014469093818864415864421158723036710301699765570440227364169297347484142693990679949652423115680813153342945327664216707045854082139983) (((78105926513671875 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_244f1e427fbfbc8e
  have hBridge46 : q11EdgeS002G013082F00AtanPositive.hi = N3.frac (6049381664862685863902454294625323344352360287156443484306213987143454538409363965078968437379379252479012040264743905027419342364403978218303337269417878039459887281) (((78105926513671875 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_44857c472842bd85
  have hInt47 : (((78105926513671875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt48 : (((78105926513671875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt49 : (6049381664859052520204523350469014469093818864415864421158723036710301699765570440227364169297347484142693990679949652423115680813153342945327664216707045854082139983 : Int) * ((78105926513671875 * 2 ^ 494 : Nat) : Int) = (6049381664859052520204523350469014469093818864415864421158723036710301699765570440227364169297347484142693990679949652423115680813153342945327664216707045854082139983 : Int) * ((78105926513671875 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G013082F00AtanShifted.hi) = q11EdgeS002G013082F00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((78105926513671875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt52 : (((78105926513671875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt53 : (6049381664862685863902454294625323344352360287156443484306213987143454538409363965078968437379379252479012040264743905027419342364403978218303337269417878039459887281 : Int) * ((78105926513671875 * 2 ^ 494 : Nat) : Int) = (6049381664862685863902454294625323344352360287156443484306213987143454538409363965078968437379379252479012040264743905027419342364403978218303337269417878039459887281 : Int) * ((78105926513671875 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G013082F00AtanShifted.lo) = q11EdgeS002G013082F00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G013082F00AtanValue_exact : atanI q11EdgeS002G013082F00AtanArgument = q11EdgeS002G013082F00AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G013082F00AtanArgument q11EdgeS002G013082F00AtanMagnitude q11EdgeS002G013082F00AtanPositive q11EdgeS002G013082F00AtanValue
    q11EdgeS002G013082F00AtanMagnitude_exact q11EdgeS002G013082F00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G013082F00AtanArgument = N3.frac (227203527463653200949) (12852051068750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (12852051068750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12852051068749999999 rfl
  have hInt7 : (0 : Int) * 12852051068750000000 ≤ (227203527463653200949 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 227203527463653200949 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G013082F00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G013082F00AtanPositive.lo = N3.frac (6049381664859052520204523350469014469093818864415864421158723036710301699765570440227364169297347484142693990679949652423115680813153342945327664216707045854082139983) (((78105926513671875 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_244f1e427fbfbc8e
  have hBridge10 : q11EdgeS002G013082F00AtanPositive.hi = N3.frac (6049381664862685863902454294625323344352360287156443484306213987143454538409363965078968437379379252479012040264743905027419342364403978218303337269417878039459887281) (((78105926513671875 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_44857c472842bd85
  have hInt11 : 0 < ((78105926513671875 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 78105926513671875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt12 : (1664979787972 : Int) * ((78105926513671875 * 2 ^ 494 : Nat) : Int) ≤ (6049381664859052520204523350469014469093818864415864421158723036710301699765570440227364169297347484142693990679949652423115680813153342945327664216707045854082139983 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1295955245480560461803492785864282657817439617021382400927447550683349962115453715955555963508328747958559694768538477756433460522800323028957070350125907117822967808 rfl
  have hInt13 : (6049381664859052520204523350469014469093818864415864421158723036710301699765570440227364169297347484142693990679949652423115680813153342945327664216707045854082139983 : Int) * 1099511627776 < ((1664979787972 : Int)+1) * ((78105926513671875 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2698907352501935846792644919136659849070219568670197868687629871087242934905465101042148252755733633885031331150886559980085120854288904573936139249874092882177032191 rfl
  have hBridge14 : (rdn q11EdgeS002G013082F00AtanPositive.lo) = N3.frac (1664979787972) 1099511627776 := root129_rdn_cert (1664979787972 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((78105926513671875 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 78105926513671875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt16 : ((1664979787974 : Int)-1) * ((78105926513671875 * 2 ^ 494 : Nat) : Int) < (6049381664862685863902454294625323344352360287156443484306213987143454538409363965078968437379379252479012040264743905027419342364403978218303337269417878039459887281 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1295996291079787805751081496217952715946809121452671012297580021945251814330652542821682848053060483541578287856359575232486116689275476861330006322384224189788717055 rfl
  have hInt17 : (6049381664862685863902454294625323344352360287156443484306213987143454538409363965078968437379379252479012040264743905027419342364403978218303337269417878039459887281 : Int) * 1099511627776 ≤ (1664979787974 : Int) * ((78105926513671875 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2698866306902708502845056208782989790940850064238909257317497399825341082690266274176021368211001898302012738063065462504032464687813750741563203277615775810211282944 rfl
  have hBridge18 : (rup q11EdgeS002G013082F00AtanPositive.hi) = N3.frac (1664979787974) 1099511627776 := root129_rup_cert (1664979787974 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G013082F00AtanValue.lo = N3.frac (416244946993) (274877906944) := rfl
  have hBridge20 : q11EdgeS002G013082F00AtanValue.hi = N3.frac (832489893987) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1664979787972 : Int) * 274877906944 = (416244946993 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G013082F00AtanPositive.lo) = q11EdgeS002G013082F00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1664979787974 : Int) * 549755813888 = (832489893987 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G013082F00AtanPositive.hi) = q11EdgeS002G013082F00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G013082F00 : EV := ⟨⟨((476045450867 : Rat) / 1099511627776), ((476045450871 : Rat) / 1099511627776)⟩, ⟨((2339730322031 : Rat) / 2199023255552), ((2339730322033 : Rat) / 2199023255552)⟩, ⟨((416244946993 : Rat) / 274877906944), ((832489893987 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS002G013082F00AtU_exact : edge q11EdgeS002G013082F00U q11EdgeS002G013082Y = q11EdgeS002G013082F00 := by
  refine q11Edge082_exact q11EdgeS002G013082F00U q11EdgeS002G013082Y q11EdgeS002G013082F00LogArgument q11EdgeS002G013082F00AtanArgument q11EdgeS002G013082F00LogValue q11EdgeS002G013082F00AtanValue q11EdgeS002G013082F00
    q11EdgeS002G013082F00LogArgument_exact q11EdgeS002G013082F00AtanArgument_exact q11EdgeS002G013082F00LogValue_exact q11EdgeS002G013082F00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G013082F00U = N3.frac (227203527463653200949) (78528165991004005000) := rfl
  have hBridge5 : q11EdgeS002G013082Y = N3.frac (2570410213750000) (15705633198200801) := rfl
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
  have hInt17 : 0 < (78528165991004005000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 78528165991004004999 rfl
  have hInt18 : (0 : Int) * 78528165991004005000 ≤ (227203527463653200949 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 227203527463653200949 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G013082F00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (15705633198200801 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15705633198200800 rfl
  have hInt22 : (0 : Int) * 15705633198200801 ≤ (2570410213750000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2570410213750000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G013082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G013082F00LogValue.lo = N3.frac (2339730322031) (1099511627776) := rfl
  have hBridge25 : q11EdgeS002G013082F00LogValue.hi = N3.frac (2339730322033) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (2339730322031 : Int) * (2199023255552 : Int) = (2339730322031 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G013082F00LogValue.lo) = N3.frac (2339730322031) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (2339730322033 : Int) * (2199023255552 : Int) = (2339730322033 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G013082F00LogValue.hi) = N3.frac (2339730322033) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G013082F00AtanValue.lo = N3.frac (416244946993) (274877906944) := rfl
  have hBridge37 : q11EdgeS002G013082F00AtanValue.hi = N3.frac (832489893987) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((2339730322031 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (140707066479 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G013082F00LogValue.lo) - (1 : Rat)) = N3.frac (140707066479) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (78528165991004005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (172685263230065475420170485760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (227203527463653200949 : Int) * (140707066479 : Int) * (172685263230065475420170485760000 : Int) = (31969141843091553202132088888571 : Int) * 78528165991004005000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS002G013082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G013082F00LogValue.lo) - (1 : Rat))) = N3.frac (31969141843091553202132088888571) (172685263230065475420170485760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (15705633198200801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (269820723796977305344016384 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (2570410213750000 : Int) * (416244946993 : Int) * (269820723796977305344016384 : Int) = (66870016448289659359609375 : Int) * 15705633198200801 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS002G013082Y * q11EdgeS002G013082F00AtanValue.lo) = N3.frac (66870016448289659359609375) (269820723796977305344016384) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (172685263230065475420170485760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (269820723796977305344016384 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (172685263230065475420170485760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((31969141843091553202132088888571 : Int) * 269820723796977305344016384 + (66870016448289659359609375 : Int) * 172685263230065475420170485760000) * (172685263230065475420170485760000 : Int) = (74765952369996935192282088888571 : Int) * 172685263230065475420170485760000 * 269820723796977305344016384 := rfl
  have hBridge57 : ((q11EdgeS002G013082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G013082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS002G013082Y * q11EdgeS002G013082F00AtanValue.lo)) = N3.frac (74765952369996935192282088888571) (172685263230065475420170485760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((2339730322033 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (140707066481 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G013082F00LogValue.hi) - (1 : Rat)) = N3.frac (140707066481) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (78528165991004005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (172685263230065475420170485760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (227203527463653200949 : Int) * (140707066481 : Int) * (172685263230065475420170485760000 : Int) = (31969141843545960257059395290469 : Int) * 78528165991004005000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS002G013082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G013082F00LogValue.hi) - (1 : Rat))) = N3.frac (31969141843545960257059395290469) (172685263230065475420170485760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (15705633198200801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (539641447593954610688032768 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (2570410213750000 : Int) * (832489893987 : Int) * (539641447593954610688032768 : Int) = (133740032896739969357578125 : Int) * 15705633198200801 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS002G013082Y * q11EdgeS002G013082F00AtanValue.hi) = N3.frac (133740032896739969357578125) (539641447593954610688032768) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (172685263230065475420170485760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (539641447593954610688032768 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (172685263230065475420170485760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((31969141843545960257059395290469 : Int) * 539641447593954610688032768 + (133740032896739969357578125 : Int) * 172685263230065475420170485760000) * (172685263230065475420170485760000 : Int) = (74765952370502750451484395290469 : Int) * 172685263230065475420170485760000 * 539641447593954610688032768 := rfl
  have hBridge77 : ((q11EdgeS002G013082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G013082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS002G013082Y * q11EdgeS002G013082F00AtanValue.hi)) = N3.frac (74765952370502750451484395290469) (172685263230065475420170485760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (172685263230065475420170485760000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (476045450867 : Int) * 172685263230065475420170485760000 ≤ (74765952369996935192282088888571 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 115119241071493946416619738628096 rfl
  have hInt80 : (74765952369996935192282088888571 : Int) * 1099511627776 < ((476045450867 : Int)+1) * 172685263230065475420170485760000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 57566022158571529003550747131903 rfl
  have hBridge81 : (rdn ((q11EdgeS002G013082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G013082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS002G013082Y * q11EdgeS002G013082F00AtanValue.lo))) = N3.frac (476045450867) 1099511627776 := root129_rdn_cert (476045450867 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (172685263230065475420170485760000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((476045450871 : Int)-1) * 172685263230065475420170485760000 < (74765952370502750451484395290469 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 153213210380764795400483917266943 rfl
  have hInt84 : (74765952370502750451484395290469 : Int) * 1099511627776 ≤ (476045450871 : Int) * 172685263230065475420170485760000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19472052849300680019686568493056 rfl
  have hBridge85 : (rup ((q11EdgeS002G013082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G013082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS002G013082Y * q11EdgeS002G013082F00AtanValue.hi))) = N3.frac (476045450871) 1099511627776 := root129_rup_cert (476045450871 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G013082F00.g.lo = N3.frac (476045450867) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (476045450867 : Int) * 1099511627776 = (476045450867 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G013082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G013082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS002G013082Y * q11EdgeS002G013082F00AtanValue.lo))) = q11EdgeS002G013082F00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G013082F00.g.hi = N3.frac (476045450871) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (476045450871 : Int) * 1099511627776 = (476045450871 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G013082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G013082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS002G013082Y * q11EdgeS002G013082F00AtanValue.hi))) = q11EdgeS002G013082F00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G013082F00.l.lo = N3.frac (2339730322031) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (2339730322031 : Int) * 2199023255552 = (2339730322031 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G013082F00LogValue.lo) = q11EdgeS002G013082F00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G013082F00.l.hi = N3.frac (2339730322033) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (2339730322033 : Int) * 2199023255552 = (2339730322033 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G013082F00LogValue.hi) = q11EdgeS002G013082F00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G013082F00.a.lo = N3.frac (416244946993) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (416244946993 : Int) * 274877906944 = (416244946993 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS002G013082F00AtanValue.lo = q11EdgeS002G013082F00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G013082F00.a.hi = N3.frac (832489893987) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (832489893987 : Int) * 549755813888 = (832489893987 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS002G013082F00AtanValue.hi = q11EdgeS002G013082F00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G013082F00_exact : edge (q11EdgeS002G013082X + frequencyEdge 0) q11EdgeS002G013082Y = q11EdgeS002G013082F00 := by
  rw [q11EdgeS002G013082F00U_exact]
  exact q11EdgeS002G013082F00AtU_exact

end Li2Lean.P0.Q11Data
end
