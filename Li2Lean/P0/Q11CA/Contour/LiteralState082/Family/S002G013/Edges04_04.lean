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
def q11EdgeS002G013082P04U : Rat := ((129043319974898194699 : Rat) / 78528165991004005000)
def q11EdgeS002G013082P04LogArgument : Rat := ((16817353646817717429787384489369311700601 : Rat) / 6166672853910678022690587926040025000000)
def q11EdgeS002G013082P04AtanArgument : Rat := ((129043319974898194699 : Rat) / 12852051068750000000)
theorem q11EdgeS002G013082P04U_exact : q11EdgeS002G013082X - pinnedEdge 4 = q11EdgeS002G013082P04U := by
  have hBridge1 : q11EdgeS002G013082X = N3.frac (187939444468151198449) (78528165991004005000) := rfl
  have hBridge2 : pinnedEdge 4 = N3.frac (24) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (78528165991004005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (78528165991004005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((187939444468151198449 : Int) * 32 - (24 : Int) * 78528165991004005000) * (78528165991004005000 : Int) = (129043319974898194699 : Int) * 78528165991004005000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G013082X - pinnedEdge 4) = N3.frac (129043319974898194699) (78528165991004005000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G013082P04U = N3.frac (129043319974898194699) (78528165991004005000) := rfl
  have hInt9 : (78528165991004005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (78528165991004005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (129043319974898194699 : Int) * 78528165991004005000 = (129043319974898194699 : Int) * 78528165991004005000 := rfl
  have hBridge12 : (q11EdgeS002G013082X - pinnedEdge 4) = q11EdgeS002G013082P04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G013082P04LogArgument_exact : q11EdgeS002G013082P04U ^ 2 + q11EdgeS002G013082Y ^ 2 = q11EdgeS002G013082P04LogArgument := by
  have hBridge1 : q11EdgeS002G013082P04U = N3.frac (129043319974898194699) (78528165991004005000) := rfl
  have hInt2 : (78528165991004005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (78528165991004005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6166672853910678022690587926040025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (129043319974898194699 : Int) * (129043319974898194699 : Int) * (6166672853910678022690587926040025000000 : Int) = (16652178430143959412560821989369311700601 : Int) * 78528165991004005000 * 78528165991004005000 := rfl
  have hBridge6 : (q11EdgeS002G013082P04U * q11EdgeS002G013082P04U) = N3.frac (16652178430143959412560821989369311700601) (6166672853910678022690587926040025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G013082P04U ^ 2) = (q11EdgeS002G013082P04U * q11EdgeS002G013082P04U) := pow_two q11EdgeS002G013082P04U
  have hBridge8 : (q11EdgeS002G013082P04U ^ 2) = N3.frac (16652178430143959412560821989369311700601) (6166672853910678022690587926040025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((16652178430143959412560821989369311700601 : Int) * 246666914156427120907623517041601 + (6607008666950320689062500000000 : Int) * 6166672853910678022690587926040025000000) * (6166672853910678022690587926040025000000 : Int) = (16817353646817717429787384489369311700601 : Int) * 6166672853910678022690587926040025000000 * 246666914156427120907623517041601 := rfl
  have hBridge21 : ((q11EdgeS002G013082P04U ^ 2) + (q11EdgeS002G013082Y ^ 2)) = N3.frac (16817353646817717429787384489369311700601) (6166672853910678022690587926040025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G013082P04LogArgument = N3.frac (16817353646817717429787384489369311700601) (6166672853910678022690587926040025000000) := rfl
  have hInt23 : (6166672853910678022690587926040025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6166672853910678022690587926040025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (16817353646817717429787384489369311700601 : Int) * 6166672853910678022690587926040025000000 = (16817353646817717429787384489369311700601 : Int) * 6166672853910678022690587926040025000000 := rfl
  have hBridge26 : ((q11EdgeS002G013082P04U ^ 2) + (q11EdgeS002G013082Y ^ 2)) = q11EdgeS002G013082P04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G013082P04AtanArgument_exact : q11EdgeS002G013082P04U / q11EdgeS002G013082Y = q11EdgeS002G013082P04AtanArgument := by
  have hBridge1 : q11EdgeS002G013082P04U = N3.frac (129043319974898194699) (78528165991004005000) := rfl
  have hBridge2 : q11EdgeS002G013082Y = N3.frac (2570410213750000) (15705633198200801) := rfl
  have hInt3 : (78528165991004005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (15705633198200801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (12852051068750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (2570410213750000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (129043319974898194699 : Int) * 15705633198200801 * (12852051068750000000 : Int) = (129043319974898194699 : Int) * 78528165991004005000 * (2570410213750000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G013082P04U / q11EdgeS002G013082Y) = N3.frac (129043319974898194699) (12852051068750000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G013082P04AtanArgument = N3.frac (129043319974898194699) (12852051068750000000) := rfl
  have hInt10 : (12852051068750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (12852051068750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (129043319974898194699 : Int) * 12852051068750000000 = (129043319974898194699 : Int) * 12852051068750000000 := rfl
  have hBridge13 : (q11EdgeS002G013082P04U / q11EdgeS002G013082Y) = q11EdgeS002G013082P04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G013082P04LogK : Int := 2
def q11EdgeS002G013082P04LogDown : Rat := ((374814675619 : Rat) / 549755813888)
def q11EdgeS002G013082P04LogUp : Rat := ((749629351239 : Rat) / 1099511627776)
def q11EdgeS002G013082P04LogY : Rat := ((-174941138269 : Rat) / 924570489507)
theorem q11EdgeS002G013082P04LogK_exact : logRed q11EdgeS002G013082P04LogArgument = q11EdgeS002G013082P04LogK := by
  have hBridge1 : q11EdgeS002G013082P04LogArgument = N3.frac (16817353646817717429787384489369311700601) (6166672853910678022690587926040025000000) := rfl
  have hInt2 : (6166672853910678022690587926040025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-2075289307965364358240793272639137340599 : Int) * 16817353646817717429787384489369311700601 + (5659595545007755917451424592776129184690 : Int) * 6166672853910678022690587926040025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G013082P04LogArgument.num = (16817353646817717429787384489369311700601 : Int) ∧ q11EdgeS002G013082P04LogArgument.den = (6166672853910678022690587926040025000000 : Nat) := N3.canonical hInt2 (-2075289307965364358240793272639137340599) (5659595545007755917451424592776129184690) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 133 ≤ 16817353646817717429787384489369311700601 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (16817353646817717429787384489369311700601 : Nat) < 2 ^ (133 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 16817353646817717429787384489369311700601 = 133 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 132 ≤ 6166672853910678022690587926040025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (6166672853910678022690587926040025000000 : Nat) < 2 ^ (132 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 6166672853910678022690587926040025000000 = 132 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (6166672853910678022690587926040025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (12333345707821356045381175852080050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (16817353646817717429787384489369311700601 : Int) * 1 * (12333345707821356045381175852080050000000 : Int) = (16817353646817717429787384489369311700601 : Int) * 6166672853910678022690587926040025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS002G013082P04LogArgument / pow2z (1 : Int)) = N3.frac (16817353646817717429787384489369311700601) (12333345707821356045381175852080050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt40 : 0 < (12333345707821356045381175852080050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12333345707821356045381175852080049999999 rfl
  have hInt41 : (4 : Int) * 12333345707821356045381175852080050000000 < (16817353646817717429787384489369311700601 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1118678109167728107837450059787735101802 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS002G013082P04LogArgument / pow2z (1 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (133 : Int) - 132 = 1 := rfl
  have he : (Nat.log2 q11EdgeS002G013082P04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G013082P04LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 16817353646817717429787384489369311700601 : Int) - (Nat.log2 6166672853910678022690587926040025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS002G013082P04LogArgument (1) he hBridge42
theorem q11EdgeS002G013082P04LogDown_exact : rdn (q11EdgeS002G013082P04LogArgument / pow2z q11EdgeS002G013082P04LogK) = q11EdgeS002G013082P04LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G013082P04LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G013082P04LogK]
  have hBridge8 : pow2z q11EdgeS002G013082P04LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G013082P04LogArgument = N3.frac (16817353646817717429787384489369311700601) (6166672853910678022690587926040025000000) := rfl
  have hInt10 : (6166672853910678022690587926040025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (24666691415642712090762351704160100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (16817353646817717429787384489369311700601 : Int) * 1 * (24666691415642712090762351704160100000000 : Int) = (16817353646817717429787384489369311700601 : Int) * 6166672853910678022690587926040025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G013082P04LogArgument / pow2z q11EdgeS002G013082P04LogK) = N3.frac (16817353646817717429787384489369311700601) (24666691415642712090762351704160100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (24666691415642712090762351704160100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (749629351238 : Int) * 24666691415642712090762351704160100000000 ≤ (16817353646817717429787384489369311700601 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1008224181333828671307006863324467493376 rfl
  have hInt18 : (16817353646817717429787384489369311700601 : Int) * 1099511627776 < ((749629351238 : Int)+1) * 24666691415642712090762351704160100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23658467234308883419455344840835632506623 rfl
  have hBridge19 : (rdn (q11EdgeS002G013082P04LogArgument / pow2z q11EdgeS002G013082P04LogK)) = N3.frac (749629351238) 1099511627776 := root129_rdn_cert (749629351238 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G013082P04LogDown = N3.frac (374814675619) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (749629351238 : Int) * 549755813888 = (374814675619 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G013082P04LogArgument / pow2z q11EdgeS002G013082P04LogK)) = q11EdgeS002G013082P04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G013082P04LogUp_exact : rup (q11EdgeS002G013082P04LogArgument / pow2z q11EdgeS002G013082P04LogK) = q11EdgeS002G013082P04LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G013082P04LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G013082P04LogK]
  have hBridge8 : pow2z q11EdgeS002G013082P04LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G013082P04LogArgument = N3.frac (16817353646817717429787384489369311700601) (6166672853910678022690587926040025000000) := rfl
  have hInt10 : (6166672853910678022690587926040025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (24666691415642712090762351704160100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (16817353646817717429787384489369311700601 : Int) * 1 * (24666691415642712090762351704160100000000 : Int) = (16817353646817717429787384489369311700601 : Int) * 6166672853910678022690587926040025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G013082P04LogArgument / pow2z q11EdgeS002G013082P04LogK) = N3.frac (16817353646817717429787384489369311700601) (24666691415642712090762351704160100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (24666691415642712090762351704160100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((749629351239 : Int)-1) * 24666691415642712090762351704160100000000 < (16817353646817717429787384489369311700601 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1008224181333828671307006863324467493375 rfl
  have hInt18 : (16817353646817717429787384489369311700601 : Int) * 1099511627776 ≤ (749629351239 : Int) * 24666691415642712090762351704160100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 23658467234308883419455344840835632506624 rfl
  have hBridge19 : (rup (q11EdgeS002G013082P04LogArgument / pow2z q11EdgeS002G013082P04LogK)) = N3.frac (749629351239) 1099511627776 := root129_rup_cert (749629351239 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G013082P04LogUp = N3.frac (749629351239) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (749629351239 : Int) * 1099511627776 = (749629351239 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G013082P04LogArgument / pow2z q11EdgeS002G013082P04LogK)) = q11EdgeS002G013082P04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G013082P04LogY_exact : logCoordinate q11EdgeS002G013082P04LogDown = q11EdgeS002G013082P04LogY := by
  have hBridge1 : q11EdgeS002G013082P04LogDown = N3.frac (374814675619) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((374814675619 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-174941138269 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS002G013082P04LogDown - (1 : Rat)) = N3.frac (-174941138269) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((374814675619 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (924570489507 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS002G013082P04LogDown + (1 : Rat)) = N3.frac (924570489507) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (924570489507 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (924570489507 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-174941138269 : Int) * 549755813888 * (924570489507 : Int) = (-174941138269 : Int) * 549755813888 * (924570489507 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G013082P04LogDown - (1 : Rat)) / (q11EdgeS002G013082P04LogDown + (1 : Rat))) = N3.frac (-174941138269) (924570489507) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G013082P04LogDown = ((q11EdgeS002G013082P04LogDown - (1 : Rat)) / (q11EdgeS002G013082P04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G013082P04LogDown = N3.frac (-174941138269) (924570489507) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G013082P04LogY = N3.frac (-174941138269) (924570489507) := rfl
  have hInt23 : (924570489507 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (924570489507 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-174941138269 : Int) * 924570489507 = (-174941138269 : Int) * 924570489507 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G013082P04LogDown = q11EdgeS002G013082P04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G013082P04LogH0 : Rat := ((2823485106936660083065204087587004208355348215710770139874199402568543236499366084118264252414223360370310924116294351636 : Rat) / 2789462034724602089652202824274265230359162126219892891400240669769771720261593327503267789209855070869629117651694384855)
def q11EdgeS002G013082P04LogH1 : Rat := ((1111705184403584383813952278632865526160473161143280848627179682645113945764363851110850893291221 : Rat) / 3263175262019194168419041196920177749326399142439291838034065212820161482707126068118086097044895)
def q11EdgeS002G013082P04LogH2 : Rat := ((783550587737297212518284110584708263560172539272245424806853785912449696 : Rat) / 3817335621743037190482488043810034129628425268997007810910234436120162855)
def q11EdgeS002G013082P04LogH3 : Rat := ((131245586705560406676969173888898373399088430425 : Rat) / 893120968317918483904152336478540107352930673379)
def q11EdgeS002G013082P04LogH4 : Rat := ((119488593919370740184948 : Rat) / 1044792943415483285348171)
def q11EdgeS002G013082P04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G013082P04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G013082P04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G013082P04LogP1 : Rat := ((30604401858853376316361 : Rat) / 854830590067213597103049)
def q11EdgeS002G013082P04LogP2 : Rat := ((936629413138187995608751819534801869556282321 : Rat) / 730735337714660577739761002573350996925125096401)
def q11EdgeS002G013082P04LogP3 : Rat := ((28664982952503107661941012115582677703837825760468868654660727353881 : Rat) / 624654919921587903897134407168914675757378680381328550876220180456026649)
def q11EdgeS002G013082P04LogP4 : Rat := ((877274657555586451440439510917491228466417545500415516265861001253478609234365918657147041 : Rat) / 533974133784959045741297650405119995344319859671884118951028853006935515352075174782959543152801)
def q11EdgeS002G013082P04LogP5 : Rat := ((26848466160419149148445057826787201709393940728068916233952229352397549616605225057588400312752800083554111037801 : Rat) / 456457423864025796488542280335788855876953802472346109501857564144144463315533453591443820052521738869575673797549990249)
def q11EdgeS002G013082P04LogP6 : Rat := ((821681247667293779409372500365109571584815989858235896290746992808433330606272978860427890328449739120845635955706892928514588205762161 : Rat) / 390193768982245396769812819493936676035019916652506443745935595092850375927093914292873031837266903454000715484718406287449805151113944598169201)
theorem q11EdgeS002G013082P04LogH6_exact : hsum (q11EdgeS002G013082P04LogY ^ 2) 6 0 = q11EdgeS002G013082P04LogH6 := by
  have hBridge1 : q11EdgeS002G013082P04LogY = N3.frac (-174941138269) (924570489507) := rfl
  have hInt2 : (924570489507 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (924570489507 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (854830590067213597103049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-174941138269 : Int) * (-174941138269 : Int) * (854830590067213597103049 : Int) = (30604401858853376316361 : Int) * 924570489507 * 924570489507 := rfl
  have hBridge6 : (q11EdgeS002G013082P04LogY * q11EdgeS002G013082P04LogY) = N3.frac (30604401858853376316361) (854830590067213597103049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G013082P04LogY ^ 2) = (q11EdgeS002G013082P04LogY * q11EdgeS002G013082P04LogY) := pow_two q11EdgeS002G013082P04LogY
  have hBridge8 : (q11EdgeS002G013082P04LogY ^ 2) = N3.frac (30604401858853376316361) (854830590067213597103049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G013082P04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G013082P04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G013082P04LogH5_exact : hsum (q11EdgeS002G013082P04LogY ^ 2) 5 1 = q11EdgeS002G013082P04LogH5 := by
  have hBridge1 : q11EdgeS002G013082P04LogY = N3.frac (-174941138269) (924570489507) := rfl
  have hInt2 : (924570489507 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (924570489507 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (854830590067213597103049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-174941138269 : Int) * (-174941138269 : Int) * (854830590067213597103049 : Int) = (30604401858853376316361 : Int) * 924570489507 * 924570489507 := rfl
  have hBridge6 : (q11EdgeS002G013082P04LogY * q11EdgeS002G013082P04LogY) = N3.frac (30604401858853376316361) (854830590067213597103049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G013082P04LogY ^ 2) = (q11EdgeS002G013082P04LogY * q11EdgeS002G013082P04LogY) := pow_two q11EdgeS002G013082P04LogY
  have hBridge8 : (q11EdgeS002G013082P04LogY ^ 2) = N3.frac (30604401858853376316361) (854830590067213597103049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G013082P04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G013082P04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (854830590067213597103049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (30604401858853376316361 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 854830590067213597103049 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G013082P04LogY ^ 2) * q11EdgeS002G013082P04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G013082P04LogY ^ 2) * q11EdgeS002G013082P04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G013082P04LogY ^ 2) * q11EdgeS002G013082P04LogH6)) = q11EdgeS002G013082P04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G013082P04LogY ^ 2) 5 0 q11EdgeS002G013082P04LogH6 q11EdgeS002G013082P04LogH5 q11EdgeS002G013082P04LogH6_exact hBridge32
theorem q11EdgeS002G013082P04LogH4_exact : hsum (q11EdgeS002G013082P04LogY ^ 2) 4 2 = q11EdgeS002G013082P04LogH4 := by
  have hBridge1 : q11EdgeS002G013082P04LogY = N3.frac (-174941138269) (924570489507) := rfl
  have hInt2 : (924570489507 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (924570489507 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (854830590067213597103049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-174941138269 : Int) * (-174941138269 : Int) * (854830590067213597103049 : Int) = (30604401858853376316361 : Int) * 924570489507 * 924570489507 := rfl
  have hBridge6 : (q11EdgeS002G013082P04LogY * q11EdgeS002G013082P04LogY) = N3.frac (30604401858853376316361) (854830590067213597103049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G013082P04LogY ^ 2) = (q11EdgeS002G013082P04LogY * q11EdgeS002G013082P04LogY) := pow_two q11EdgeS002G013082P04LogY
  have hBridge8 : (q11EdgeS002G013082P04LogY ^ 2) = N3.frac (30604401858853376316361) (854830590067213597103049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G013082P04LogH4 = N3.frac (119488593919370740184948) (1044792943415483285348171) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G013082P04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (854830590067213597103049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9403136490739349568133539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (30604401858853376316361 : Int) * (1 : Int) * (9403136490739349568133539 : Int) = (30604401858853376316361 : Int) * 854830590067213597103049 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G013082P04LogY ^ 2) * q11EdgeS002G013082P04LogH5) = N3.frac (30604401858853376316361) (9403136490739349568133539) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9403136490739349568133539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1044792943415483285348171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 9403136490739349568133539 + (30604401858853376316361 : Int) * 9) * (1044792943415483285348171 : Int) = (119488593919370740184948 : Int) * 9 * 9403136490739349568133539 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G013082P04LogY ^ 2) * q11EdgeS002G013082P04LogH5)) = N3.frac (119488593919370740184948) (1044792943415483285348171) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1044792943415483285348171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1044792943415483285348171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (119488593919370740184948 : Int) * 1044792943415483285348171 = (119488593919370740184948 : Int) * 1044792943415483285348171 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G013082P04LogY ^ 2) * q11EdgeS002G013082P04LogH5)) = q11EdgeS002G013082P04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G013082P04LogY ^ 2) 4 1 q11EdgeS002G013082P04LogH5 q11EdgeS002G013082P04LogH4 q11EdgeS002G013082P04LogH5_exact hBridge32
theorem q11EdgeS002G013082P04LogH3_exact : hsum (q11EdgeS002G013082P04LogY ^ 2) 3 3 = q11EdgeS002G013082P04LogH3 := by
  have hBridge1 : q11EdgeS002G013082P04LogY = N3.frac (-174941138269) (924570489507) := rfl
  have hInt2 : (924570489507 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (924570489507 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (854830590067213597103049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-174941138269 : Int) * (-174941138269 : Int) * (854830590067213597103049 : Int) = (30604401858853376316361 : Int) * 924570489507 * 924570489507 := rfl
  have hBridge6 : (q11EdgeS002G013082P04LogY * q11EdgeS002G013082P04LogY) = N3.frac (30604401858853376316361) (854830590067213597103049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G013082P04LogY ^ 2) = (q11EdgeS002G013082P04LogY * q11EdgeS002G013082P04LogY) := pow_two q11EdgeS002G013082P04LogY
  have hBridge8 : (q11EdgeS002G013082P04LogY ^ 2) = N3.frac (30604401858853376316361) (854830590067213597103049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G013082P04LogH3 = N3.frac (131245586705560406676969173888898373399088430425) (893120968317918483904152336478540107352930673379) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G013082P04LogH4 = N3.frac (119488593919370740184948) (1044792943415483285348171) := rfl
  have hInt19 : (854830590067213597103049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1044792943415483285348171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (893120968317918483904152336478540107352930673379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (30604401858853376316361 : Int) * (119488593919370740184948 : Int) * (893120968317918483904152336478540107352930673379 : Int) = (3656876945857766119233125820535500920098334228 : Int) * 854830590067213597103049 * 1044792943415483285348171 := rfl
  have hBridge23 : ((q11EdgeS002G013082P04LogY ^ 2) * q11EdgeS002G013082P04LogH4) = N3.frac (3656876945857766119233125820535500920098334228) (893120968317918483904152336478540107352930673379) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (893120968317918483904152336478540107352930673379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (893120968317918483904152336478540107352930673379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 893120968317918483904152336478540107352930673379 + (3656876945857766119233125820535500920098334228 : Int) * 7) * (893120968317918483904152336478540107352930673379 : Int) = (131245586705560406676969173888898373399088430425 : Int) * 7 * 893120968317918483904152336478540107352930673379 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G013082P04LogY ^ 2) * q11EdgeS002G013082P04LogH4)) = N3.frac (131245586705560406676969173888898373399088430425) (893120968317918483904152336478540107352930673379) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (893120968317918483904152336478540107352930673379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (893120968317918483904152336478540107352930673379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (131245586705560406676969173888898373399088430425 : Int) * 893120968317918483904152336478540107352930673379 = (131245586705560406676969173888898373399088430425 : Int) * 893120968317918483904152336478540107352930673379 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G013082P04LogY ^ 2) * q11EdgeS002G013082P04LogH4)) = q11EdgeS002G013082P04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G013082P04LogY ^ 2) 3 2 q11EdgeS002G013082P04LogH4 q11EdgeS002G013082P04LogH3 q11EdgeS002G013082P04LogH4_exact hBridge32
theorem q11EdgeS002G013082P04LogH2_exact : hsum (q11EdgeS002G013082P04LogY ^ 2) 2 4 = q11EdgeS002G013082P04LogH2 := by
  have hBridge1 : q11EdgeS002G013082P04LogY = N3.frac (-174941138269) (924570489507) := rfl
  have hInt2 : (924570489507 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (924570489507 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (854830590067213597103049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-174941138269 : Int) * (-174941138269 : Int) * (854830590067213597103049 : Int) = (30604401858853376316361 : Int) * 924570489507 * 924570489507 := rfl
  have hBridge6 : (q11EdgeS002G013082P04LogY * q11EdgeS002G013082P04LogY) = N3.frac (30604401858853376316361) (854830590067213597103049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G013082P04LogY ^ 2) = (q11EdgeS002G013082P04LogY * q11EdgeS002G013082P04LogY) := pow_two q11EdgeS002G013082P04LogY
  have hBridge8 : (q11EdgeS002G013082P04LogY ^ 2) = N3.frac (30604401858853376316361) (854830590067213597103049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G013082P04LogH2 = N3.frac (783550587737297212518284110584708263560172539272245424806853785912449696) (3817335621743037190482488043810034129628425268997007810910234436120162855) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G013082P04LogH3 = N3.frac (131245586705560406676969173888898373399088430425) (893120968317918483904152336478540107352930673379) := rfl
  have hInt19 : (854830590067213597103049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (893120968317918483904152336478540107352930673379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (763467124348607438096497608762006825925685053799401562182046887224032571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (30604401858853376316361 : Int) * (131245586705560406676969173888898373399088430425 : Int) * (763467124348607438096497608762006825925685053799401562182046887224032571 : Int) = (4016692677737954884357300364540287526897497094568772524961379737683425 : Int) * 854830590067213597103049 * 893120968317918483904152336478540107352930673379 := rfl
  have hBridge23 : ((q11EdgeS002G013082P04LogY ^ 2) * q11EdgeS002G013082P04LogH3) = N3.frac (4016692677737954884357300364540287526897497094568772524961379737683425) (763467124348607438096497608762006825925685053799401562182046887224032571) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (763467124348607438096497608762006825925685053799401562182046887224032571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3817335621743037190482488043810034129628425268997007810910234436120162855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 763467124348607438096497608762006825925685053799401562182046887224032571 + (4016692677737954884357300364540287526897497094568772524961379737683425 : Int) * 5) * (3817335621743037190482488043810034129628425268997007810910234436120162855 : Int) = (783550587737297212518284110584708263560172539272245424806853785912449696 : Int) * 5 * 763467124348607438096497608762006825925685053799401562182046887224032571 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G013082P04LogY ^ 2) * q11EdgeS002G013082P04LogH3)) = N3.frac (783550587737297212518284110584708263560172539272245424806853785912449696) (3817335621743037190482488043810034129628425268997007810910234436120162855) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3817335621743037190482488043810034129628425268997007810910234436120162855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3817335621743037190482488043810034129628425268997007810910234436120162855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (783550587737297212518284110584708263560172539272245424806853785912449696 : Int) * 3817335621743037190482488043810034129628425268997007810910234436120162855 = (783550587737297212518284110584708263560172539272245424806853785912449696 : Int) * 3817335621743037190482488043810034129628425268997007810910234436120162855 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G013082P04LogY ^ 2) * q11EdgeS002G013082P04LogH3)) = q11EdgeS002G013082P04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G013082P04LogY ^ 2) 2 3 q11EdgeS002G013082P04LogH3 q11EdgeS002G013082P04LogH2 q11EdgeS002G013082P04LogH3_exact hBridge32
theorem q11EdgeS002G013082P04LogH1_exact : hsum (q11EdgeS002G013082P04LogY ^ 2) 1 5 = q11EdgeS002G013082P04LogH1 := by
  have hBridge1 : q11EdgeS002G013082P04LogY = N3.frac (-174941138269) (924570489507) := rfl
  have hInt2 : (924570489507 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (924570489507 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (854830590067213597103049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-174941138269 : Int) * (-174941138269 : Int) * (854830590067213597103049 : Int) = (30604401858853376316361 : Int) * 924570489507 * 924570489507 := rfl
  have hBridge6 : (q11EdgeS002G013082P04LogY * q11EdgeS002G013082P04LogY) = N3.frac (30604401858853376316361) (854830590067213597103049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G013082P04LogY ^ 2) = (q11EdgeS002G013082P04LogY * q11EdgeS002G013082P04LogY) := pow_two q11EdgeS002G013082P04LogY
  have hBridge8 : (q11EdgeS002G013082P04LogY ^ 2) = N3.frac (30604401858853376316361) (854830590067213597103049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G013082P04LogH1 = N3.frac (1111705184403584383813952278632865526160473161143280848627179682645113945764363851110850893291221) (3263175262019194168419041196920177749326399142439291838034065212820161482707126068118086097044895) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G013082P04LogH2 = N3.frac (783550587737297212518284110584708263560172539272245424806853785912449696) (3817335621743037190482488043810034129628425268997007810910234436120162855) := rfl
  have hInt19 : (854830590067213597103049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3817335621743037190482488043810034129628425268997007810910234436120162855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3263175262019194168419041196920177749326399142439291838034065212820161482707126068118086097044895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (30604401858853376316361 : Int) * (783550587737297212518284110584708263560172539272245424806853785912449696 : Int) * (3263175262019194168419041196920177749326399142439291838034065212820161482707126068118086097044895 : Int) = (23980097063852994340938546326139609718340113663516902615824611705060118195321828404822194276256 : Int) * 854830590067213597103049 * 3817335621743037190482488043810034129628425268997007810910234436120162855 := rfl
  have hBridge23 : ((q11EdgeS002G013082P04LogY ^ 2) * q11EdgeS002G013082P04LogH2) = N3.frac (23980097063852994340938546326139609718340113663516902615824611705060118195321828404822194276256) (3263175262019194168419041196920177749326399142439291838034065212820161482707126068118086097044895) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3263175262019194168419041196920177749326399142439291838034065212820161482707126068118086097044895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3263175262019194168419041196920177749326399142439291838034065212820161482707126068118086097044895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3263175262019194168419041196920177749326399142439291838034065212820161482707126068118086097044895 + (23980097063852994340938546326139609718340113663516902615824611705060118195321828404822194276256 : Int) * 3) * (3263175262019194168419041196920177749326399142439291838034065212820161482707126068118086097044895 : Int) = (1111705184403584383813952278632865526160473161143280848627179682645113945764363851110850893291221 : Int) * 3 * 3263175262019194168419041196920177749326399142439291838034065212820161482707126068118086097044895 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G013082P04LogY ^ 2) * q11EdgeS002G013082P04LogH2)) = N3.frac (1111705184403584383813952278632865526160473161143280848627179682645113945764363851110850893291221) (3263175262019194168419041196920177749326399142439291838034065212820161482707126068118086097044895) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3263175262019194168419041196920177749326399142439291838034065212820161482707126068118086097044895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3263175262019194168419041196920177749326399142439291838034065212820161482707126068118086097044895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1111705184403584383813952278632865526160473161143280848627179682645113945764363851110850893291221 : Int) * 3263175262019194168419041196920177749326399142439291838034065212820161482707126068118086097044895 = (1111705184403584383813952278632865526160473161143280848627179682645113945764363851110850893291221 : Int) * 3263175262019194168419041196920177749326399142439291838034065212820161482707126068118086097044895 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G013082P04LogY ^ 2) * q11EdgeS002G013082P04LogH2)) = q11EdgeS002G013082P04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G013082P04LogY ^ 2) 1 4 q11EdgeS002G013082P04LogH2 q11EdgeS002G013082P04LogH1 q11EdgeS002G013082P04LogH2_exact hBridge32
theorem q11EdgeS002G013082P04LogH0_exact : hsum (q11EdgeS002G013082P04LogY ^ 2) 0 6 = q11EdgeS002G013082P04LogH0 := by
  have hBridge1 : q11EdgeS002G013082P04LogY = N3.frac (-174941138269) (924570489507) := rfl
  have hInt2 : (924570489507 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (924570489507 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (854830590067213597103049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-174941138269 : Int) * (-174941138269 : Int) * (854830590067213597103049 : Int) = (30604401858853376316361 : Int) * 924570489507 * 924570489507 := rfl
  have hBridge6 : (q11EdgeS002G013082P04LogY * q11EdgeS002G013082P04LogY) = N3.frac (30604401858853376316361) (854830590067213597103049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G013082P04LogY ^ 2) = (q11EdgeS002G013082P04LogY * q11EdgeS002G013082P04LogY) := pow_two q11EdgeS002G013082P04LogY
  have hBridge8 : (q11EdgeS002G013082P04LogY ^ 2) = N3.frac (30604401858853376316361) (854830590067213597103049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G013082P04LogH0 = N3.frac (2823485106936660083065204087587004208355348215710770139874199402568543236499366084118264252414223360370310924116294351636) (2789462034724602089652202824274265230359162126219892891400240669769771720261593327503267789209855070869629117651694384855) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G013082P04LogH1 = N3.frac (1111705184403584383813952278632865526160473161143280848627179682645113945764363851110850893291221) (3263175262019194168419041196920177749326399142439291838034065212820161482707126068118086097044895) := rfl
  have hInt19 : (854830590067213597103049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3263175262019194168419041196920177749326399142439291838034065212820161482707126068118086097044895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2789462034724602089652202824274265230359162126219892891400240669769771720261593327503267789209855070869629117651694384855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (30604401858853376316361 : Int) * (1111705184403584383813952278632865526160473161143280848627179682645113945764363851110850893291221 : Int) * (2789462034724602089652202824274265230359162126219892891400240669769771720261593327503267789209855070869629117651694384855 : Int) = (34023072212057993413001263312738977996186089490877248473958732798771516237772756614996463204368289500681806464599966781 : Int) * 854830590067213597103049 * 3263175262019194168419041196920177749326399142439291838034065212820161482707126068118086097044895 := rfl
  have hBridge23 : ((q11EdgeS002G013082P04LogY ^ 2) * q11EdgeS002G013082P04LogH1) = N3.frac (34023072212057993413001263312738977996186089490877248473958732798771516237772756614996463204368289500681806464599966781) (2789462034724602089652202824274265230359162126219892891400240669769771720261593327503267789209855070869629117651694384855) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2789462034724602089652202824274265230359162126219892891400240669769771720261593327503267789209855070869629117651694384855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2789462034724602089652202824274265230359162126219892891400240669769771720261593327503267789209855070869629117651694384855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2789462034724602089652202824274265230359162126219892891400240669769771720261593327503267789209855070869629117651694384855 + (34023072212057993413001263312738977996186089490877248473958732798771516237772756614996463204368289500681806464599966781 : Int) * 1) * (2789462034724602089652202824274265230359162126219892891400240669769771720261593327503267789209855070869629117651694384855 : Int) = (2823485106936660083065204087587004208355348215710770139874199402568543236499366084118264252414223360370310924116294351636 : Int) * 1 * 2789462034724602089652202824274265230359162126219892891400240669769771720261593327503267789209855070869629117651694384855 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G013082P04LogY ^ 2) * q11EdgeS002G013082P04LogH1)) = N3.frac (2823485106936660083065204087587004208355348215710770139874199402568543236499366084118264252414223360370310924116294351636) (2789462034724602089652202824274265230359162126219892891400240669769771720261593327503267789209855070869629117651694384855) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2789462034724602089652202824274265230359162126219892891400240669769771720261593327503267789209855070869629117651694384855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2789462034724602089652202824274265230359162126219892891400240669769771720261593327503267789209855070869629117651694384855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2823485106936660083065204087587004208355348215710770139874199402568543236499366084118264252414223360370310924116294351636 : Int) * 2789462034724602089652202824274265230359162126219892891400240669769771720261593327503267789209855070869629117651694384855 = (2823485106936660083065204087587004208355348215710770139874199402568543236499366084118264252414223360370310924116294351636 : Int) * 2789462034724602089652202824274265230359162126219892891400240669769771720261593327503267789209855070869629117651694384855 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G013082P04LogY ^ 2) * q11EdgeS002G013082P04LogH1)) = q11EdgeS002G013082P04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G013082P04LogY ^ 2) 0 5 q11EdgeS002G013082P04LogH1 q11EdgeS002G013082P04LogH0 q11EdgeS002G013082P04LogH1_exact hBridge32
theorem q11EdgeS002G013082P04LogP0_exact : (q11EdgeS002G013082P04LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G013082P04LogP0 := by
  have hBridge1 : q11EdgeS002G013082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G013082P04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G013082P04LogP1_exact : (q11EdgeS002G013082P04LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G013082P04LogP1 := by
  have hBridge1 : q11EdgeS002G013082P04LogP1 = N3.frac (30604401858853376316361) (854830590067213597103049) := rfl
  have hBridge2 : q11EdgeS002G013082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G013082P04LogY = N3.frac (-174941138269) (924570489507) := rfl
  have hInt4 : (924570489507 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (924570489507 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (854830590067213597103049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-174941138269 : Int) * (-174941138269 : Int) * (854830590067213597103049 : Int) = (30604401858853376316361 : Int) * 924570489507 * 924570489507 := rfl
  have hBridge8 : (q11EdgeS002G013082P04LogY * q11EdgeS002G013082P04LogY) = N3.frac (30604401858853376316361) (854830590067213597103049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G013082P04LogY ^ 2) = (q11EdgeS002G013082P04LogY * q11EdgeS002G013082P04LogY) := pow_two q11EdgeS002G013082P04LogY
  have hBridge10 : (q11EdgeS002G013082P04LogY ^ 2) = N3.frac (30604401858853376316361) (854830590067213597103049) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (854830590067213597103049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (854830590067213597103049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (30604401858853376316361 : Int) * (854830590067213597103049 : Int) = (30604401858853376316361 : Int) * 1 * 854830590067213597103049 := rfl
  have hBridge15 : (q11EdgeS002G013082P04LogP0 * (q11EdgeS002G013082P04LogY ^ 2)) = N3.frac (30604401858853376316361) (854830590067213597103049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (854830590067213597103049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (854830590067213597103049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (30604401858853376316361 : Int) * 854830590067213597103049 = (30604401858853376316361 : Int) * 854830590067213597103049 := rfl
  have hBridge19 : (q11EdgeS002G013082P04LogP0 * (q11EdgeS002G013082P04LogY ^ 2)) = q11EdgeS002G013082P04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G013082P04LogY ^ 2) 0 q11EdgeS002G013082P04LogP0 q11EdgeS002G013082P04LogP1 q11EdgeS002G013082P04LogP0_exact hBridge19
theorem q11EdgeS002G013082P04LogP2_exact : (q11EdgeS002G013082P04LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G013082P04LogP2 := by
  have hBridge1 : q11EdgeS002G013082P04LogP2 = N3.frac (936629413138187995608751819534801869556282321) (730735337714660577739761002573350996925125096401) := rfl
  have hBridge2 : q11EdgeS002G013082P04LogP1 = N3.frac (30604401858853376316361) (854830590067213597103049) := rfl
  have hBridge3 : q11EdgeS002G013082P04LogY = N3.frac (-174941138269) (924570489507) := rfl
  have hInt4 : (924570489507 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (924570489507 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (854830590067213597103049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-174941138269 : Int) * (-174941138269 : Int) * (854830590067213597103049 : Int) = (30604401858853376316361 : Int) * 924570489507 * 924570489507 := rfl
  have hBridge8 : (q11EdgeS002G013082P04LogY * q11EdgeS002G013082P04LogY) = N3.frac (30604401858853376316361) (854830590067213597103049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G013082P04LogY ^ 2) = (q11EdgeS002G013082P04LogY * q11EdgeS002G013082P04LogY) := pow_two q11EdgeS002G013082P04LogY
  have hBridge10 : (q11EdgeS002G013082P04LogY ^ 2) = N3.frac (30604401858853376316361) (854830590067213597103049) := hBridge9.trans hBridge8
  have hInt11 : (854830590067213597103049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (854830590067213597103049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (730735337714660577739761002573350996925125096401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (30604401858853376316361 : Int) * (30604401858853376316361 : Int) * (730735337714660577739761002573350996925125096401 : Int) = (936629413138187995608751819534801869556282321 : Int) * 854830590067213597103049 * 854830590067213597103049 := rfl
  have hBridge15 : (q11EdgeS002G013082P04LogP1 * (q11EdgeS002G013082P04LogY ^ 2)) = N3.frac (936629413138187995608751819534801869556282321) (730735337714660577739761002573350996925125096401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (730735337714660577739761002573350996925125096401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (730735337714660577739761002573350996925125096401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (936629413138187995608751819534801869556282321 : Int) * 730735337714660577739761002573350996925125096401 = (936629413138187995608751819534801869556282321 : Int) * 730735337714660577739761002573350996925125096401 := rfl
  have hBridge19 : (q11EdgeS002G013082P04LogP1 * (q11EdgeS002G013082P04LogY ^ 2)) = q11EdgeS002G013082P04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G013082P04LogY ^ 2) 1 q11EdgeS002G013082P04LogP1 q11EdgeS002G013082P04LogP2 q11EdgeS002G013082P04LogP1_exact hBridge19
theorem q11EdgeS002G013082P04LogP3_exact : (q11EdgeS002G013082P04LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G013082P04LogP3 := by
  have hBridge1 : q11EdgeS002G013082P04LogP3 = N3.frac (28664982952503107661941012115582677703837825760468868654660727353881) (624654919921587903897134407168914675757378680381328550876220180456026649) := rfl
  have hBridge2 : q11EdgeS002G013082P04LogP2 = N3.frac (936629413138187995608751819534801869556282321) (730735337714660577739761002573350996925125096401) := rfl
  have hBridge3 : q11EdgeS002G013082P04LogY = N3.frac (-174941138269) (924570489507) := rfl
  have hInt4 : (924570489507 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (924570489507 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (854830590067213597103049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-174941138269 : Int) * (-174941138269 : Int) * (854830590067213597103049 : Int) = (30604401858853376316361 : Int) * 924570489507 * 924570489507 := rfl
  have hBridge8 : (q11EdgeS002G013082P04LogY * q11EdgeS002G013082P04LogY) = N3.frac (30604401858853376316361) (854830590067213597103049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G013082P04LogY ^ 2) = (q11EdgeS002G013082P04LogY * q11EdgeS002G013082P04LogY) := pow_two q11EdgeS002G013082P04LogY
  have hBridge10 : (q11EdgeS002G013082P04LogY ^ 2) = N3.frac (30604401858853376316361) (854830590067213597103049) := hBridge9.trans hBridge8
  have hInt11 : (730735337714660577739761002573350996925125096401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (854830590067213597103049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (624654919921587903897134407168914675757378680381328550876220180456026649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (936629413138187995608751819534801869556282321 : Int) * (30604401858853376316361 : Int) * (624654919921587903897134407168914675757378680381328550876220180456026649 : Int) = (28664982952503107661941012115582677703837825760468868654660727353881 : Int) * 730735337714660577739761002573350996925125096401 * 854830590067213597103049 := rfl
  have hBridge15 : (q11EdgeS002G013082P04LogP2 * (q11EdgeS002G013082P04LogY ^ 2)) = N3.frac (28664982952503107661941012115582677703837825760468868654660727353881) (624654919921587903897134407168914675757378680381328550876220180456026649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (624654919921587903897134407168914675757378680381328550876220180456026649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (624654919921587903897134407168914675757378680381328550876220180456026649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (28664982952503107661941012115582677703837825760468868654660727353881 : Int) * 624654919921587903897134407168914675757378680381328550876220180456026649 = (28664982952503107661941012115582677703837825760468868654660727353881 : Int) * 624654919921587903897134407168914675757378680381328550876220180456026649 := rfl
  have hBridge19 : (q11EdgeS002G013082P04LogP2 * (q11EdgeS002G013082P04LogY ^ 2)) = q11EdgeS002G013082P04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G013082P04LogY ^ 2) 2 q11EdgeS002G013082P04LogP2 q11EdgeS002G013082P04LogP3 q11EdgeS002G013082P04LogP2_exact hBridge19
theorem q11EdgeS002G013082P04LogP4_exact : (q11EdgeS002G013082P04LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G013082P04LogP4 := by
  have hBridge1 : q11EdgeS002G013082P04LogP4 = N3.frac (877274657555586451440439510917491228466417545500415516265861001253478609234365918657147041) (533974133784959045741297650405119995344319859671884118951028853006935515352075174782959543152801) := rfl
  have hBridge2 : q11EdgeS002G013082P04LogP3 = N3.frac (28664982952503107661941012115582677703837825760468868654660727353881) (624654919921587903897134407168914675757378680381328550876220180456026649) := rfl
  have hBridge3 : q11EdgeS002G013082P04LogY = N3.frac (-174941138269) (924570489507) := rfl
  have hInt4 : (924570489507 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (924570489507 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (854830590067213597103049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-174941138269 : Int) * (-174941138269 : Int) * (854830590067213597103049 : Int) = (30604401858853376316361 : Int) * 924570489507 * 924570489507 := rfl
  have hBridge8 : (q11EdgeS002G013082P04LogY * q11EdgeS002G013082P04LogY) = N3.frac (30604401858853376316361) (854830590067213597103049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G013082P04LogY ^ 2) = (q11EdgeS002G013082P04LogY * q11EdgeS002G013082P04LogY) := pow_two q11EdgeS002G013082P04LogY
  have hBridge10 : (q11EdgeS002G013082P04LogY ^ 2) = N3.frac (30604401858853376316361) (854830590067213597103049) := hBridge9.trans hBridge8
  have hInt11 : (624654919921587903897134407168914675757378680381328550876220180456026649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (854830590067213597103049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (533974133784959045741297650405119995344319859671884118951028853006935515352075174782959543152801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (28664982952503107661941012115582677703837825760468868654660727353881 : Int) * (30604401858853376316361 : Int) * (533974133784959045741297650405119995344319859671884118951028853006935515352075174782959543152801 : Int) = (877274657555586451440439510917491228466417545500415516265861001253478609234365918657147041 : Int) * 624654919921587903897134407168914675757378680381328550876220180456026649 * 854830590067213597103049 := rfl
  have hBridge15 : (q11EdgeS002G013082P04LogP3 * (q11EdgeS002G013082P04LogY ^ 2)) = N3.frac (877274657555586451440439510917491228466417545500415516265861001253478609234365918657147041) (533974133784959045741297650405119995344319859671884118951028853006935515352075174782959543152801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (533974133784959045741297650405119995344319859671884118951028853006935515352075174782959543152801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (533974133784959045741297650405119995344319859671884118951028853006935515352075174782959543152801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (877274657555586451440439510917491228466417545500415516265861001253478609234365918657147041 : Int) * 533974133784959045741297650405119995344319859671884118951028853006935515352075174782959543152801 = (877274657555586451440439510917491228466417545500415516265861001253478609234365918657147041 : Int) * 533974133784959045741297650405119995344319859671884118951028853006935515352075174782959543152801 := rfl
  have hBridge19 : (q11EdgeS002G013082P04LogP3 * (q11EdgeS002G013082P04LogY ^ 2)) = q11EdgeS002G013082P04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G013082P04LogY ^ 2) 3 q11EdgeS002G013082P04LogP3 q11EdgeS002G013082P04LogP4 q11EdgeS002G013082P04LogP3_exact hBridge19
theorem q11EdgeS002G013082P04LogP5_exact : (q11EdgeS002G013082P04LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G013082P04LogP5 := by
  have hBridge1 : q11EdgeS002G013082P04LogP5 = N3.frac (26848466160419149148445057826787201709393940728068916233952229352397549616605225057588400312752800083554111037801) (456457423864025796488542280335788855876953802472346109501857564144144463315533453591443820052521738869575673797549990249) := rfl
  have hBridge2 : q11EdgeS002G013082P04LogP4 = N3.frac (877274657555586451440439510917491228466417545500415516265861001253478609234365918657147041) (533974133784959045741297650405119995344319859671884118951028853006935515352075174782959543152801) := rfl
  have hBridge3 : q11EdgeS002G013082P04LogY = N3.frac (-174941138269) (924570489507) := rfl
  have hInt4 : (924570489507 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (924570489507 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (854830590067213597103049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-174941138269 : Int) * (-174941138269 : Int) * (854830590067213597103049 : Int) = (30604401858853376316361 : Int) * 924570489507 * 924570489507 := rfl
  have hBridge8 : (q11EdgeS002G013082P04LogY * q11EdgeS002G013082P04LogY) = N3.frac (30604401858853376316361) (854830590067213597103049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G013082P04LogY ^ 2) = (q11EdgeS002G013082P04LogY * q11EdgeS002G013082P04LogY) := pow_two q11EdgeS002G013082P04LogY
  have hBridge10 : (q11EdgeS002G013082P04LogY ^ 2) = N3.frac (30604401858853376316361) (854830590067213597103049) := hBridge9.trans hBridge8
  have hInt11 : (533974133784959045741297650405119995344319859671884118951028853006935515352075174782959543152801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (854830590067213597103049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (456457423864025796488542280335788855876953802472346109501857564144144463315533453591443820052521738869575673797549990249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (877274657555586451440439510917491228466417545500415516265861001253478609234365918657147041 : Int) * (30604401858853376316361 : Int) * (456457423864025796488542280335788855876953802472346109501857564144144463315533453591443820052521738869575673797549990249 : Int) = (26848466160419149148445057826787201709393940728068916233952229352397549616605225057588400312752800083554111037801 : Int) * 533974133784959045741297650405119995344319859671884118951028853006935515352075174782959543152801 * 854830590067213597103049 := rfl
  have hBridge15 : (q11EdgeS002G013082P04LogP4 * (q11EdgeS002G013082P04LogY ^ 2)) = N3.frac (26848466160419149148445057826787201709393940728068916233952229352397549616605225057588400312752800083554111037801) (456457423864025796488542280335788855876953802472346109501857564144144463315533453591443820052521738869575673797549990249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (456457423864025796488542280335788855876953802472346109501857564144144463315533453591443820052521738869575673797549990249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (456457423864025796488542280335788855876953802472346109501857564144144463315533453591443820052521738869575673797549990249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (26848466160419149148445057826787201709393940728068916233952229352397549616605225057588400312752800083554111037801 : Int) * 456457423864025796488542280335788855876953802472346109501857564144144463315533453591443820052521738869575673797549990249 = (26848466160419149148445057826787201709393940728068916233952229352397549616605225057588400312752800083554111037801 : Int) * 456457423864025796488542280335788855876953802472346109501857564144144463315533453591443820052521738869575673797549990249 := rfl
  have hBridge19 : (q11EdgeS002G013082P04LogP4 * (q11EdgeS002G013082P04LogY ^ 2)) = q11EdgeS002G013082P04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G013082P04LogY ^ 2) 4 q11EdgeS002G013082P04LogP4 q11EdgeS002G013082P04LogP5 q11EdgeS002G013082P04LogP4_exact hBridge19
theorem q11EdgeS002G013082P04LogP6_exact : (q11EdgeS002G013082P04LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G013082P04LogP6 := by
  have hBridge1 : q11EdgeS002G013082P04LogP6 = N3.frac (821681247667293779409372500365109571584815989858235896290746992808433330606272978860427890328449739120845635955706892928514588205762161) (390193768982245396769812819493936676035019916652506443745935595092850375927093914292873031837266903454000715484718406287449805151113944598169201) := rfl
  have hBridge2 : q11EdgeS002G013082P04LogP5 = N3.frac (26848466160419149148445057826787201709393940728068916233952229352397549616605225057588400312752800083554111037801) (456457423864025796488542280335788855876953802472346109501857564144144463315533453591443820052521738869575673797549990249) := rfl
  have hBridge3 : q11EdgeS002G013082P04LogY = N3.frac (-174941138269) (924570489507) := rfl
  have hInt4 : (924570489507 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (924570489507 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (854830590067213597103049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-174941138269 : Int) * (-174941138269 : Int) * (854830590067213597103049 : Int) = (30604401858853376316361 : Int) * 924570489507 * 924570489507 := rfl
  have hBridge8 : (q11EdgeS002G013082P04LogY * q11EdgeS002G013082P04LogY) = N3.frac (30604401858853376316361) (854830590067213597103049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G013082P04LogY ^ 2) = (q11EdgeS002G013082P04LogY * q11EdgeS002G013082P04LogY) := pow_two q11EdgeS002G013082P04LogY
  have hBridge10 : (q11EdgeS002G013082P04LogY ^ 2) = N3.frac (30604401858853376316361) (854830590067213597103049) := hBridge9.trans hBridge8
  have hInt11 : (456457423864025796488542280335788855876953802472346109501857564144144463315533453591443820052521738869575673797549990249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (854830590067213597103049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (390193768982245396769812819493936676035019916652506443745935595092850375927093914292873031837266903454000715484718406287449805151113944598169201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (26848466160419149148445057826787201709393940728068916233952229352397549616605225057588400312752800083554111037801 : Int) * (30604401858853376316361 : Int) * (390193768982245396769812819493936676035019916652506443745935595092850375927093914292873031837266903454000715484718406287449805151113944598169201 : Int) = (821681247667293779409372500365109571584815989858235896290746992808433330606272978860427890328449739120845635955706892928514588205762161 : Int) * 456457423864025796488542280335788855876953802472346109501857564144144463315533453591443820052521738869575673797549990249 * 854830590067213597103049 := rfl
  have hBridge15 : (q11EdgeS002G013082P04LogP5 * (q11EdgeS002G013082P04LogY ^ 2)) = N3.frac (821681247667293779409372500365109571584815989858235896290746992808433330606272978860427890328449739120845635955706892928514588205762161) (390193768982245396769812819493936676035019916652506443745935595092850375927093914292873031837266903454000715484718406287449805151113944598169201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (390193768982245396769812819493936676035019916652506443745935595092850375927093914292873031837266903454000715484718406287449805151113944598169201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (390193768982245396769812819493936676035019916652506443745935595092850375927093914292873031837266903454000715484718406287449805151113944598169201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (821681247667293779409372500365109571584815989858235896290746992808433330606272978860427890328449739120845635955706892928514588205762161 : Int) * 390193768982245396769812819493936676035019916652506443745935595092850375927093914292873031837266903454000715484718406287449805151113944598169201 = (821681247667293779409372500365109571584815989858235896290746992808433330606272978860427890328449739120845635955706892928514588205762161 : Int) * 390193768982245396769812819493936676035019916652506443745935595092850375927093914292873031837266903454000715484718406287449805151113944598169201 := rfl
  have hBridge19 : (q11EdgeS002G013082P04LogP5 * (q11EdgeS002G013082P04LogY ^ 2)) = q11EdgeS002G013082P04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G013082P04LogY ^ 2) 5 q11EdgeS002G013082P04LogP5 q11EdgeS002G013082P04LogP6 q11EdgeS002G013082P04LogP5_exact hBridge19
def q11EdgeS002G013082P04LogPositive : QI := ⟨((137885885835 : Rat) / 137438953472), ((275771772125 : Rat) / 274877906944)⟩
theorem q11EdgeS002G013082P04LogPositive_exact : logPos q11EdgeS002G013082P04LogArgument q11EdgeS002G013082P04LogK = q11EdgeS002G013082P04LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G013082P04LogArgument q11EdgeS002G013082P04LogK q11EdgeS002G013082P04LogDown q11EdgeS002G013082P04LogUp q11EdgeS002G013082P04LogY q11EdgeS002G013082P04LogH0 q11EdgeS002G013082P04LogP6 q11EdgeS002G013082P04LogPositive
    q11EdgeS002G013082P04LogDown_exact q11EdgeS002G013082P04LogUp_exact q11EdgeS002G013082P04LogY_exact q11EdgeS002G013082P04LogH0_exact q11EdgeS002G013082P04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G013082P04LogDown = N3.frac (374814675619) (549755813888) := rfl
  have hBridge5 : q11EdgeS002G013082P04LogUp = N3.frac (749629351239) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G013082P04LogY = N3.frac (-174941138269) (924570489507) := rfl
  have hBridge7 : q11EdgeS002G013082P04LogH0 = N3.frac (2823485106936660083065204087587004208355348215710770139874199402568543236499366084118264252414223360370310924116294351636) (2789462034724602089652202824274265230359162126219892891400240669769771720261593327503267789209855070869629117651694384855) := rfl
  have hBridge8 : q11EdgeS002G013082P04LogP6 = N3.frac (821681247667293779409372500365109571584815989858235896290746992808433330606272978860427890328449739120845635955706892928514588205762161) (390193768982245396769812819493936676035019916652506443745935595092850375927093914292873031837266903454000715484718406287449805151113944598169201) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (374814675619 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 374814675618 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G013082P04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (924570489507 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 924570489506 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-174941138269 : Int) * 1 < (0 : Int) * 924570489507 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 174941138268 rfl
  have hBridge16 : q11EdgeS002G013082P04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G013082P04LogY) = N3.frac (174941138269) (924570489507) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-174941138269) (924570489507))
  have hInt18 : (924570489507 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2789462034724602089652202824274265230359162126219892891400240669769771720261593327503267789209855070869629117651694384855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2579054278906517585965532264620105306055920644461501290123030106706647376393906812901461266011861395622459169486767571733350597216485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-174941138269 : Int) * (2823485106936660083065204087587004208355348215710770139874199402568543236499366084118264252414223360370310924116294351636 : Int) * (2579054278906517585965532264620105306055920644461501290123030106706647376393906812901461266011861395622459169486767571733350597216485 : Int) = (-493943698493068502616562893629262089781377857290300277152208787950420716086340369652582351529876565948792378418349816805457182358084 : Int) * 924570489507 * 2789462034724602089652202824274265230359162126219892891400240669769771720261593327503267789209855070869629117651694384855 := rfl
  have hBridge22 : (q11EdgeS002G013082P04LogY * q11EdgeS002G013082P04LogH0) = N3.frac (-493943698493068502616562893629262089781377857290300277152208787950420716086340369652582351529876565948792378418349816805457182358084) (2579054278906517585965532264620105306055920644461501290123030106706647376393906812901461266011861395622459169486767571733350597216485) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2579054278906517585965532264620105306055920644461501290123030106706647376393906812901461266011861395622459169486767571733350597216485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2579054278906517585965532264620105306055920644461501290123030106706647376393906812901461266011861395622459169486767571733350597216485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-493943698493068502616562893629262089781377857290300277152208787950420716086340369652582351529876565948792378418349816805457182358084 : Int) * (2579054278906517585965532264620105306055920644461501290123030106706647376393906812901461266011861395622459169486767571733350597216485 : Int) = (-987887396986137005233125787258524179562755714580600554304417575900841432172680739305164703059753131897584756836699633610914364716168 : Int) * 1 * 2579054278906517585965532264620105306055920644461501290123030106706647376393906812901461266011861395622459169486767571733350597216485 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G013082P04LogY * q11EdgeS002G013082P04LogH0)) = N3.frac (-987887396986137005233125787258524179562755714580600554304417575900841432172680739305164703059753131897584756836699633610914364716168) (2579054278906517585965532264620105306055920644461501290123030106706647376393906812901461266011861395622459169486767571733350597216485) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (924570489507 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (390193768982245396769812819493936676035019916652506443745935595092850375927093914292873031837266903454000715484718406287449805151113944598169201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (360761643990495899683463275120272864580158840213902223512651431896692019186822189281722322807181056491475550573234331679240372899257189863462976584581073907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (174941138269 : Int) * (821681247667293779409372500365109571584815989858235896290746992808433330606272978860427890328449739120845635955706892928514588205762161 : Int) * (360761643990495899683463275120272864580158840213902223512651431896692019186822189281722322807181056491475550573234331679240372899257189863462976584581073907 : Int) = (143745852761208474772698619740898886545954647542711747641418713894196083918860190793580629614453293635956834899932557515443648908087834830029239309 : Int) * 924570489507 * 390193768982245396769812819493936676035019916652506443745935595092850375927093914292873031837266903454000715484718406287449805151113944598169201 := rfl
  have hBridge32 : ((-q11EdgeS002G013082P04LogY) * q11EdgeS002G013082P04LogP6) = N3.frac (143745852761208474772698619740898886545954647542711747641418713894196083918860190793580629614453293635956834899932557515443648908087834830029239309) (360761643990495899683463275120272864580158840213902223512651431896692019186822189281722322807181056491475550573234331679240372899257189863462976584581073907) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (924570489507 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (924570489507 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (854830590067213597103049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-174941138269 : Int) * (-174941138269 : Int) * (854830590067213597103049 : Int) = (30604401858853376316361 : Int) * 924570489507 * 924570489507 := rfl
  have hBridge37 : (q11EdgeS002G013082P04LogY * q11EdgeS002G013082P04LogY) = N3.frac (30604401858853376316361) (854830590067213597103049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G013082P04LogY ^ 2) = (q11EdgeS002G013082P04LogY * q11EdgeS002G013082P04LogY) := pow_two q11EdgeS002G013082P04LogY
  have hBridge39 : (q11EdgeS002G013082P04LogY ^ 2) = N3.frac (30604401858853376316361) (854830590067213597103049) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (854830590067213597103049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (854830590067213597103049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 854830590067213597103049 - (30604401858853376316361 : Int) * 1) * (854830590067213597103049 : Int) = (824226188208360220786688 : Int) * 1 * 854830590067213597103049 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G013082P04LogY ^ 2)) = N3.frac (824226188208360220786688) (854830590067213597103049) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (360761643990495899683463275120272864580158840213902223512651431896692019186822189281722322807181056491475550573234331679240372899257189863462976584581073907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (854830590067213597103049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (347845758134004019179678661211273626850799402294127671584985945733718363181220008581077671330135417507348130672821741685066492255369051890671615484503261184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (824226188208360220786688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (143745852761208474772698619740898886545954647542711747641418713894196083918860190793580629614453293635956834899932557515443648908087834830029239309 : Int) * 854830590067213597103049 * (347845758134004019179678661211273626850799402294127671584985945733718363181220008581077671330135417507348130672821741685066492255369051890671615484503261184 : Int) = (143745852761208474772698619740898886545954647542711747641418713894196083918860190793580629614453293635956834899932557515443648908087834830029239309 : Int) * 360761643990495899683463275120272864580158840213902223512651431896692019186822189281722322807181056491475550573234331679240372899257189863462976584581073907 * (824226188208360220786688 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G013082P04LogY) * q11EdgeS002G013082P04LogP6) / ((1 : Rat) - (q11EdgeS002G013082P04LogY ^ 2))) = N3.frac (143745852761208474772698619740898886545954647542711747641418713894196083918860190793580629614453293635956834899932557515443648908087834830029239309) (347845758134004019179678661211273626850799402294127671584985945733718363181220008581077671330135417507348130672821741685066492255369051890671615484503261184) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (347845758134004019179678661211273626850799402294127671584985945733718363181220008581077671330135417507348130672821741685066492255369051890671615484503261184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (173922879067002009589839330605636813425399701147063835792492972866859181590610004290538835665067708753674065336410870842533246127684525945335807742251630592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (143745852761208474772698619740898886545954647542711747641418713894196083918860190793580629614453293635956834899932557515443648908087834830029239309 : Int) * (173922879067002009589839330605636813425399701147063835792492972866859181590610004290538835665067708753674065336410870842533246127684525945335807742251630592 : Int) = (143745852761208474772698619740898886545954647542711747641418713894196083918860190793580629614453293635956834899932557515443648908087834830029239309 : Int) * 1 * 347845758134004019179678661211273626850799402294127671584985945733718363181220008581077671330135417507348130672821741685066492255369051890671615484503261184 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G013082P04LogY) * q11EdgeS002G013082P04LogP6) / ((1 : Rat) - (q11EdgeS002G013082P04LogY ^ 2)))) = N3.frac (143745852761208474772698619740898886545954647542711747641418713894196083918860190793580629614453293635956834899932557515443648908087834830029239309) (173922879067002009589839330605636813425399701147063835792492972866859181590610004290538835665067708753674065336410870842533246127684525945335807742251630592) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS002G013082P04LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS002G013082P04LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS002G013082P04LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G013082P04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((749629351239 : Int) * 549755813888 - (374814675619 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS002G013082P04LogUp - q11EdgeS002G013082P04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (749629351238 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (374814675619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (749629351238 : Int) = (1 : Int) * 1099511627776 * (374814675619 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G013082P04LogUp - q11EdgeS002G013082P04LogDown) / q11EdgeS002G013082P04LogDown) = N3.frac (1) (749629351238) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (2579054278906517585965532264620105306055920644461501290123030106706647376393906812901461266011861395622459169486767571733350597216485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (173922879067002009589839330605636813425399701147063835792492972866859181590610004290538835665067708753674065336410870842533246127684525945335807742251630592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (9565758348685110527441163183310024738396983563088510968587113507677254987483550235979635961578723981452073593502597896339328537022648926993469425823839682560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-987887396986137005233125787258524179562755714580600554304417575900841432172680739305164703059753131897584756836699633610914364716168 : Int) * 173922879067002009589839330605636813425399701147063835792492972866859181590610004290538835665067708753674065336410870842533246127684525945335807742251630592 - (143745852761208474772698619740898886545954647542711747641418713894196083918860190793580629614453293635956834899932557515443648908087834830029239309 : Int) * 2579054278906517585965532264620105306055920644461501290123030106706647376393906812901461266011861395622459169486767571733350597216485) * (9565758348685110527441163183310024738396983563088510968587113507677254987483550235979635961578723981452073593502597896339328537022648926993469425823839682560 : Int) = (-3664091994092354631545006065446443932491842676496756670368336406615692131305854559523671933674868634844662962710949189833081248596896354276816923692175634123 : Int) * 2579054278906517585965532264620105306055920644461501290123030106706647376393906812901461266011861395622459169486767571733350597216485 * 173922879067002009589839330605636813425399701147063835792492972866859181590610004290538835665067708753674065336410870842533246127684525945335807742251630592 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G013082P04LogY * q11EdgeS002G013082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS002G013082P04LogY) * q11EdgeS002G013082P04LogP6) / ((1 : Rat) - (q11EdgeS002G013082P04LogY ^ 2))))) = N3.frac (-3664091994092354631545006065446443932491842676496756670368336406615692131305854559523671933674868634844662962710949189833081248596896354276816923692175634123) (9565758348685110527441163183310024738396983563088510968587113507677254987483550235979635961578723981452073593502597896339328537022648926993469425823839682560) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G013082P04LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (9565758348685110527441163183310024738396983563088510968587113507677254987483550235979635961578723981452073593502597896339328537022648926993469425823839682560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (912261805408965161079517668086054300155351978596545311793052054183698176143984817121471019895431898255545958853015699037487844183220761012408201773056000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-3664091994092354631545006065446443932491842676496756670368336406615692131305854559523671933674868634844662962710949189833081248596896354276816923692175634123 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 9565758348685110527441163183310024738396983563088510968587113507677254987483550235979635961578723981452073593502597896339328537022648926993469425823839682560) * (912261805408965161079517668086054300155351978596545311793052054183698176143984817121471019895431898255545958853015699037487844183220761012408201773056000000000000000000000 : Int) = (915228353931935362372281462306371867150326925543288912754844193142292255294317552878468749321122585856774245973880191206944376772191072850476425636720107432998356244289829 : Int) * 9565758348685110527441163183310024738396983563088510968587113507677254987483550235979635961578723981452073593502597896339328537022648926993469425823839682560 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G013082P04LogY * q11EdgeS002G013082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS002G013082P04LogY) * q11EdgeS002G013082P04LogP6) / ((1 : Rat) - (q11EdgeS002G013082P04LogY ^ 2))))) + ((q11EdgeS002G013082P04LogK : Rat) * L2.lo)) = N3.frac (915228353931935362372281462306371867150326925543288912754844193142292255294317552878468749321122585856774245973880191206944376772191072850476425636720107432998356244289829) (912261805408965161079517668086054300155351978596545311793052054183698176143984817121471019895431898255545958853015699037487844183220761012408201773056000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (2579054278906517585965532264620105306055920644461501290123030106706647376393906812901461266011861395622459169486767571733350597216485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (173922879067002009589839330605636813425399701147063835792492972866859181590610004290538835665067708753674065336410870842533246127684525945335807742251630592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (9565758348685110527441163183310024738396983563088510968587113507677254987483550235979635961578723981452073593502597896339328537022648926993469425823839682560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-987887396986137005233125787258524179562755714580600554304417575900841432172680739305164703059753131897584756836699633610914364716168 : Int) * 173922879067002009589839330605636813425399701147063835792492972866859181590610004290538835665067708753674065336410870842533246127684525945335807742251630592 + (143745852761208474772698619740898886545954647542711747641418713894196083918860190793580629614453293635956834899932557515443648908087834830029239309 : Int) * 2579054278906517585965532264620105306055920644461501290123030106706647376393906812901461266011861395622459169486767571733350597216485) * (9565758348685110527441163183310024738396983563088510968587113507677254987483550235979635961578723981452073593502597896339328537022648926993469425823839682560 : Int) = (-3664091978280310827812073840449595760992965156441745440670044166059633602944285328449050946380999377254800662755697350840499921898094974387155092388959310133 : Int) * 2579054278906517585965532264620105306055920644461501290123030106706647376393906812901461266011861395622459169486767571733350597216485 * 173922879067002009589839330605636813425399701147063835792492972866859181590610004290538835665067708753674065336410870842533246127684525945335807742251630592 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G013082P04LogY * q11EdgeS002G013082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G013082P04LogY) * q11EdgeS002G013082P04LogP6) / ((1 : Rat) - (q11EdgeS002G013082P04LogY ^ 2))))) = N3.frac (-3664091978280310827812073840449595760992965156441745440670044166059633602944285328449050946380999377254800662755697350840499921898094974387155092388959310133) (9565758348685110527441163183310024738396983563088510968587113507677254987483550235979635961578723981452073593502597896339328537022648926993469425823839682560) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (9565758348685110527441163183310024738396983563088510968587113507677254987483550235979635961578723981452073593502597896339328537022648926993469425823839682560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (749629351238 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (9565758348685110527441163183310024738396983563088510968587113507677254987483550235979635961578723981452073593502597896339328537022648926993469425823839682560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-3664091978280310827812073840449595760992965156441745440670044166059633602944285328449050946380999377254800662755697350840499921898094974387155092388959310133 : Int) * 749629351238 + (1 : Int) * 9565758348685110527441163183310024738396983563088510968587113507677254987483550235979635961578723981452073593502597896339328537022648926993469425823839682560) * (9565758348685110527441163183310024738396983563088510968587113507677254987483550235979635961578723981452073593502597896339328537022648926993469425823839682560 : Int) = (-3664091978267550177054619606714333365224903008424814080767810498968528067056598164708027677315303338461432943154986897430660703923293992162781096182409417013 : Int) * 9565758348685110527441163183310024738396983563088510968587113507677254987483550235979635961578723981452073593502597896339328537022648926993469425823839682560 * 749629351238 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G013082P04LogY * q11EdgeS002G013082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G013082P04LogY) * q11EdgeS002G013082P04LogP6) / ((1 : Rat) - (q11EdgeS002G013082P04LogY ^ 2))))) + ((q11EdgeS002G013082P04LogUp - q11EdgeS002G013082P04LogDown) / q11EdgeS002G013082P04LogDown)) = N3.frac (-3664091978267550177054619606714333365224903008424814080767810498968528067056598164708027677315303338461432943154986897430660703923293992162781096182409417013) (9565758348685110527441163183310024738396983563088510968587113507677254987483550235979635961578723981452073593502597896339328537022648926993469425823839682560) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G013082P04LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (9565758348685110527441163183310024738396983563088510968587113507677254987483550235979635961578723981452073593502597896339328537022648926993469425823839682560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (912261805408965161079517668086054300155351978596545311793052054183698176143984817121471019895431898255545958853015699037487844183220761012408201773056000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-3664091978267550177054619606714333365224903008424814080767810498968528067056598164708027677315303338461432943154986897430660703923293992162781096182409417013 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 9565758348685110527441163183310024738396983563088510968587113507677254987483550235979635961578723981452073593502597896339328537022648926993469425823839682560) * (912261805408965161079517668086054300155351978596545311793052054183698176143984817121471019895431898255545958853015699037487844183220761012408201773056000000000000000000000 : Int) = (915228355441106319413975910341562524605945020410858134163432590623575546747338661680405734941099811814185944456309670840783477787339956470425240465956282489836099893929691 : Int) * 9565758348685110527441163183310024738396983563088510968587113507677254987483550235979635961578723981452073593502597896339328537022648926993469425823839682560 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G013082P04LogY * q11EdgeS002G013082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G013082P04LogY) * q11EdgeS002G013082P04LogP6) / ((1 : Rat) - (q11EdgeS002G013082P04LogY ^ 2))))) + ((q11EdgeS002G013082P04LogUp - q11EdgeS002G013082P04LogDown) / q11EdgeS002G013082P04LogDown)) + ((q11EdgeS002G013082P04LogK : Rat) * L2.hi)) = N3.frac (915228355441106319413975910341562524605945020410858134163432590623575546747338661680405734941099811814185944456309670840783477787339956470425240465956282489836099893929691) (912261805408965161079517668086054300155351978596545311793052054183698176143984817121471019895431898255545958853015699037487844183220761012408201773056000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (912261805408965161079517668086054300155351978596545311793052054183698176143984817121471019895431898255545958853015699037487844183220761012408201773056000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1103087086680 : Int) * 912261805408965161079517668086054300155351978596545311793052054183698176143984817121471019895431898255545958853015699037487844183220761012408201773056000000000000000000000 ≤ (915228353931935362372281462306371867150326925543288912754844193142292255294317552878468749321122585856774245973880191206944376772191072850476425636720107432998356244289829 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 438854703141543214675669372574894914626262517321949716057967335475558403778077855914098427967800883275781629183387633898877835453244384166389000871539530491443788910690304 rfl
  have hInt115 : (915228353931935362372281462306371867150326925543288912754844193142292255294317552878468749321122585856774245973880191206944376772191072850476425636720107432998356244289829 : Int) * 1099511627776 < ((1103087086680 : Int)+1) * 912261805408965161079517668086054300155351978596545311793052054183698176143984817121471019895431898255545958853015699037487844183220761012408201773056000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 473407102267421946403848295511159385529089461274595595735084718708139772365906961207372591927631014979764329669628065138610008729976376846019200901516469508556211089309695 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G013082P04LogY * q11EdgeS002G013082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS002G013082P04LogY) * q11EdgeS002G013082P04LogP6) / ((1 : Rat) - (q11EdgeS002G013082P04LogY ^ 2))))) + ((q11EdgeS002G013082P04LogK : Rat) * L2.lo))) = N3.frac (1103087086680) 1099511627776 := root129_rdn_cert (1103087086680 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (912261805408965161079517668086054300155351978596545311793052054183698176143984817121471019895431898255545958853015699037487844183220761012408201773056000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1103087088500 : Int)-1) * 912261805408965161079517668086054300155351978596545311793052054183698176143984817121471019895431898255545958853015699037487844183220761012408201773056000000000000000000000 < (915228355441106319413975910341562524605945020410858134163432590623575546747338661680405734941099811814185944456309670840783477787339956470425240465956282489836099893929691 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 385646233411147271427355833576404896082039233520004065529371054230843569575831752758177494659874606638628562878901493951332330133784841291344287170432369821975492706697215 rfl
  have hInt119 : (915228355441106319413975910341562524605945020410858134163432590623575546747338661680405734941099811814185944456309670840783477787339956470425240465956282489836099893929691 : Int) * 1099511627776 ≤ (1103087088500 : Int) * 912261805408965161079517668086054300155351978596545311793052054183698176143984817121471019895431898255545958853015699037487844183220761012408201773056000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 526615571997817889652161834509649404073312745076541246263680999952854606568153064363293525235557291616917395974114205086155514049435919721063914602623630178024507293302784 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G013082P04LogY * q11EdgeS002G013082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G013082P04LogY) * q11EdgeS002G013082P04LogP6) / ((1 : Rat) - (q11EdgeS002G013082P04LogY ^ 2))))) + ((q11EdgeS002G013082P04LogUp - q11EdgeS002G013082P04LogDown) / q11EdgeS002G013082P04LogDown)) + ((q11EdgeS002G013082P04LogK : Rat) * L2.hi))) = N3.frac (1103087088500) 1099511627776 := root129_rup_cert (1103087088500 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G013082P04LogPositive.lo = N3.frac (137885885835) (137438953472) := rfl
  have hBridge122 : q11EdgeS002G013082P04LogPositive.hi = N3.frac (275771772125) (274877906944) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1103087086680 : Int) * 137438953472 = (137885885835 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G013082P04LogY * q11EdgeS002G013082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS002G013082P04LogY) * q11EdgeS002G013082P04LogP6) / ((1 : Rat) - (q11EdgeS002G013082P04LogY ^ 2))))) + ((q11EdgeS002G013082P04LogK : Rat) * L2.lo))) = q11EdgeS002G013082P04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1103087088500 : Int) * 274877906944 = (275771772125 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G013082P04LogY * q11EdgeS002G013082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G013082P04LogY) * q11EdgeS002G013082P04LogP6) / ((1 : Rat) - (q11EdgeS002G013082P04LogY ^ 2))))) + ((q11EdgeS002G013082P04LogUp - q11EdgeS002G013082P04LogDown) / q11EdgeS002G013082P04LogDown)) + ((q11EdgeS002G013082P04LogK : Rat) * L2.hi))) = q11EdgeS002G013082P04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G013082P04LogValue : QI := ⟨((137885885835 : Rat) / 137438953472), ((275771772125 : Rat) / 274877906944)⟩
theorem q11EdgeS002G013082P04LogValue_exact : logI q11EdgeS002G013082P04LogArgument = q11EdgeS002G013082P04LogValue := by
  refine q11LogI082_exact q11EdgeS002G013082P04LogArgument q11EdgeS002G013082P04LogK q11EdgeS002G013082P04LogPositive q11EdgeS002G013082P04LogValue q11EdgeS002G013082P04LogK_exact q11EdgeS002G013082P04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G013082P04LogArgument = N3.frac (16817353646817717429787384489369311700601) (6166672853910678022690587926040025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6166672853910678022690587926040025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6166672853910678022690587926040024999999 rfl
  have hInt7 : (0 : Int) * 6166672853910678022690587926040025000000 < (16817353646817717429787384489369311700601 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16817353646817717429787384489369311700600 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G013082P04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G013082P04LogPositive.lo = N3.frac (137885885835) (137438953472) := rfl
  have hBridge10 : q11EdgeS002G013082P04LogPositive.hi = N3.frac (275771772125) (274877906944) := rfl
  have hBridge11 : q11EdgeS002G013082P04LogValue.lo = N3.frac (137885885835) (137438953472) := rfl
  have hBridge12 : q11EdgeS002G013082P04LogValue.hi = N3.frac (275771772125) (274877906944) := rfl
  have hInt13 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (137885885835 : Int) * 137438953472 = (137885885835 : Int) * 137438953472 := rfl
  have hBridge16 : q11EdgeS002G013082P04LogPositive.lo = q11EdgeS002G013082P04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (275771772125 : Int) * 274877906944 = (275771772125 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS002G013082P04LogPositive.hi = q11EdgeS002G013082P04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G013082P04AtanMagnitude : Rat := ((129043319974898194699 : Rat) / 12852051068750000000)
def q11EdgeS002G013082P04AtanReduced : Rat := ((12852051068750000000 : Rat) / 129043319974898194699)
def q11EdgeS002G013082P04AtanRatio : Rat := ((12852051068750000000 : Rat) / 129043319974898194699)
def q11EdgeS002G013082P04AtanDown : Rat := ((54752851963 : Rat) / 549755813888)
def q11EdgeS002G013082P04AtanUp : Rat := ((109505703927 : Rat) / 1099511627776)
def q11EdgeS002G013082P04AtanIndex : Nat := 0
theorem q11EdgeS002G013082P04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G013082P04AtanArgument = q11EdgeS002G013082P04AtanMagnitude := by
  have hBridge1 : q11EdgeS002G013082P04AtanArgument = N3.frac (129043319974898194699) (12852051068750000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (12852051068750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12852051068749999999 rfl
  have hInt5 : (0 : Int) * 12852051068750000000 ≤ (129043319974898194699 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 129043319974898194699 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G013082P04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G013082P04AtanMagnitude = N3.frac (129043319974898194699) (12852051068750000000) := rfl
  have hInt8 : (12852051068750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (12852051068750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (129043319974898194699 : Int) * 12852051068750000000 = (129043319974898194699 : Int) * 12852051068750000000 := rfl
  have hBridge11 : q11EdgeS002G013082P04AtanArgument = q11EdgeS002G013082P04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G013082P04AtanReduced_exact : q11AtanPArg082 q11EdgeS002G013082P04AtanMagnitude = q11EdgeS002G013082P04AtanReduced := by
  have hBridge1 : q11EdgeS002G013082P04AtanMagnitude = N3.frac (129043319974898194699) (12852051068750000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (12852051068750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12852051068749999999 rfl
  have hInt5 : (1 : Int) * 12852051068750000000 < (129043319974898194699 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 116191268906148194698 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G013082P04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (12852051068750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (129043319974898194699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (129043319974898194699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 12852051068750000000 * (129043319974898194699 : Int) = (12852051068750000000 : Int) * 1 * (129043319974898194699 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G013082P04AtanMagnitude) = N3.frac (12852051068750000000) (129043319974898194699) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G013082P04AtanReduced = N3.frac (12852051068750000000) (129043319974898194699) := rfl
  have hInt14 : (129043319974898194699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (129043319974898194699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (12852051068750000000 : Int) * 129043319974898194699 = (12852051068750000000 : Int) * 129043319974898194699 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G013082P04AtanMagnitude) = q11EdgeS002G013082P04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G013082P04AtanIndex_exact : atIdx q11EdgeS002G013082P04AtanReduced = q11EdgeS002G013082P04AtanIndex := by
  have hBridge1 : q11EdgeS002G013082P04AtanReduced = N3.frac (12852051068750000000) (129043319974898194699) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (129043319974898194699 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 129043319974898194698 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (12852051068750000000 : Int) * 8 < (1 : Int) * 129043319974898194699 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26226911424898194698 rfl
  have hBridge13 : q11EdgeS002G013082P04AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G013082P04AtanIndex]
theorem q11EdgeS002G013082P04AtanRatio_exact : (q11EdgeS002G013082P04AtanReduced - (q11EdgeS002G013082P04AtanIndex : Rat) / 4) / (1 + q11EdgeS002G013082P04AtanReduced * ((q11EdgeS002G013082P04AtanIndex : Rat) / 4)) = q11EdgeS002G013082P04AtanRatio := by
  have hBridge1 : q11EdgeS002G013082P04AtanReduced = N3.frac (12852051068750000000) (129043319974898194699) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G013082P04AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G013082P04AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G013082P04AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G013082P04AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (129043319974898194699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (129043319974898194699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((12852051068750000000 : Int) * 1 - (0 : Int) * 129043319974898194699) * (129043319974898194699 : Int) = (12852051068750000000 : Int) * 129043319974898194699 * 1 := rfl
  have hBridge16 : (q11EdgeS002G013082P04AtanReduced - ((q11EdgeS002G013082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (12852051068750000000) (129043319974898194699) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (129043319974898194699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (12852051068750000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 129043319974898194699 * 1 := rfl
  have hBridge22 : (q11EdgeS002G013082P04AtanReduced * ((q11EdgeS002G013082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G013082P04AtanReduced * ((q11EdgeS002G013082P04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (129043319974898194699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (129043319974898194699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (12852051068750000000 : Int) * 1 * (129043319974898194699 : Int) = (12852051068750000000 : Int) * 129043319974898194699 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G013082P04AtanReduced - ((q11EdgeS002G013082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G013082P04AtanReduced * ((q11EdgeS002G013082P04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (12852051068750000000) (129043319974898194699) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G013082P04AtanRatio = N3.frac (12852051068750000000) (129043319974898194699) := rfl
  have hInt35 : (129043319974898194699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (129043319974898194699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (12852051068750000000 : Int) * 129043319974898194699 = (12852051068750000000 : Int) * 129043319974898194699 := rfl
  have hBridge38 : ((q11EdgeS002G013082P04AtanReduced - ((q11EdgeS002G013082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G013082P04AtanReduced * ((q11EdgeS002G013082P04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G013082P04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G013082P04AtanDown_exact : rdn q11EdgeS002G013082P04AtanRatio = q11EdgeS002G013082P04AtanDown := by
  have hBridge1 : q11EdgeS002G013082P04AtanRatio = N3.frac (12852051068750000000) (129043319974898194699) := rfl
  have hInt2 : 0 < (129043319974898194699 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (109505703926 : Int) * 129043319974898194699 ≤ (12852051068750000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 62309524899403311726 rfl
  have hInt4 : (12852051068750000000 : Int) * 1099511627776 < ((109505703926 : Int)+1) * 129043319974898194699 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 66733795075494882972 rfl
  have hBridge5 : (rdn q11EdgeS002G013082P04AtanRatio) = N3.frac (109505703926) 1099511627776 := root129_rdn_cert (109505703926 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G013082P04AtanDown = N3.frac (54752851963) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (109505703926 : Int) * 549755813888 = (54752851963 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G013082P04AtanRatio) = q11EdgeS002G013082P04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G013082P04AtanUp_exact : rup q11EdgeS002G013082P04AtanRatio = q11EdgeS002G013082P04AtanUp := by
  have hBridge1 : q11EdgeS002G013082P04AtanRatio = N3.frac (12852051068750000000) (129043319974898194699) := rfl
  have hInt2 : 0 < (129043319974898194699 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((109505703927 : Int)-1) * 129043319974898194699 < (12852051068750000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 62309524899403311725 rfl
  have hInt4 : (12852051068750000000 : Int) * 1099511627776 ≤ (109505703927 : Int) * 129043319974898194699 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 66733795075494882973 rfl
  have hBridge5 : (rup q11EdgeS002G013082P04AtanRatio) = N3.frac (109505703927) 1099511627776 := root129_rup_cert (109505703927 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G013082P04AtanUp = N3.frac (109505703927) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (109505703927 : Int) * 1099511627776 = (109505703927 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G013082P04AtanRatio) = q11EdgeS002G013082P04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G013082P04AtanH0 : Rat := ((8709069188353115009685494372278860714219414307832461901489155537468207065116759922717625111423659691759975259463031760797 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS002G013082P04AtanH1 : Rat := ((9580021746637762738485837447467754794502275818191090400957115368520824809311438451054826166897627 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS002G013082P04AtanH2 : Rat := ((18997128605892288906115247990322227411408576854884374566315226231210579437 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS002G013082P04AtanH3 : Rat := ((8973841569181234362257227594362851638987212061135 : Rat) / (693 * 2 ^ 156))
def q11EdgeS002G013082P04AtanH4 : Rat := ((3297565130757490493861663 : Rat) / (99 * 2 ^ 78))
def q11EdgeS002G013082P04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G013082P04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G013082P04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G013082P04AtanP1 : Rat := ((2997874798082192953369 : Rat) / (1 * 2 ^ 78))
def q11EdgeS002G013082P04AtanP2 : Rat := ((8987253304976349170962984270507518608450161 : Rat) / (1 * 2 ^ 156))
def q11EdgeS002G013082P04AtanP3 : Rat := ((26942660186969494057489436138481727080759672459890721852433542409 : Rat) / (1 * 2 ^ 234))
def q11EdgeS002G013082P04AtanP4 : Rat := ((80770721967808311042142740197277559428663864782648525131029903381858127832394420925921 : Rat) / (1 * 2 ^ 312))
def q11EdgeS002G013082P04AtanP5 : Rat := ((242140511810196287152465369184697429661015395348052056502239746679258817303807242991124026525737982556377849 : Rat) / (1 * 2 ^ 390))
def q11EdgeS002G013082P04AtanP6 : Rat := ((725906937950511052483508371055229751518920942188433694447170109328727342457236735783086775843127305450254268761118001956401523281 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS002G013082P04AtanH6_exact : hsum (-q11EdgeS002G013082P04AtanDown ^ 2) 6 0 = q11EdgeS002G013082P04AtanH6 := by
  have hBridge1 : q11EdgeS002G013082P04AtanDown = N3.frac (54752851963) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (54752851963 : Int) * (54752851963 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2997874798082192953369 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G013082P04AtanDown * q11EdgeS002G013082P04AtanDown) = N3.frac (2997874798082192953369) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G013082P04AtanDown ^ 2) = (q11EdgeS002G013082P04AtanDown * q11EdgeS002G013082P04AtanDown) := pow_two q11EdgeS002G013082P04AtanDown
  have hBridge8 : (q11EdgeS002G013082P04AtanDown ^ 2) = N3.frac (2997874798082192953369) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G013082P04AtanDown ^ 2)) = N3.frac (-2997874798082192953369) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2997874798082192953369) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G013082P04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G013082P04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G013082P04AtanH5_exact : hsum (-q11EdgeS002G013082P04AtanDown ^ 2) 5 1 = q11EdgeS002G013082P04AtanH5 := by
  have hBridge1 : q11EdgeS002G013082P04AtanDown = N3.frac (54752851963) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (54752851963 : Int) * (54752851963 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2997874798082192953369 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G013082P04AtanDown * q11EdgeS002G013082P04AtanDown) = N3.frac (2997874798082192953369) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G013082P04AtanDown ^ 2) = (q11EdgeS002G013082P04AtanDown * q11EdgeS002G013082P04AtanDown) := pow_two q11EdgeS002G013082P04AtanDown
  have hBridge8 : (q11EdgeS002G013082P04AtanDown ^ 2) = N3.frac (2997874798082192953369) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G013082P04AtanDown ^ 2)) = N3.frac (-2997874798082192953369) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2997874798082192953369) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G013082P04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G013082P04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-2997874798082192953369 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G013082P04AtanDown ^ 2)) * q11EdgeS002G013082P04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G013082P04AtanDown ^ 2)) * q11EdgeS002G013082P04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G013082P04AtanDown ^ 2)) * q11EdgeS002G013082P04AtanH6)) = q11EdgeS002G013082P04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G013082P04AtanDown ^ 2) 5 0 q11EdgeS002G013082P04AtanH6 q11EdgeS002G013082P04AtanH5 q11EdgeS002G013082P04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_b99d3756242a1ad3 : q11EdgeS002G013082P04AtanH4 = N3.frac (3297565130757490493861663) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS002G013082P04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G013082P04AtanH4_exact : hsum (-q11EdgeS002G013082P04AtanDown ^ 2) 4 2 = q11EdgeS002G013082P04AtanH4 := by
  have hBridge1 : q11EdgeS002G013082P04AtanDown = N3.frac (54752851963) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (54752851963 : Int) * (54752851963 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2997874798082192953369 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G013082P04AtanDown * q11EdgeS002G013082P04AtanDown) = N3.frac (2997874798082192953369) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G013082P04AtanDown ^ 2) = (q11EdgeS002G013082P04AtanDown * q11EdgeS002G013082P04AtanDown) := pow_two q11EdgeS002G013082P04AtanDown
  have hBridge8 : (q11EdgeS002G013082P04AtanDown ^ 2) = N3.frac (2997874798082192953369) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G013082P04AtanDown ^ 2)) = N3.frac (-2997874798082192953369) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2997874798082192953369) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G013082P04AtanH4 = N3.frac (3297565130757490493861663) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_b99d3756242a1ad3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G013082P04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-2997874798082192953369 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-2997874798082192953369 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G013082P04AtanDown ^ 2)) * q11EdgeS002G013082P04AtanH5) = N3.frac (-2997874798082192953369) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-2997874798082192953369 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3297565130757490493861663 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G013082P04AtanDown ^ 2)) * q11EdgeS002G013082P04AtanH5)) = N3.frac (3297565130757490493861663) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3297565130757490493861663 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3297565130757490493861663 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G013082P04AtanDown ^ 2)) * q11EdgeS002G013082P04AtanH5)) = q11EdgeS002G013082P04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G013082P04AtanDown ^ 2) 4 1 q11EdgeS002G013082P04AtanH5 q11EdgeS002G013082P04AtanH4 q11EdgeS002G013082P04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_1d2ef21058632857 : q11EdgeS002G013082P04AtanH3 = N3.frac (8973841569181234362257227594362851638987212061135) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS002G013082P04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G013082P04AtanH3_exact : hsum (-q11EdgeS002G013082P04AtanDown ^ 2) 3 3 = q11EdgeS002G013082P04AtanH3 := by
  have hBridge1 : q11EdgeS002G013082P04AtanDown = N3.frac (54752851963) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (54752851963 : Int) * (54752851963 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2997874798082192953369 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G013082P04AtanDown * q11EdgeS002G013082P04AtanDown) = N3.frac (2997874798082192953369) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G013082P04AtanDown ^ 2) = (q11EdgeS002G013082P04AtanDown * q11EdgeS002G013082P04AtanDown) := pow_two q11EdgeS002G013082P04AtanDown
  have hBridge8 : (q11EdgeS002G013082P04AtanDown ^ 2) = N3.frac (2997874798082192953369) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G013082P04AtanDown ^ 2)) = N3.frac (-2997874798082192953369) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2997874798082192953369) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G013082P04AtanH3 = N3.frac (8973841569181234362257227594362851638987212061135) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_1d2ef21058632857
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G013082P04AtanH4 = N3.frac (3297565130757490493861663) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_b99d3756242a1ad3
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-2997874798082192953369 : Int) * (3297565130757490493861663 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-9885687400532492018296044009878506447695792647 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G013082P04AtanDown ^ 2)) * q11EdgeS002G013082P04AtanH4) = N3.frac (-9885687400532492018296044009878506447695792647) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-9885687400532492018296044009878506447695792647 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (8973841569181234362257227594362851638987212061135 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G013082P04AtanDown ^ 2)) * q11EdgeS002G013082P04AtanH4)) = N3.frac (8973841569181234362257227594362851638987212061135) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (8973841569181234362257227594362851638987212061135 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (8973841569181234362257227594362851638987212061135 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G013082P04AtanDown ^ 2)) * q11EdgeS002G013082P04AtanH4)) = q11EdgeS002G013082P04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G013082P04AtanDown ^ 2) 3 2 q11EdgeS002G013082P04AtanH4 q11EdgeS002G013082P04AtanH3 q11EdgeS002G013082P04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_5740d2c03f0e0a76 : q11EdgeS002G013082P04AtanH2 = N3.frac (18997128605892288906115247990322227411408576854884374566315226231210579437) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS002G013082P04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G013082P04AtanH2_exact : hsum (-q11EdgeS002G013082P04AtanDown ^ 2) 2 4 = q11EdgeS002G013082P04AtanH2 := by
  have hBridge1 : q11EdgeS002G013082P04AtanDown = N3.frac (54752851963) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (54752851963 : Int) * (54752851963 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2997874798082192953369 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G013082P04AtanDown * q11EdgeS002G013082P04AtanDown) = N3.frac (2997874798082192953369) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G013082P04AtanDown ^ 2) = (q11EdgeS002G013082P04AtanDown * q11EdgeS002G013082P04AtanDown) := pow_two q11EdgeS002G013082P04AtanDown
  have hBridge8 : (q11EdgeS002G013082P04AtanDown ^ 2) = N3.frac (2997874798082192953369) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G013082P04AtanDown ^ 2)) = N3.frac (-2997874798082192953369) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2997874798082192953369) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G013082P04AtanH2 = N3.frac (18997128605892288906115247990322227411408576854884374566315226231210579437) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_5740d2c03f0e0a76
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G013082P04AtanH3 = N3.frac (8973841569181234362257227594362851638987212061135) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_1d2ef21058632857
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-2997874798082192953369 : Int) * (8973841569181234362257227594362851638987212061135 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-26902453482230782530779051981937428557179443194387392919058183432213815 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G013082P04AtanDown ^ 2)) * q11EdgeS002G013082P04AtanH3) = N3.frac (-26902453482230782530779051981937428557179443194387392919058183432213815) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-26902453482230782530779051981937428557179443194387392919058183432213815 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (18997128605892288906115247990322227411408576854884374566315226231210579437 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G013082P04AtanDown ^ 2)) * q11EdgeS002G013082P04AtanH3)) = N3.frac (18997128605892288906115247990322227411408576854884374566315226231210579437) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (18997128605892288906115247990322227411408576854884374566315226231210579437 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (18997128605892288906115247990322227411408576854884374566315226231210579437 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G013082P04AtanDown ^ 2)) * q11EdgeS002G013082P04AtanH3)) = q11EdgeS002G013082P04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G013082P04AtanDown ^ 2) 2 3 q11EdgeS002G013082P04AtanH3 q11EdgeS002G013082P04AtanH2 q11EdgeS002G013082P04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_a5856b25e531f663 : q11EdgeS002G013082P04AtanH1 = N3.frac (9580021746637762738485837447467754794502275818191090400957115368520824809311438451054826166897627) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS002G013082P04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G013082P04AtanH1_exact : hsum (-q11EdgeS002G013082P04AtanDown ^ 2) 1 5 = q11EdgeS002G013082P04AtanH1 := by
  have hBridge1 : q11EdgeS002G013082P04AtanDown = N3.frac (54752851963) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (54752851963 : Int) * (54752851963 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2997874798082192953369 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G013082P04AtanDown * q11EdgeS002G013082P04AtanDown) = N3.frac (2997874798082192953369) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G013082P04AtanDown ^ 2) = (q11EdgeS002G013082P04AtanDown * q11EdgeS002G013082P04AtanDown) := pow_two q11EdgeS002G013082P04AtanDown
  have hBridge8 : (q11EdgeS002G013082P04AtanDown ^ 2) = N3.frac (2997874798082192953369) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G013082P04AtanDown ^ 2)) = N3.frac (-2997874798082192953369) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2997874798082192953369) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G013082P04AtanH1 = N3.frac (9580021746637762738485837447467754794502275818191090400957115368520824809311438451054826166897627) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_a5856b25e531f663
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G013082P04AtanH2 = N3.frac (18997128605892288906115247990322227411408576854884374566315226231210579437) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_5740d2c03f0e0a76
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-2997874798082192953369 : Int) * (18997128605892288906115247990322227411408576854884374566315226231210579437 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-56951013083530797319826890914404160052894976035214088452388760520830594112935905494084811273253 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G013082P04AtanDown ^ 2)) * q11EdgeS002G013082P04AtanH2) = N3.frac (-56951013083530797319826890914404160052894976035214088452388760520830594112935905494084811273253) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-56951013083530797319826890914404160052894976035214088452388760520830594112935905494084811273253 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9580021746637762738485837447467754794502275818191090400957115368520824809311438451054826166897627 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G013082P04AtanDown ^ 2)) * q11EdgeS002G013082P04AtanH2)) = N3.frac (9580021746637762738485837447467754794502275818191090400957115368520824809311438451054826166897627) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9580021746637762738485837447467754794502275818191090400957115368520824809311438451054826166897627 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9580021746637762738485837447467754794502275818191090400957115368520824809311438451054826166897627 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G013082P04AtanDown ^ 2)) * q11EdgeS002G013082P04AtanH2)) = q11EdgeS002G013082P04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G013082P04AtanDown ^ 2) 1 4 q11EdgeS002G013082P04AtanH2 q11EdgeS002G013082P04AtanH1 q11EdgeS002G013082P04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_999efac424a9f907 : q11EdgeS002G013082P04AtanH0 = N3.frac (8709069188353115009685494372278860714219414307832461901489155537468207065116759922717625111423659691759975259463031760797) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS002G013082P04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G013082P04AtanH0_exact : hsum (-q11EdgeS002G013082P04AtanDown ^ 2) 0 6 = q11EdgeS002G013082P04AtanH0 := by
  have hBridge1 : q11EdgeS002G013082P04AtanDown = N3.frac (54752851963) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (54752851963 : Int) * (54752851963 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2997874798082192953369 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G013082P04AtanDown * q11EdgeS002G013082P04AtanDown) = N3.frac (2997874798082192953369) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G013082P04AtanDown ^ 2) = (q11EdgeS002G013082P04AtanDown * q11EdgeS002G013082P04AtanDown) := pow_two q11EdgeS002G013082P04AtanDown
  have hBridge8 : (q11EdgeS002G013082P04AtanDown ^ 2) = N3.frac (2997874798082192953369) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G013082P04AtanDown ^ 2)) = N3.frac (-2997874798082192953369) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2997874798082192953369) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G013082P04AtanH0 = N3.frac (8709069188353115009685494372278860714219414307832461901489155537468207065116759922717625111423659691759975259463031760797) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_999efac424a9f907
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G013082P04AtanH1 = N3.frac (9580021746637762738485837447467754794502275818191090400957115368520824809311438451054826166897627) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_a5856b25e531f663
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-2997874798082192953369 : Int) * (9580021746637762738485837447467754794502275818191090400957115368520824809311438451054826166897627 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-28719705759324700429505560328987083195068672785955551595058007857324194930461502469602573259619200745302563667407755363 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G013082P04AtanDown ^ 2)) * q11EdgeS002G013082P04AtanH1) = N3.frac (-28719705759324700429505560328987083195068672785955551595058007857324194930461502469602573259619200745302563667407755363) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-28719705759324700429505560328987083195068672785955551595058007857324194930461502469602573259619200745302563667407755363 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8709069188353115009685494372278860714219414307832461901489155537468207065116759922717625111423659691759975259463031760797 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G013082P04AtanDown ^ 2)) * q11EdgeS002G013082P04AtanH1)) = N3.frac (8709069188353115009685494372278860714219414307832461901489155537468207065116759922717625111423659691759975259463031760797) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8709069188353115009685494372278860714219414307832461901489155537468207065116759922717625111423659691759975259463031760797 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8709069188353115009685494372278860714219414307832461901489155537468207065116759922717625111423659691759975259463031760797 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G013082P04AtanDown ^ 2)) * q11EdgeS002G013082P04AtanH1)) = q11EdgeS002G013082P04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G013082P04AtanDown ^ 2) 0 5 q11EdgeS002G013082P04AtanH1 q11EdgeS002G013082P04AtanH0 q11EdgeS002G013082P04AtanH1_exact hBridge33
theorem q11EdgeS002G013082P04AtanP0_exact : (q11EdgeS002G013082P04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G013082P04AtanP0 := by
  have hBridge1 : q11EdgeS002G013082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G013082P04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_078045e45b4b205f : q11EdgeS002G013082P04AtanP1 = N3.frac (2997874798082192953369) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS002G013082P04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G013082P04AtanP1_exact : (q11EdgeS002G013082P04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G013082P04AtanP1 := by
  have hBridge1 : q11EdgeS002G013082P04AtanP1 = N3.frac (2997874798082192953369) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_078045e45b4b205f
  have hBridge2 : q11EdgeS002G013082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G013082P04AtanDown = N3.frac (54752851963) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (54752851963 : Int) * (54752851963 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2997874798082192953369 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G013082P04AtanDown * q11EdgeS002G013082P04AtanDown) = N3.frac (2997874798082192953369) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G013082P04AtanDown ^ 2) = (q11EdgeS002G013082P04AtanDown * q11EdgeS002G013082P04AtanDown) := pow_two q11EdgeS002G013082P04AtanDown
  have hBridge10 : (q11EdgeS002G013082P04AtanDown ^ 2) = N3.frac (2997874798082192953369) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (2997874798082192953369 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2997874798082192953369 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G013082P04AtanP0 * (q11EdgeS002G013082P04AtanDown ^ 2)) = N3.frac (2997874798082192953369) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2997874798082192953369 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (2997874798082192953369 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G013082P04AtanP0 * (q11EdgeS002G013082P04AtanDown ^ 2)) = q11EdgeS002G013082P04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G013082P04AtanDown ^ 2) 0 q11EdgeS002G013082P04AtanP0 q11EdgeS002G013082P04AtanP1 q11EdgeS002G013082P04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_88a77fcc3a83a3be : q11EdgeS002G013082P04AtanP2 = N3.frac (8987253304976349170962984270507518608450161) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS002G013082P04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G013082P04AtanP2_exact : (q11EdgeS002G013082P04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G013082P04AtanP2 := by
  have hBridge1 : q11EdgeS002G013082P04AtanP2 = N3.frac (8987253304976349170962984270507518608450161) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_88a77fcc3a83a3be
  have hBridge2 : q11EdgeS002G013082P04AtanP1 = N3.frac (2997874798082192953369) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_078045e45b4b205f
  have hBridge3 : q11EdgeS002G013082P04AtanDown = N3.frac (54752851963) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (54752851963 : Int) * (54752851963 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2997874798082192953369 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G013082P04AtanDown * q11EdgeS002G013082P04AtanDown) = N3.frac (2997874798082192953369) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G013082P04AtanDown ^ 2) = (q11EdgeS002G013082P04AtanDown * q11EdgeS002G013082P04AtanDown) := pow_two q11EdgeS002G013082P04AtanDown
  have hBridge10 : (q11EdgeS002G013082P04AtanDown ^ 2) = N3.frac (2997874798082192953369) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2997874798082192953369 : Int) * (2997874798082192953369 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (8987253304976349170962984270507518608450161 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G013082P04AtanP1 * (q11EdgeS002G013082P04AtanDown ^ 2)) = N3.frac (8987253304976349170962984270507518608450161) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8987253304976349170962984270507518608450161 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (8987253304976349170962984270507518608450161 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G013082P04AtanP1 * (q11EdgeS002G013082P04AtanDown ^ 2)) = q11EdgeS002G013082P04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G013082P04AtanDown ^ 2) 1 q11EdgeS002G013082P04AtanP1 q11EdgeS002G013082P04AtanP2 q11EdgeS002G013082P04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_4e06ed0072bf916a : q11EdgeS002G013082P04AtanP3 = N3.frac (26942660186969494057489436138481727080759672459890721852433542409) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS002G013082P04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G013082P04AtanP3_exact : (q11EdgeS002G013082P04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G013082P04AtanP3 := by
  have hBridge1 : q11EdgeS002G013082P04AtanP3 = N3.frac (26942660186969494057489436138481727080759672459890721852433542409) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_4e06ed0072bf916a
  have hBridge2 : q11EdgeS002G013082P04AtanP2 = N3.frac (8987253304976349170962984270507518608450161) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_88a77fcc3a83a3be
  have hBridge3 : q11EdgeS002G013082P04AtanDown = N3.frac (54752851963) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (54752851963 : Int) * (54752851963 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2997874798082192953369 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G013082P04AtanDown * q11EdgeS002G013082P04AtanDown) = N3.frac (2997874798082192953369) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G013082P04AtanDown ^ 2) = (q11EdgeS002G013082P04AtanDown * q11EdgeS002G013082P04AtanDown) := pow_two q11EdgeS002G013082P04AtanDown
  have hBridge10 : (q11EdgeS002G013082P04AtanDown ^ 2) = N3.frac (2997874798082192953369) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (8987253304976349170962984270507518608450161 : Int) * (2997874798082192953369 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (26942660186969494057489436138481727080759672459890721852433542409 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G013082P04AtanP2 * (q11EdgeS002G013082P04AtanDown ^ 2)) = N3.frac (26942660186969494057489436138481727080759672459890721852433542409) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (26942660186969494057489436138481727080759672459890721852433542409 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (26942660186969494057489436138481727080759672459890721852433542409 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G013082P04AtanP2 * (q11EdgeS002G013082P04AtanDown ^ 2)) = q11EdgeS002G013082P04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G013082P04AtanDown ^ 2) 2 q11EdgeS002G013082P04AtanP2 q11EdgeS002G013082P04AtanP3 q11EdgeS002G013082P04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_dca124f36e850d09 : q11EdgeS002G013082P04AtanP4 = N3.frac (80770721967808311042142740197277559428663864782648525131029903381858127832394420925921) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS002G013082P04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G013082P04AtanP4_exact : (q11EdgeS002G013082P04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G013082P04AtanP4 := by
  have hBridge1 : q11EdgeS002G013082P04AtanP4 = N3.frac (80770721967808311042142740197277559428663864782648525131029903381858127832394420925921) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_dca124f36e850d09
  have hBridge2 : q11EdgeS002G013082P04AtanP3 = N3.frac (26942660186969494057489436138481727080759672459890721852433542409) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_4e06ed0072bf916a
  have hBridge3 : q11EdgeS002G013082P04AtanDown = N3.frac (54752851963) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (54752851963 : Int) * (54752851963 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2997874798082192953369 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G013082P04AtanDown * q11EdgeS002G013082P04AtanDown) = N3.frac (2997874798082192953369) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G013082P04AtanDown ^ 2) = (q11EdgeS002G013082P04AtanDown * q11EdgeS002G013082P04AtanDown) := pow_two q11EdgeS002G013082P04AtanDown
  have hBridge10 : (q11EdgeS002G013082P04AtanDown ^ 2) = N3.frac (2997874798082192953369) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (26942660186969494057489436138481727080759672459890721852433542409 : Int) * (2997874798082192953369 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (80770721967808311042142740197277559428663864782648525131029903381858127832394420925921 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G013082P04AtanP3 * (q11EdgeS002G013082P04AtanDown ^ 2)) = N3.frac (80770721967808311042142740197277559428663864782648525131029903381858127832394420925921) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (80770721967808311042142740197277559428663864782648525131029903381858127832394420925921 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (80770721967808311042142740197277559428663864782648525131029903381858127832394420925921 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G013082P04AtanP3 * (q11EdgeS002G013082P04AtanDown ^ 2)) = q11EdgeS002G013082P04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G013082P04AtanDown ^ 2) 3 q11EdgeS002G013082P04AtanP3 q11EdgeS002G013082P04AtanP4 q11EdgeS002G013082P04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_3f7c4ea3138fd29c : q11EdgeS002G013082P04AtanP5 = N3.frac (242140511810196287152465369184697429661015395348052056502239746679258817303807242991124026525737982556377849) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS002G013082P04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G013082P04AtanP5_exact : (q11EdgeS002G013082P04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G013082P04AtanP5 := by
  have hBridge1 : q11EdgeS002G013082P04AtanP5 = N3.frac (242140511810196287152465369184697429661015395348052056502239746679258817303807242991124026525737982556377849) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_3f7c4ea3138fd29c
  have hBridge2 : q11EdgeS002G013082P04AtanP4 = N3.frac (80770721967808311042142740197277559428663864782648525131029903381858127832394420925921) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_dca124f36e850d09
  have hBridge3 : q11EdgeS002G013082P04AtanDown = N3.frac (54752851963) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (54752851963 : Int) * (54752851963 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2997874798082192953369 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G013082P04AtanDown * q11EdgeS002G013082P04AtanDown) = N3.frac (2997874798082192953369) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G013082P04AtanDown ^ 2) = (q11EdgeS002G013082P04AtanDown * q11EdgeS002G013082P04AtanDown) := pow_two q11EdgeS002G013082P04AtanDown
  have hBridge10 : (q11EdgeS002G013082P04AtanDown ^ 2) = N3.frac (2997874798082192953369) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (80770721967808311042142740197277559428663864782648525131029903381858127832394420925921 : Int) * (2997874798082192953369 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (242140511810196287152465369184697429661015395348052056502239746679258817303807242991124026525737982556377849 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G013082P04AtanP4 * (q11EdgeS002G013082P04AtanDown ^ 2)) = N3.frac (242140511810196287152465369184697429661015395348052056502239746679258817303807242991124026525737982556377849) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (242140511810196287152465369184697429661015395348052056502239746679258817303807242991124026525737982556377849 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (242140511810196287152465369184697429661015395348052056502239746679258817303807242991124026525737982556377849 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G013082P04AtanP4 * (q11EdgeS002G013082P04AtanDown ^ 2)) = q11EdgeS002G013082P04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G013082P04AtanDown ^ 2) 4 q11EdgeS002G013082P04AtanP4 q11EdgeS002G013082P04AtanP5 q11EdgeS002G013082P04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_d59b1070aaae7fb2 : q11EdgeS002G013082P04AtanP6 = N3.frac (725906937950511052483508371055229751518920942188433694447170109328727342457236735783086775843127305450254268761118001956401523281) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS002G013082P04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G013082P04AtanP6_exact : (q11EdgeS002G013082P04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G013082P04AtanP6 := by
  have hBridge1 : q11EdgeS002G013082P04AtanP6 = N3.frac (725906937950511052483508371055229751518920942188433694447170109328727342457236735783086775843127305450254268761118001956401523281) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_d59b1070aaae7fb2
  have hBridge2 : q11EdgeS002G013082P04AtanP5 = N3.frac (242140511810196287152465369184697429661015395348052056502239746679258817303807242991124026525737982556377849) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_3f7c4ea3138fd29c
  have hBridge3 : q11EdgeS002G013082P04AtanDown = N3.frac (54752851963) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (54752851963 : Int) * (54752851963 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2997874798082192953369 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G013082P04AtanDown * q11EdgeS002G013082P04AtanDown) = N3.frac (2997874798082192953369) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G013082P04AtanDown ^ 2) = (q11EdgeS002G013082P04AtanDown * q11EdgeS002G013082P04AtanDown) := pow_two q11EdgeS002G013082P04AtanDown
  have hBridge10 : (q11EdgeS002G013082P04AtanDown ^ 2) = N3.frac (2997874798082192953369) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (242140511810196287152465369184697429661015395348052056502239746679258817303807242991124026525737982556377849 : Int) * (2997874798082192953369 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (725906937950511052483508371055229751518920942188433694447170109328727342457236735783086775843127305450254268761118001956401523281 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G013082P04AtanP5 * (q11EdgeS002G013082P04AtanDown ^ 2)) = N3.frac (725906937950511052483508371055229751518920942188433694447170109328727342457236735783086775843127305450254268761118001956401523281) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (725906937950511052483508371055229751518920942188433694447170109328727342457236735783086775843127305450254268761118001956401523281 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (725906937950511052483508371055229751518920942188433694447170109328727342457236735783086775843127305450254268761118001956401523281 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G013082P04AtanP5 * (q11EdgeS002G013082P04AtanDown ^ 2)) = q11EdgeS002G013082P04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G013082P04AtanDown ^ 2) 5 q11EdgeS002G013082P04AtanP5 q11EdgeS002G013082P04AtanP6 q11EdgeS002G013082P04AtanP5_exact hBridge19
def q11EdgeS002G013082P04AtanSeries : QI := ⟨((1873533661813381325546537872683766815514434521309700996379737359713201092573174825643763998758060970897959857028354319767167111960509329174076495133621310397 : Rat) / (45045 * 2 ^ 507)), ((1873533661830822186914773667890624240976971505945949257399751995158071124435079397529200087109278951699379767552431826282079272543477880308533013985458170947 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS002G013082P04AtanShifted : QI := ⟨((1873533661813381325546537872683766815514434521309700996379737359713201092573174825643763998758060970897959857028354319767167111960509329174076495133621310397 : Rat) / (45045 * 2 ^ 507)), ((1873533661830822186914773667890624240976971505945949257399751995158071124435079397529200087109278951699379767552431826282079272543477880308533013985458170947 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS002G013082P04AtanPositive : QI := ⟨((529728388797733571690571330562154498746732759397257170423443019542367531450678610187717733878070389904090243715759661380062372651004394565821834834044818068631376214163721 : Rat) / (859165191650390625 * 2 ^ 507)), ((529728388798066229723229024775330724794339670632459039462204878781217864436841949460750988698722570816284280721407750450965838734957205900614297016992871073263482946649847 : Rat) / (859165191650390625 * 2 ^ 507))⟩
def q11EdgeS002G013082P04AtanValue : QI := ⟨((1617963049875 : Rat) / 1099511627776), ((1617963049877 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_aea468a57f41e74b : q11EdgeS002G013082P04AtanSeries.lo = N3.frac (1873533661813381325546537872683766815514434521309700996379737359713201092573174825643763998758060970897959857028354319767167111960509329174076495133621310397) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G013082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_51913e38500b794d : q11EdgeS002G013082P04AtanSeries.hi = N3.frac (1873533661830822186914773667890624240976971505945949257399751995158071124435079397529200087109278951699379767552431826282079272543477880308533013985458170947) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G013082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G013082P04AtanSeries_exact : atser q11EdgeS002G013082P04AtanRatio = q11EdgeS002G013082P04AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G013082P04AtanRatio q11EdgeS002G013082P04AtanDown q11EdgeS002G013082P04AtanUp q11EdgeS002G013082P04AtanH0 q11EdgeS002G013082P04AtanP6 q11EdgeS002G013082P04AtanSeries
    q11EdgeS002G013082P04AtanDown_exact q11EdgeS002G013082P04AtanUp_exact q11EdgeS002G013082P04AtanH0_exact q11EdgeS002G013082P04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G013082P04AtanDown = N3.frac (54752851963) (549755813888) := rfl
  have hBridge5 : q11EdgeS002G013082P04AtanUp = N3.frac (109505703927) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G013082P04AtanH0 = N3.frac (8709069188353115009685494372278860714219414307832461901489155537468207065116759922717625111423659691759975259463031760797) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_999efac424a9f907
  have hBridge7 : q11EdgeS002G013082P04AtanP6 = N3.frac (725906937950511052483508371055229751518920942188433694447170109328727342457236735783086775843127305450254268761118001956401523281) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_d59b1070aaae7fb2
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (54752851963 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 54752851963 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G013082P04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (54752851963 : Int) * (8709069188353115009685494372278860714219414307832461901489155537468207065116759922717625111423659691759975259463031760797 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (476846376005422669895223184553854071639952040697314897898073222392878441255368657358769448376711019278624136309921892870085367894511 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G013082P04AtanDown * q11EdgeS002G013082P04AtanH0) = N3.frac (476846376005422669895223184553854071639952040697314897898073222392878441255368657358769448376711019278624136309921892870085367894511) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (54752851963 : Int) * (725906937950511052483508371055229751518920942188433694447170109328727342457236735783086775843127305450254268761118001956401523281 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (39745475112518958276824857339258268681868752741143791322907080120354333484751487652376695116921713866280855038186309371493196984392291050603 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G013082P04AtanDown * q11EdgeS002G013082P04AtanP6) = N3.frac (39745475112518958276824857339258268681868752741143791322907080120354333484751487652376695116921713866280855038186309371493196984392291050603) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (39745475112518958276824857339258268681868752741143791322907080120354333484751487652376695116921713866280855038186309371493196984392291050603 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (39745475112518958276824857339258268681868752741143791322907080120354333484751487652376695116921713866280855038186309371493196984392291050603 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G013082P04AtanDown * q11EdgeS002G013082P04AtanP6) / (13 : Rat)) = N3.frac (39745475112518958276824857339258268681868752741143791322907080120354333484751487652376695116921713866280855038186309371493196984392291050603) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((476846376005422669895223184553854071639952040697314897898073222392878441255368657358769448376711019278624136309921892870085367894511 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (39745475112518958276824857339258268681868752741143791322907080120354333484751487652376695116921713866280855038186309371493196984392291050603 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1873533661813381325546537872683766815514434521309700996379737359713201092573174825643763998758060970897959857028354319767167111960509329174076495133621310397 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G013082P04AtanDown * q11EdgeS002G013082P04AtanH0) - ((q11EdgeS002G013082P04AtanDown * q11EdgeS002G013082P04AtanP6) / (13 : Rat))) = N3.frac (1873533661813381325546537872683766815514434521309700996379737359713201092573174825643763998758060970897959857028354319767167111960509329174076495133621310397) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((476846376005422669895223184553854071639952040697314897898073222392878441255368657358769448376711019278624136309921892870085367894511 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (39745475112518958276824857339258268681868752741143791322907080120354333484751487652376695116921713866280855038186309371493196984392291050603 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1873533661813656761689067629064625211775795581111666346836233486187068838638408881174813326567491941395120124505447646092581743084453777029178333710601989187 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G013082P04AtanDown * q11EdgeS002G013082P04AtanH0) + ((q11EdgeS002G013082P04AtanDown * q11EdgeS002G013082P04AtanP6) / (13 : Rat))) = N3.frac (1873533661813656761689067629064625211775795581111666346836233486187068838638408881174813326567491941395120124505447646092581743084453777029178333710601989187) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((109505703927 : Int) * 549755813888 - (54752851963 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS002G013082P04AtanUp - q11EdgeS002G013082P04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((1873533661813656761689067629064625211775795581111666346836233486187068838638408881174813326567491941395120124505447646092581743084453777029178333710601989187 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 507 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1873533661830822186914773667890624240976971505945949257399751995158071124435079397529200087109278951699379767552431826282079272543477880308533013985458170947 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G013082P04AtanDown * q11EdgeS002G013082P04AtanH0) + ((q11EdgeS002G013082P04AtanDown * q11EdgeS002G013082P04AtanP6) / (13 : Rat))) + (q11EdgeS002G013082P04AtanUp - q11EdgeS002G013082P04AtanDown)) = N3.frac (1873533661830822186914773667890624240976971505945949257399751995158071124435079397529200087109278951699379767552431826282079272543477880308533013985458170947) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G013082P04AtanSeries.lo = N3.frac (1873533661813381325546537872683766815514434521309700996379737359713201092573174825643763998758060970897959857028354319767167111960509329174076495133621310397) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_aea468a57f41e74b
  have hBridge52 : q11EdgeS002G013082P04AtanSeries.hi = N3.frac (1873533661830822186914773667890624240976971505945949257399751995158071124435079397529200087109278951699379767552431826282079272543477880308533013985458170947) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_51913e38500b794d
  have hInt53 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (1873533661813381325546537872683766815514434521309700996379737359713201092573174825643763998758060970897959857028354319767167111960509329174076495133621310397 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (1873533661813381325546537872683766815514434521309700996379737359713201092573174825643763998758060970897959857028354319767167111960509329174076495133621310397 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G013082P04AtanDown * q11EdgeS002G013082P04AtanH0) - ((q11EdgeS002G013082P04AtanDown * q11EdgeS002G013082P04AtanP6) / (13 : Rat))) = q11EdgeS002G013082P04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (1873533661830822186914773667890624240976971505945949257399751995158071124435079397529200087109278951699379767552431826282079272543477880308533013985458170947 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (1873533661830822186914773667890624240976971505945949257399751995158071124435079397529200087109278951699379767552431826282079272543477880308533013985458170947 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G013082P04AtanDown * q11EdgeS002G013082P04AtanH0) + ((q11EdgeS002G013082P04AtanDown * q11EdgeS002G013082P04AtanP6) / (13 : Rat))) + (q11EdgeS002G013082P04AtanUp - q11EdgeS002G013082P04AtanDown)) = q11EdgeS002G013082P04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_3862b9d47fb9bed8 : q11EdgeS002G013082P04AtanShifted.lo = N3.frac (1873533661813381325546537872683766815514434521309700996379737359713201092573174825643763998758060970897959857028354319767167111960509329174076495133621310397) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G013082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_93b05087e35a0b2d : q11EdgeS002G013082P04AtanShifted.hi = N3.frac (1873533661830822186914773667890624240976971505945949257399751995158071124435079397529200087109278951699379767552431826282079272543477880308533013985458170947) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G013082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G013082P04AtanShifted_exact : atanS q11EdgeS002G013082P04AtanReduced = q11EdgeS002G013082P04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G013082P04AtanReduced q11EdgeS002G013082P04AtanRatio q11EdgeS002G013082P04AtanIndex q11EdgeS002G013082P04AtanSeries q11EdgeS002G013082P04AtanShifted
    q11EdgeS002G013082P04AtanIndex_exact q11EdgeS002G013082P04AtanRatio_exact q11EdgeS002G013082P04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G013082P04AtanSeries.lo = N3.frac (1873533661813381325546537872683766815514434521309700996379737359713201092573174825643763998758060970897959857028354319767167111960509329174076495133621310397) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_aea468a57f41e74b
  have hBridge5 : q11EdgeS002G013082P04AtanSeries.hi = N3.frac (1873533661830822186914773667890624240976971505945949257399751995158071124435079397529200087109278951699379767552431826282079272543477880308533013985458170947) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_51913e38500b794d
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (1873533661813381325546537872683766815514434521309700996379737359713201092573174825643763998758060970897959857028354319767167111960509329174076495133621310397 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1873533661813381325546537872683766815514434521309700996379737359713201092573174825643763998758060970897959857028354319767167111960509329174076495133621310397 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G013082P04AtanSeries.lo) = N3.frac (1873533661813381325546537872683766815514434521309700996379737359713201092573174825643763998758060970897959857028354319767167111960509329174076495133621310397) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (1873533661830822186914773667890624240976971505945949257399751995158071124435079397529200087109278951699379767552431826282079272543477880308533013985458170947 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1873533661830822186914773667890624240976971505945949257399751995158071124435079397529200087109278951699379767552431826282079272543477880308533013985458170947 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G013082P04AtanSeries.hi) = N3.frac (1873533661830822186914773667890624240976971505945949257399751995158071124435079397529200087109278951699379767552431826282079272543477880308533013985458170947) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G013082P04AtanShifted.lo = N3.frac (1873533661813381325546537872683766815514434521309700996379737359713201092573174825643763998758060970897959857028354319767167111960509329174076495133621310397) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_3862b9d47fb9bed8
  have hBridge17 : q11EdgeS002G013082P04AtanShifted.hi = N3.frac (1873533661830822186914773667890624240976971505945949257399751995158071124435079397529200087109278951699379767552431826282079272543477880308533013985458170947) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_93b05087e35a0b2d
  have hInt18 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (1873533661813381325546537872683766815514434521309700996379737359713201092573174825643763998758060970897959857028354319767167111960509329174076495133621310397 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (1873533661813381325546537872683766815514434521309700996379737359713201092573174825643763998758060970897959857028354319767167111960509329174076495133621310397 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G013082P04AtanSeries.lo) = q11EdgeS002G013082P04AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (1873533661830822186914773667890624240976971505945949257399751995158071124435079397529200087109278951699379767552431826282079272543477880308533013985458170947 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (1873533661830822186914773667890624240976971505945949257399751995158071124435079397529200087109278951699379767552431826282079272543477880308533013985458170947 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G013082P04AtanSeries.hi) = q11EdgeS002G013082P04AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G013082P04AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_7d69df420a1446e6 : q11EdgeS002G013082P04AtanPositive.lo = N3.frac (529728388797733571690571330562154498746732759397257170423443019542367531450678610187717733878070389904090243715759661380062372651004394565821834834044818068631376214163721) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G013082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_bd630a6e43814f58 : q11EdgeS002G013082P04AtanPositive.hi = N3.frac (529728388798066229723229024775330724794339670632459039462204878781217864436841949460750988698722570816284280721407750450965838734957205900614297016992871073263482946649847) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G013082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G013082P04AtanPositive_exact : atanP q11EdgeS002G013082P04AtanMagnitude = q11EdgeS002G013082P04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G013082P04AtanMagnitude q11EdgeS002G013082P04AtanReduced q11EdgeS002G013082P04AtanShifted q11EdgeS002G013082P04AtanPositive
    q11EdgeS002G013082P04AtanReduced_exact q11EdgeS002G013082P04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G013082P04AtanMagnitude = N3.frac (129043319974898194699) (12852051068750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (12852051068750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12852051068749999999 rfl
  have hInt7 : (1 : Int) * 12852051068750000000 < (129043319974898194699 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 116191268906148194698 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G013082P04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G013082P04AtanShifted.lo = N3.frac (1873533661813381325546537872683766815514434521309700996379737359713201092573174825643763998758060970897959857028354319767167111960509329174076495133621310397) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_3862b9d47fb9bed8
  have hBridge24 : q11EdgeS002G013082P04AtanShifted.hi = N3.frac (1873533661830822186914773667890624240976971505945949257399751995158071124435079397529200087109278951699379767552431826282079272543477880308533013985458170947) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_93b05087e35a0b2d
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (1873533661830822186914773667890624240976971505945949257399751995158071124435079397529200087109278951699379767552431826282079272543477880308533013985458170947 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (529728388797733571690571330562154498746732759397257170423443019542367531450678610187717733878070389904090243715759661380062372651004394565821834834044818068631376214163721 : Int) * 100000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G013082P04AtanShifted.hi) = N3.frac (529728388797733571690571330562154498746732759397257170423443019542367531450678610187717733878070389904090243715759661380062372651004394565821834834044818068631376214163721) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (1873533661813381325546537872683766815514434521309700996379737359713201092573174825643763998758060970897959857028354319767167111960509329174076495133621310397 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (529728388798066229723229024775330724794339670632459039462204878781217864436841949460750988698722570816284280721407750450965838734957205900614297016992871073263482946649847 : Int) * 200000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G013082P04AtanShifted.lo) = N3.frac (529728388798066229723229024775330724794339670632459039462204878781217864436841949460750988698722570816284280721407750450965838734957205900614297016992871073263482946649847) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G013082P04AtanPositive.lo = N3.frac (529728388797733571690571330562154498746732759397257170423443019542367531450678610187717733878070389904090243715759661380062372651004394565821834834044818068631376214163721) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_7d69df420a1446e6
  have hBridge46 : q11EdgeS002G013082P04AtanPositive.hi = N3.frac (529728388798066229723229024775330724794339670632459039462204878781217864436841949460750988698722570816284280721407750450965838734957205900614297016992871073263482946649847) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_bd630a6e43814f58
  have hInt47 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (529728388797733571690571330562154498746732759397257170423443019542367531450678610187717733878070389904090243715759661380062372651004394565821834834044818068631376214163721 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (529728388797733571690571330562154498746732759397257170423443019542367531450678610187717733878070389904090243715759661380062372651004394565821834834044818068631376214163721 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G013082P04AtanShifted.hi) = q11EdgeS002G013082P04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (529728388798066229723229024775330724794339670632459039462204878781217864436841949460750988698722570816284280721407750450965838734957205900614297016992871073263482946649847 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (529728388798066229723229024775330724794339670632459039462204878781217864436841949460750988698722570816284280721407750450965838734957205900614297016992871073263482946649847 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G013082P04AtanShifted.lo) = q11EdgeS002G013082P04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G013082P04AtanValue_exact : atanI q11EdgeS002G013082P04AtanArgument = q11EdgeS002G013082P04AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G013082P04AtanArgument q11EdgeS002G013082P04AtanMagnitude q11EdgeS002G013082P04AtanPositive q11EdgeS002G013082P04AtanValue
    q11EdgeS002G013082P04AtanMagnitude_exact q11EdgeS002G013082P04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G013082P04AtanArgument = N3.frac (129043319974898194699) (12852051068750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (12852051068750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12852051068749999999 rfl
  have hInt7 : (0 : Int) * 12852051068750000000 ≤ (129043319974898194699 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 129043319974898194699 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G013082P04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G013082P04AtanPositive.lo = N3.frac (529728388797733571690571330562154498746732759397257170423443019542367531450678610187717733878070389904090243715759661380062372651004394565821834834044818068631376214163721) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_7d69df420a1446e6
  have hBridge10 : q11EdgeS002G013082P04AtanPositive.hi = N3.frac (529728388798066229723229024775330724794339670632459039462204878781217864436841949460750988698722570816284280721407750450965838734957205900614297016992871073263482946649847) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_bd630a6e43814f58
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1617963049875 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) ≤ (529728388797733571690571330562154498746732759397257170423443019542367531450678610187717733878070389904090243715759661380062372651004394565821834834044818068631376214163721 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 293833106146143935467125527650145391233572294333890451062518116498418880716146242404338159346347555135777454428617760954994287197525308661535658353060945742201263275114496 rfl
  have hInt13 : (529728388797733571690571330562154498746732759397257170423443019542367531450678610187717733878070389904090243715759661380062372651004394565821834834044818068631376214163721 : Int) * 1099511627776 < ((1617963049875 : Int)+1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 66151952283254771893089633222899539947088450207149230193035740132172786420202794032958962989639634216912220099033468045518875207526955816216254550414254257798736724885503 rfl
  have hBridge14 : (rdn q11EdgeS002G013082P04AtanPositive.lo) = N3.frac (1617963049875) 1099511627776 := root129_rdn_cert (1617963049875 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1617963049877 : Int)-1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) < (529728388798066229723229024775330724794339670632459039462204878781217864436841949460750988698722570816284280721407750450965838734957205900614297016992871073263482946649847 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 299609422696968359847158215525906301657261368559479061139478260323907262688339714801719413701262521423999100073872004881844987881556442091919815022561087210190240871350271 rfl
  have hInt17 : (529728388798066229723229024775330724794339670632459039462204878781217864436841949460750988698722570816284280721407750450965838734957205900614297016992871073263482946649847 : Int) * 1099511627776 ≤ (1617963049877 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 60375635732430347513056945347138629523399375981560620116075596306684404448009321635577708634724667928690574453779224118668174523495822385832097880914112789809759128649728 rfl
  have hBridge18 : (rup q11EdgeS002G013082P04AtanPositive.hi) = N3.frac (1617963049877) 1099511627776 := root129_rup_cert (1617963049877 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G013082P04AtanValue.lo = N3.frac (1617963049875) (1099511627776) := rfl
  have hBridge20 : q11EdgeS002G013082P04AtanValue.hi = N3.frac (1617963049877) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1617963049875 : Int) * 1099511627776 = (1617963049875 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G013082P04AtanPositive.lo) = q11EdgeS002G013082P04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1617963049877 : Int) * 1099511627776 = (1617963049877 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G013082P04AtanPositive.hi) = q11EdgeS002G013082P04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G013082P04 : EV := ⟨⟨((-79457918827 : Rat) / 137438953472), ((-4966119915 : Rat) / 8589934592)⟩, ⟨((137885885835 : Rat) / 274877906944), ((275771772125 : Rat) / 549755813888)⟩, ⟨((1617963049875 : Rat) / 1099511627776), ((1617963049877 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS002G013082P04AtU_exact : edge q11EdgeS002G013082P04U q11EdgeS002G013082Y = q11EdgeS002G013082P04 := by
  refine q11Edge082_exact q11EdgeS002G013082P04U q11EdgeS002G013082Y q11EdgeS002G013082P04LogArgument q11EdgeS002G013082P04AtanArgument q11EdgeS002G013082P04LogValue q11EdgeS002G013082P04AtanValue q11EdgeS002G013082P04
    q11EdgeS002G013082P04LogArgument_exact q11EdgeS002G013082P04AtanArgument_exact q11EdgeS002G013082P04LogValue_exact q11EdgeS002G013082P04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G013082P04U = N3.frac (129043319974898194699) (78528165991004005000) := rfl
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
  have hInt18 : (0 : Int) * 78528165991004005000 ≤ (129043319974898194699 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 129043319974898194699 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G013082P04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (15705633198200801 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15705633198200800 rfl
  have hInt22 : (0 : Int) * 15705633198200801 ≤ (2570410213750000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2570410213750000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G013082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G013082P04LogValue.lo = N3.frac (137885885835) (137438953472) := rfl
  have hBridge25 : q11EdgeS002G013082P04LogValue.hi = N3.frac (275771772125) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (137885885835 : Int) * (274877906944 : Int) = (137885885835 : Int) * 2 * 137438953472 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G013082P04LogValue.lo) = N3.frac (137885885835) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (275771772125 : Int) * (549755813888 : Int) = (275771772125 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G013082P04LogValue.hi) = N3.frac (275771772125) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G013082P04AtanValue.lo = N3.frac (1617963049875) (1099511627776) := rfl
  have hBridge37 : q11EdgeS002G013082P04AtanValue.hi = N3.frac (1617963049877) (1099511627776) := rfl
  have hInt38 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((137885885835 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-136992021109 : Int) * 274877906944 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G013082P04LogValue.lo) - (1 : Rat)) = N3.frac (-136992021109) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (78528165991004005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (21585657903758184427521310720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (129043319974898194699 : Int) * (-136992021109 : Int) * (21585657903758184427521310720000 : Int) = (-17677905213976694838331399901191 : Int) * 78528165991004005000 * 274877906944 := rfl
  have hBridge47 : (q11EdgeS002G013082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G013082P04LogValue.lo) - (1 : Rat))) = N3.frac (-17677905213976694838331399901191) (21585657903758184427521310720000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (15705633198200801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1079282895187909221376065536 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (2570410213750000 : Int) * (1617963049875 : Int) * (1079282895187909221376065536 : Int) = (259926796804300041298828125 : Int) * 15705633198200801 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS002G013082Y * q11EdgeS002G013082P04AtanValue.lo) = N3.frac (259926796804300041298828125) (1079282895187909221376065536) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (21585657903758184427521310720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1079282895187909221376065536 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (21585657903758184427521310720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-17677905213976694838331399901191 : Int) * 1079282895187909221376065536 + (259926796804300041298828125 : Int) * 21585657903758184427521310720000) * (21585657903758184427521310720000 : Int) = (-12479369277890694012354837401191 : Int) * 21585657903758184427521310720000 * 1079282895187909221376065536 := rfl
  have hBridge57 : ((q11EdgeS002G013082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G013082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS002G013082Y * q11EdgeS002G013082P04AtanValue.lo)) = N3.frac (-12479369277890694012354837401191) (21585657903758184427521310720000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((275771772125 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-273984041763 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G013082P04LogValue.hi) - (1 : Rat)) = N3.frac (-273984041763) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (78528165991004005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2539489165148021697355448320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (129043319974898194699 : Int) * (-273984041763 : Int) * (2539489165148021697355448320000 : Int) = (-2079753551131687005181418894961 : Int) * 78528165991004005000 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS002G013082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G013082P04LogValue.hi) - (1 : Rat))) = N3.frac (-2079753551131687005181418894961) (2539489165148021697355448320000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (15705633198200801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1079282895187909221376065536 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (2570410213750000 : Int) * (1617963049877 : Int) * (1079282895187909221376065536 : Int) = (259926796804621342575546875 : Int) * 15705633198200801 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS002G013082Y * q11EdgeS002G013082P04AtanValue.hi) = N3.frac (259926796804621342575546875) (1079282895187909221376065536) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2539489165148021697355448320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1079282895187909221376065536 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (43171315807516368855042621440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-2079753551131687005181418894961 : Int) * 1079282895187909221376065536 + (259926796804621342575546875 : Int) * 2539489165148021697355448320000) * (43171315807516368855042621440000 : Int) = (-24958738497053825385062246214337 : Int) * 2539489165148021697355448320000 * 1079282895187909221376065536 := rfl
  have hBridge77 : ((q11EdgeS002G013082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G013082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS002G013082Y * q11EdgeS002G013082P04AtanValue.hi)) = N3.frac (-24958738497053825385062246214337) (43171315807516368855042621440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (21585657903758184427521310720000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-635663350616 : Int) * 21585657903758184427521310720000 ≤ (-12479369277890694012354837401191 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2267710504466250127917432438784 rfl
  have hInt80 : (-12479369277890694012354837401191 : Int) * 1099511627776 < ((-635663350616 : Int)+1) * 21585657903758184427521310720000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19317947399291934299603878281215 rfl
  have hBridge81 : (rdn ((q11EdgeS002G013082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G013082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS002G013082Y * q11EdgeS002G013082P04AtanValue.lo))) = N3.frac (-635663350616) 1099511627776 := root129_rdn_cert (-635663350616 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (43171315807516368855042621440000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-635663349120 : Int)-1) * 43171315807516368855042621440000 < (-24958738497053825385062246214337 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 35056282007708583541191095615487 rfl
  have hInt84 : (-24958738497053825385062246214337 : Int) * 1099511627776 ≤ (-635663349120 : Int) * 43171315807516368855042621440000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8115033799807785313851525824512 rfl
  have hBridge85 : (rup ((q11EdgeS002G013082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G013082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS002G013082Y * q11EdgeS002G013082P04AtanValue.hi))) = N3.frac (-635663349120) 1099511627776 := root129_rup_cert (-635663349120 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G013082P04.g.lo = N3.frac (-79457918827) (137438953472) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-635663350616 : Int) * 137438953472 = (-79457918827 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G013082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G013082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS002G013082Y * q11EdgeS002G013082P04AtanValue.lo))) = q11EdgeS002G013082P04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G013082P04.g.hi = N3.frac (-4966119915) (8589934592) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-635663349120 : Int) * 8589934592 = (-4966119915 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G013082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G013082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS002G013082Y * q11EdgeS002G013082P04AtanValue.hi))) = q11EdgeS002G013082P04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G013082P04.l.lo = N3.frac (137885885835) (274877906944) := rfl
  have hInt97 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (137885885835 : Int) * 274877906944 = (137885885835 : Int) * 274877906944 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G013082P04LogValue.lo) = q11EdgeS002G013082P04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G013082P04.l.hi = N3.frac (275771772125) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (275771772125 : Int) * 549755813888 = (275771772125 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G013082P04LogValue.hi) = q11EdgeS002G013082P04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G013082P04.a.lo = N3.frac (1617963049875) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1617963049875 : Int) * 1099511627776 = (1617963049875 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS002G013082P04AtanValue.lo = q11EdgeS002G013082P04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G013082P04.a.hi = N3.frac (1617963049877) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1617963049877 : Int) * 1099511627776 = (1617963049877 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS002G013082P04AtanValue.hi = q11EdgeS002G013082P04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G013082P04_exact : edge (q11EdgeS002G013082X - pinnedEdge 4) q11EdgeS002G013082Y = q11EdgeS002G013082P04 := by
  rw [q11EdgeS002G013082P04U_exact]
  exact q11EdgeS002G013082P04AtU_exact

end Li2Lean.P0.Q11Data
end
