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
def q11EdgeS002G013082F03U : Rat := ((462788025436665215949 : Rat) / 78528165991004005000)
def q11EdgeS002G013082F03LogArgument : Rat := ((214337931704241248958375494769786803970601 : Rat) / 6166672853910678022690587926040025000000)
def q11EdgeS002G013082F03AtanArgument : Rat := ((462788025436665215949 : Rat) / 12852051068750000000)
theorem q11EdgeS002G013082F03U_exact : q11EdgeS002G013082X + frequencyEdge 3 = q11EdgeS002G013082F03U := by
  have hBridge1 : q11EdgeS002G013082X = N3.frac (187939444468151198449) (78528165991004005000) := rfl
  have hBridge2 : frequencyEdge 3 = N3.frac (7) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (78528165991004005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (78528165991004005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((187939444468151198449 : Int) * 2 + (7 : Int) * 78528165991004005000) * (78528165991004005000 : Int) = (462788025436665215949 : Int) * 78528165991004005000 * 2 := rfl
  have hBridge7 : (q11EdgeS002G013082X + frequencyEdge 3) = N3.frac (462788025436665215949) (78528165991004005000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G013082F03U = N3.frac (462788025436665215949) (78528165991004005000) := rfl
  have hInt9 : (78528165991004005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (78528165991004005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (462788025436665215949 : Int) * 78528165991004005000 = (462788025436665215949 : Int) * 78528165991004005000 := rfl
  have hBridge12 : (q11EdgeS002G013082X + frequencyEdge 3) = q11EdgeS002G013082F03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G013082F03LogArgument_exact : q11EdgeS002G013082F03U ^ 2 + q11EdgeS002G013082Y ^ 2 = q11EdgeS002G013082F03LogArgument := by
  have hBridge1 : q11EdgeS002G013082F03U = N3.frac (462788025436665215949) (78528165991004005000) := rfl
  have hInt2 : (78528165991004005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (78528165991004005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6166672853910678022690587926040025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (462788025436665215949 : Int) * (462788025436665215949 : Int) * (6166672853910678022690587926040025000000 : Int) = (214172756487567490941148932269786803970601 : Int) * 78528165991004005000 * 78528165991004005000 := rfl
  have hBridge6 : (q11EdgeS002G013082F03U * q11EdgeS002G013082F03U) = N3.frac (214172756487567490941148932269786803970601) (6166672853910678022690587926040025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G013082F03U ^ 2) = (q11EdgeS002G013082F03U * q11EdgeS002G013082F03U) := pow_two q11EdgeS002G013082F03U
  have hBridge8 : (q11EdgeS002G013082F03U ^ 2) = N3.frac (214172756487567490941148932269786803970601) (6166672853910678022690587926040025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((214172756487567490941148932269786803970601 : Int) * 246666914156427120907623517041601 + (6607008666950320689062500000000 : Int) * 6166672853910678022690587926040025000000) * (6166672853910678022690587926040025000000 : Int) = (214337931704241248958375494769786803970601 : Int) * 6166672853910678022690587926040025000000 * 246666914156427120907623517041601 := rfl
  have hBridge21 : ((q11EdgeS002G013082F03U ^ 2) + (q11EdgeS002G013082Y ^ 2)) = N3.frac (214337931704241248958375494769786803970601) (6166672853910678022690587926040025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G013082F03LogArgument = N3.frac (214337931704241248958375494769786803970601) (6166672853910678022690587926040025000000) := rfl
  have hInt23 : (6166672853910678022690587926040025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6166672853910678022690587926040025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (214337931704241248958375494769786803970601 : Int) * 6166672853910678022690587926040025000000 = (214337931704241248958375494769786803970601 : Int) * 6166672853910678022690587926040025000000 := rfl
  have hBridge26 : ((q11EdgeS002G013082F03U ^ 2) + (q11EdgeS002G013082Y ^ 2)) = q11EdgeS002G013082F03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G013082F03AtanArgument_exact : q11EdgeS002G013082F03U / q11EdgeS002G013082Y = q11EdgeS002G013082F03AtanArgument := by
  have hBridge1 : q11EdgeS002G013082F03U = N3.frac (462788025436665215949) (78528165991004005000) := rfl
  have hBridge2 : q11EdgeS002G013082Y = N3.frac (2570410213750000) (15705633198200801) := rfl
  have hInt3 : (78528165991004005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (15705633198200801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (12852051068750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (2570410213750000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (462788025436665215949 : Int) * 15705633198200801 * (12852051068750000000 : Int) = (462788025436665215949 : Int) * 78528165991004005000 * (2570410213750000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G013082F03U / q11EdgeS002G013082Y) = N3.frac (462788025436665215949) (12852051068750000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G013082F03AtanArgument = N3.frac (462788025436665215949) (12852051068750000000) := rfl
  have hInt10 : (12852051068750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (12852051068750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (462788025436665215949 : Int) * 12852051068750000000 = (462788025436665215949 : Int) * 12852051068750000000 := rfl
  have hBridge13 : (q11EdgeS002G013082F03U / q11EdgeS002G013082Y) = q11EdgeS002G013082F03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G013082F03LogK : Int := 5
def q11EdgeS002G013082F03LogDown : Rat := ((597128745935 : Rat) / 549755813888)
def q11EdgeS002G013082F03LogUp : Rat := ((1194257491871 : Rat) / 1099511627776)
def q11EdgeS002G013082F03LogY : Rat := ((47372932047 : Rat) / 1146884559823)
theorem q11EdgeS002G013082F03LogK_exact : logRed q11EdgeS002G013082F03LogArgument = q11EdgeS002G013082F03LogK := by
  have hBridge1 : q11EdgeS002G013082F03LogArgument = N3.frac (214337931704241248958375494769786803970601) (6166672853910678022690587926040025000000) := rfl
  have hInt2 : (6166672853910678022690587926040025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-2840266093581835703473850319800155610599 : Int) * 214337931704241248958375494769786803970601 + (98720456623858628218587818421773773867232 : Int) * 6166672853910678022690587926040025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G013082F03LogArgument.num = (214337931704241248958375494769786803970601 : Int) ∧ q11EdgeS002G013082F03LogArgument.den = (6166672853910678022690587926040025000000 : Nat) := N3.canonical hInt2 (-2840266093581835703473850319800155610599) (98720456623858628218587818421773773867232) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 137 ≤ 214337931704241248958375494769786803970601 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (214337931704241248958375494769786803970601 : Nat) < 2 ^ (137 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 214337931704241248958375494769786803970601 = 137 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 132 ≤ 6166672853910678022690587926040025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (6166672853910678022690587926040025000000 : Nat) < 2 ^ (132 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 6166672853910678022690587926040025000000 = 132 := N3.log2 hInt8 hInt9
  have hBridge11 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt12 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt13 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge14 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (5 : Int) = (32 : Rat) := hBridge14
  have hBridge16 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge15.trans hBridge11
  have hInt17 : (6166672853910678022690587926040025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (197333531325141696726098813633280800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (214337931704241248958375494769786803970601 : Int) * 1 * (197333531325141696726098813633280800000000 : Int) = (214337931704241248958375494769786803970601 : Int) * 6166672853910678022690587926040025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS002G013082F03LogArgument / pow2z (5 : Int)) = N3.frac (214337931704241248958375494769786803970601) (197333531325141696726098813633280800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (197333531325141696726098813633280800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 197333531325141696726098813633280799999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (214337931704241248958375494769786803970601 : Int) * 3 ≤ (4 : Int) * 197333531325141696726098813633280800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 146320330187843040029268770223762788088197 rfl
  have hBridge42 : (q11EdgeS002G013082F03LogArgument / pow2z (5 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (197333531325141696726098813633280800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 197333531325141696726098813633280799999999 rfl
  have hInt45 : (2 : Int) * 197333531325141696726098813633280800000000 ≤ (214337931704241248958375494769786803970601 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 248346732462440353422928857042798811911803 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G013082F03LogArgument / pow2z (5 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (137 : Int) - 132 = 5 := rfl
  have he : (Nat.log2 q11EdgeS002G013082F03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G013082F03LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 214337931704241248958375494769786803970601 : Int) - (Nat.log2 6166672853910678022690587926040025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G013082F03LogArgument (5) he hBridge42 hBridge46
theorem q11EdgeS002G013082F03LogDown_exact : rdn (q11EdgeS002G013082F03LogArgument / pow2z q11EdgeS002G013082F03LogK) = q11EdgeS002G013082F03LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G013082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS002G013082F03LogK]
  have hBridge8 : pow2z q11EdgeS002G013082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G013082F03LogArgument = N3.frac (214337931704241248958375494769786803970601) (6166672853910678022690587926040025000000) := rfl
  have hInt10 : (6166672853910678022690587926040025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (197333531325141696726098813633280800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (214337931704241248958375494769786803970601 : Int) * 1 * (197333531325141696726098813633280800000000 : Int) = (214337931704241248958375494769786803970601 : Int) * 6166672853910678022690587926040025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS002G013082F03LogArgument / pow2z q11EdgeS002G013082F03LogK) = N3.frac (214337931704241248958375494769786803970601) (197333531325141696726098813633280800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (197333531325141696726098813633280800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1194257491870 : Int) * 197333531325141696726098813633280800000000 ≤ (214337931704241248958375494769786803970601 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 57613240759745183493173050773029559013376 rfl
  have hInt18 : (214337931704241248958375494769786803970601 : Int) * 1099511627776 < ((1194257491870 : Int)+1) * 197333531325141696726098813633280800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 139720290565396513232925762860251240986623 rfl
  have hBridge19 : (rdn (q11EdgeS002G013082F03LogArgument / pow2z q11EdgeS002G013082F03LogK)) = N3.frac (1194257491870) 1099511627776 := root129_rdn_cert (1194257491870 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G013082F03LogDown = N3.frac (597128745935) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1194257491870 : Int) * 549755813888 = (597128745935 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G013082F03LogArgument / pow2z q11EdgeS002G013082F03LogK)) = q11EdgeS002G013082F03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G013082F03LogUp_exact : rup (q11EdgeS002G013082F03LogArgument / pow2z q11EdgeS002G013082F03LogK) = q11EdgeS002G013082F03LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G013082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS002G013082F03LogK]
  have hBridge8 : pow2z q11EdgeS002G013082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G013082F03LogArgument = N3.frac (214337931704241248958375494769786803970601) (6166672853910678022690587926040025000000) := rfl
  have hInt10 : (6166672853910678022690587926040025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (197333531325141696726098813633280800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (214337931704241248958375494769786803970601 : Int) * 1 * (197333531325141696726098813633280800000000 : Int) = (214337931704241248958375494769786803970601 : Int) * 6166672853910678022690587926040025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS002G013082F03LogArgument / pow2z q11EdgeS002G013082F03LogK) = N3.frac (214337931704241248958375494769786803970601) (197333531325141696726098813633280800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (197333531325141696726098813633280800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1194257491871 : Int)-1) * 197333531325141696726098813633280800000000 < (214337931704241248958375494769786803970601 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 57613240759745183493173050773029559013375 rfl
  have hInt18 : (214337931704241248958375494769786803970601 : Int) * 1099511627776 ≤ (1194257491871 : Int) * 197333531325141696726098813633280800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 139720290565396513232925762860251240986624 rfl
  have hBridge19 : (rup (q11EdgeS002G013082F03LogArgument / pow2z q11EdgeS002G013082F03LogK)) = N3.frac (1194257491871) 1099511627776 := root129_rup_cert (1194257491871 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G013082F03LogUp = N3.frac (1194257491871) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1194257491871 : Int) * 1099511627776 = (1194257491871 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G013082F03LogArgument / pow2z q11EdgeS002G013082F03LogK)) = q11EdgeS002G013082F03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G013082F03LogY_exact : logCoordinate q11EdgeS002G013082F03LogDown = q11EdgeS002G013082F03LogY := by
  have hBridge1 : q11EdgeS002G013082F03LogDown = N3.frac (597128745935) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((597128745935 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (47372932047 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS002G013082F03LogDown - (1 : Rat)) = N3.frac (47372932047) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((597128745935 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1146884559823 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS002G013082F03LogDown + (1 : Rat)) = N3.frac (1146884559823) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1146884559823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1146884559823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (47372932047 : Int) * 549755813888 * (1146884559823 : Int) = (47372932047 : Int) * 549755813888 * (1146884559823 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G013082F03LogDown - (1 : Rat)) / (q11EdgeS002G013082F03LogDown + (1 : Rat))) = N3.frac (47372932047) (1146884559823) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G013082F03LogDown = ((q11EdgeS002G013082F03LogDown - (1 : Rat)) / (q11EdgeS002G013082F03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G013082F03LogDown = N3.frac (47372932047) (1146884559823) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G013082F03LogY = N3.frac (47372932047) (1146884559823) := rfl
  have hInt23 : (1146884559823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1146884559823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (47372932047 : Int) * 1146884559823 = (47372932047 : Int) * 1146884559823 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G013082F03LogDown = q11EdgeS002G013082F03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G013082F03LogH0 : Rat := ((216674061924962434275166919739840977294597748110140630580976008701654023901218050585874226882847295032368393351237812487444 : Rat) / 216550778550040322297776369753352425333544486913282749805563402780408383833162495633951918461189789759376699325321378820695)
def q11EdgeS002G013082F03LogH1 : Rat := ((164803047745417537072738762584126360265701045056908000262922459674074567156423761265305186744748183 : Rat) / 493902918210047183508867961964874806183049146371686569924822240438643188286955197045862186584163365)
def q11EdgeS002G013082F03LogH2 : Rat := ((25063433830532829360652180180813658591107623513439831946301646739251016864 : Rat) / 125164429870162526877300463737042368099994734597597736215978447407842735895)
def q11EdgeS002G013082F03LogH3 : Rat := ((19056724123408507057243433779470775390667327724151 : Rat) / 133220036760044828703858956798083275408023212140557)
def q11EdgeS002G013082F03LogH4 : Rat := ((14488983881380928240196500 : Rat) / 130219075162479250113341571)
def q11EdgeS002G013082F03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G013082F03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G013082F03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G013082F03LogP1 : Rat := ((2244194690729679610209 : Rat) / 1315344193560396465791329)
def q11EdgeS002G013082F03LogP2 : Rat := ((5036409809899282313797047513974758177023681 : Rat) / 1730130347533049723426739698676406174130171586241)
def q11EdgeS002G013082F03LogP3 : Rat := ((11302684155714844350374339876820130347642778931329564971842359329 : Rat) / 2275716906730227761405462977037133965454449719956322476654153589233504289)
def q11EdgeS002G013082F03LogP4 : Rat := ((25365423773249725014344040949151244755841576281006238942404736869985235825779634789761 : Rat) / 2993351019454831415205260375544695795048782705282948908635286305688746595678516345732498100510081)
def q11EdgeS002G013082F03LogP5 : Rat := ((56924949360035429452802031880910780221548626633893786047896698596259091419018459094260728716013182144270049 : Rat) / 3937286882728005859959570359151862278791717943877868178282970959643788796966590829708216699294359813806849078642206887649)
def q11EdgeS002G013082F03LogP6 : Rat := ((127750669123847383850045641733901190122662620688542677217244750209591612462802082203524022781283281056690449695376498157153330241 : Rat) / 5178887439577796160255125418728224874887864125912661041764191650211791185742983290414394688787140353164100805750750027933275386447010694981395521)
theorem q11EdgeS002G013082F03LogH6_exact : hsum (q11EdgeS002G013082F03LogY ^ 2) 6 0 = q11EdgeS002G013082F03LogH6 := by
  have hBridge1 : q11EdgeS002G013082F03LogY = N3.frac (47372932047) (1146884559823) := rfl
  have hInt2 : (1146884559823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1146884559823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1315344193560396465791329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (47372932047 : Int) * (47372932047 : Int) * (1315344193560396465791329 : Int) = (2244194690729679610209 : Int) * 1146884559823 * 1146884559823 := rfl
  have hBridge6 : (q11EdgeS002G013082F03LogY * q11EdgeS002G013082F03LogY) = N3.frac (2244194690729679610209) (1315344193560396465791329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G013082F03LogY ^ 2) = (q11EdgeS002G013082F03LogY * q11EdgeS002G013082F03LogY) := pow_two q11EdgeS002G013082F03LogY
  have hBridge8 : (q11EdgeS002G013082F03LogY ^ 2) = N3.frac (2244194690729679610209) (1315344193560396465791329) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G013082F03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G013082F03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G013082F03LogH5_exact : hsum (q11EdgeS002G013082F03LogY ^ 2) 5 1 = q11EdgeS002G013082F03LogH5 := by
  have hBridge1 : q11EdgeS002G013082F03LogY = N3.frac (47372932047) (1146884559823) := rfl
  have hInt2 : (1146884559823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1146884559823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1315344193560396465791329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (47372932047 : Int) * (47372932047 : Int) * (1315344193560396465791329 : Int) = (2244194690729679610209 : Int) * 1146884559823 * 1146884559823 := rfl
  have hBridge6 : (q11EdgeS002G013082F03LogY * q11EdgeS002G013082F03LogY) = N3.frac (2244194690729679610209) (1315344193560396465791329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G013082F03LogY ^ 2) = (q11EdgeS002G013082F03LogY * q11EdgeS002G013082F03LogY) := pow_two q11EdgeS002G013082F03LogY
  have hBridge8 : (q11EdgeS002G013082F03LogY ^ 2) = N3.frac (2244194690729679610209) (1315344193560396465791329) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G013082F03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G013082F03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1315344193560396465791329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2244194690729679610209 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1315344193560396465791329 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G013082F03LogY ^ 2) * q11EdgeS002G013082F03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G013082F03LogY ^ 2) * q11EdgeS002G013082F03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G013082F03LogY ^ 2) * q11EdgeS002G013082F03LogH6)) = q11EdgeS002G013082F03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G013082F03LogY ^ 2) 5 0 q11EdgeS002G013082F03LogH6 q11EdgeS002G013082F03LogH5 q11EdgeS002G013082F03LogH6_exact hBridge32
theorem q11EdgeS002G013082F03LogH4_exact : hsum (q11EdgeS002G013082F03LogY ^ 2) 4 2 = q11EdgeS002G013082F03LogH4 := by
  have hBridge1 : q11EdgeS002G013082F03LogY = N3.frac (47372932047) (1146884559823) := rfl
  have hInt2 : (1146884559823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1146884559823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1315344193560396465791329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (47372932047 : Int) * (47372932047 : Int) * (1315344193560396465791329 : Int) = (2244194690729679610209 : Int) * 1146884559823 * 1146884559823 := rfl
  have hBridge6 : (q11EdgeS002G013082F03LogY * q11EdgeS002G013082F03LogY) = N3.frac (2244194690729679610209) (1315344193560396465791329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G013082F03LogY ^ 2) = (q11EdgeS002G013082F03LogY * q11EdgeS002G013082F03LogY) := pow_two q11EdgeS002G013082F03LogY
  have hBridge8 : (q11EdgeS002G013082F03LogY ^ 2) = N3.frac (2244194690729679610209) (1315344193560396465791329) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G013082F03LogH4 = N3.frac (14488983881380928240196500) (130219075162479250113341571) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G013082F03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1315344193560396465791329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (14468786129164361123704619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2244194690729679610209 : Int) * (1 : Int) * (14468786129164361123704619 : Int) = (2244194690729679610209 : Int) * 1315344193560396465791329 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G013082F03LogY ^ 2) * q11EdgeS002G013082F03LogH5) = N3.frac (2244194690729679610209) (14468786129164361123704619) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (14468786129164361123704619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (130219075162479250113341571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 14468786129164361123704619 + (2244194690729679610209 : Int) * 9) * (130219075162479250113341571 : Int) = (14488983881380928240196500 : Int) * 9 * 14468786129164361123704619 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G013082F03LogY ^ 2) * q11EdgeS002G013082F03LogH5)) = N3.frac (14488983881380928240196500) (130219075162479250113341571) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (130219075162479250113341571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (130219075162479250113341571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (14488983881380928240196500 : Int) * 130219075162479250113341571 = (14488983881380928240196500 : Int) * 130219075162479250113341571 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G013082F03LogY ^ 2) * q11EdgeS002G013082F03LogH5)) = q11EdgeS002G013082F03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G013082F03LogY ^ 2) 4 1 q11EdgeS002G013082F03LogH5 q11EdgeS002G013082F03LogH4 q11EdgeS002G013082F03LogH5_exact hBridge32
theorem q11EdgeS002G013082F03LogH3_exact : hsum (q11EdgeS002G013082F03LogY ^ 2) 3 3 = q11EdgeS002G013082F03LogH3 := by
  have hBridge1 : q11EdgeS002G013082F03LogY = N3.frac (47372932047) (1146884559823) := rfl
  have hInt2 : (1146884559823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1146884559823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1315344193560396465791329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (47372932047 : Int) * (47372932047 : Int) * (1315344193560396465791329 : Int) = (2244194690729679610209 : Int) * 1146884559823 * 1146884559823 := rfl
  have hBridge6 : (q11EdgeS002G013082F03LogY * q11EdgeS002G013082F03LogY) = N3.frac (2244194690729679610209) (1315344193560396465791329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G013082F03LogY ^ 2) = (q11EdgeS002G013082F03LogY * q11EdgeS002G013082F03LogY) := pow_two q11EdgeS002G013082F03LogY
  have hBridge8 : (q11EdgeS002G013082F03LogY ^ 2) = N3.frac (2244194690729679610209) (1315344193560396465791329) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G013082F03LogH3 = N3.frac (19056724123408507057243433779470775390667327724151) (133220036760044828703858956798083275408023212140557) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G013082F03LogH4 = N3.frac (14488983881380928240196500) (130219075162479250113341571) := rfl
  have hInt19 : (1315344193560396465791329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (130219075162479250113341571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (19031433822863546957694136685440467915431887448651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2244194690729679610209 : Int) * (14488983881380928240196500 : Int) * (19031433822863546957694136685440467915431887448651 : Int) = (3612900077851442792756727718615353605062896500 : Int) * 1315344193560396465791329 * 130219075162479250113341571 := rfl
  have hBridge23 : ((q11EdgeS002G013082F03LogY ^ 2) * q11EdgeS002G013082F03LogH4) = N3.frac (3612900077851442792756727718615353605062896500) (19031433822863546957694136685440467915431887448651) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (19031433822863546957694136685440467915431887448651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (133220036760044828703858956798083275408023212140557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 19031433822863546957694136685440467915431887448651 + (3612900077851442792756727718615353605062896500 : Int) * 7) * (133220036760044828703858956798083275408023212140557 : Int) = (19056724123408507057243433779470775390667327724151 : Int) * 7 * 19031433822863546957694136685440467915431887448651 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G013082F03LogY ^ 2) * q11EdgeS002G013082F03LogH4)) = N3.frac (19056724123408507057243433779470775390667327724151) (133220036760044828703858956798083275408023212140557) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (133220036760044828703858956798083275408023212140557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (133220036760044828703858956798083275408023212140557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (19056724123408507057243433779470775390667327724151 : Int) * 133220036760044828703858956798083275408023212140557 = (19056724123408507057243433779470775390667327724151 : Int) * 133220036760044828703858956798083275408023212140557 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G013082F03LogY ^ 2) * q11EdgeS002G013082F03LogH4)) = q11EdgeS002G013082F03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G013082F03LogY ^ 2) 3 2 q11EdgeS002G013082F03LogH4 q11EdgeS002G013082F03LogH3 q11EdgeS002G013082F03LogH4_exact hBridge32
theorem q11EdgeS002G013082F03LogH2_exact : hsum (q11EdgeS002G013082F03LogY ^ 2) 2 4 = q11EdgeS002G013082F03LogH2 := by
  have hBridge1 : q11EdgeS002G013082F03LogY = N3.frac (47372932047) (1146884559823) := rfl
  have hInt2 : (1146884559823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1146884559823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1315344193560396465791329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (47372932047 : Int) * (47372932047 : Int) * (1315344193560396465791329 : Int) = (2244194690729679610209 : Int) * 1146884559823 * 1146884559823 := rfl
  have hBridge6 : (q11EdgeS002G013082F03LogY * q11EdgeS002G013082F03LogY) = N3.frac (2244194690729679610209) (1315344193560396465791329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G013082F03LogY ^ 2) = (q11EdgeS002G013082F03LogY * q11EdgeS002G013082F03LogY) := pow_two q11EdgeS002G013082F03LogY
  have hBridge8 : (q11EdgeS002G013082F03LogY ^ 2) = N3.frac (2244194690729679610209) (1315344193560396465791329) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G013082F03LogH2 = N3.frac (25063433830532829360652180180813658591107623513439831946301646739251016864) (125164429870162526877300463737042368099994734597597736215978447407842735895) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G013082F03LogH3 = N3.frac (19056724123408507057243433779470775390667327724151) (133220036760044828703858956798083275408023212140557) := rfl
  have hInt19 : (1315344193560396465791329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (133220036760044828703858956798083275408023212140557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (25032885974032505375460092747408473619998946919519547243195689481568547179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2244194690729679610209 : Int) * (19056724123408507057243433779470775390667327724151 : Int) * (25032885974032505375460092747408473619998946919519547243195689481568547179 : Int) = (6109571300064797038417486681036994221735318784056940621191451536493937 : Int) * 1315344193560396465791329 * 133220036760044828703858956798083275408023212140557 := rfl
  have hBridge23 : ((q11EdgeS002G013082F03LogY ^ 2) * q11EdgeS002G013082F03LogH3) = N3.frac (6109571300064797038417486681036994221735318784056940621191451536493937) (25032885974032505375460092747408473619998946919519547243195689481568547179) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (25032885974032505375460092747408473619998946919519547243195689481568547179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (125164429870162526877300463737042368099994734597597736215978447407842735895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 25032885974032505375460092747408473619998946919519547243195689481568547179 + (6109571300064797038417486681036994221735318784056940621191451536493937 : Int) * 5) * (125164429870162526877300463737042368099994734597597736215978447407842735895 : Int) = (25063433830532829360652180180813658591107623513439831946301646739251016864 : Int) * 5 * 25032885974032505375460092747408473619998946919519547243195689481568547179 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G013082F03LogY ^ 2) * q11EdgeS002G013082F03LogH3)) = N3.frac (25063433830532829360652180180813658591107623513439831946301646739251016864) (125164429870162526877300463737042368099994734597597736215978447407842735895) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (125164429870162526877300463737042368099994734597597736215978447407842735895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (125164429870162526877300463737042368099994734597597736215978447407842735895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (25063433830532829360652180180813658591107623513439831946301646739251016864 : Int) * 125164429870162526877300463737042368099994734597597736215978447407842735895 = (25063433830532829360652180180813658591107623513439831946301646739251016864 : Int) * 125164429870162526877300463737042368099994734597597736215978447407842735895 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G013082F03LogY ^ 2) * q11EdgeS002G013082F03LogH3)) = q11EdgeS002G013082F03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G013082F03LogY ^ 2) 2 3 q11EdgeS002G013082F03LogH3 q11EdgeS002G013082F03LogH2 q11EdgeS002G013082F03LogH3_exact hBridge32
theorem q11EdgeS002G013082F03LogH1_exact : hsum (q11EdgeS002G013082F03LogY ^ 2) 1 5 = q11EdgeS002G013082F03LogH1 := by
  have hBridge1 : q11EdgeS002G013082F03LogY = N3.frac (47372932047) (1146884559823) := rfl
  have hInt2 : (1146884559823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1146884559823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1315344193560396465791329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (47372932047 : Int) * (47372932047 : Int) * (1315344193560396465791329 : Int) = (2244194690729679610209 : Int) * 1146884559823 * 1146884559823 := rfl
  have hBridge6 : (q11EdgeS002G013082F03LogY * q11EdgeS002G013082F03LogY) = N3.frac (2244194690729679610209) (1315344193560396465791329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G013082F03LogY ^ 2) = (q11EdgeS002G013082F03LogY * q11EdgeS002G013082F03LogY) := pow_two q11EdgeS002G013082F03LogY
  have hBridge8 : (q11EdgeS002G013082F03LogY ^ 2) = N3.frac (2244194690729679610209) (1315344193560396465791329) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G013082F03LogH1 = N3.frac (164803047745417537072738762584126360265701045056908000262922459674074567156423761265305186744748183) (493902918210047183508867961964874806183049146371686569924822240438643188286955197045862186584163365) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G013082F03LogH2 = N3.frac (25063433830532829360652180180813658591107623513439831946301646739251016864) (125164429870162526877300463737042368099994734597597736215978447407842735895) := rfl
  have hInt19 : (1315344193560396465791329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (125164429870162526877300463737042368099994734597597736215978447407842735895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (164634306070015727836289320654958268727683048790562189974940746812881062762318399015287395528054455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2244194690729679610209 : Int) * (25063433830532829360652180180813658591107623513439831946301646739251016864 : Int) * (164634306070015727836289320654958268727683048790562189974940746812881062762318399015287395528054455 : Int) = (56247225133936412149813976389363846005998755448603429327237620397834798035120750005930405564576 : Int) * 1315344193560396465791329 * 125164429870162526877300463737042368099994734597597736215978447407842735895 := rfl
  have hBridge23 : ((q11EdgeS002G013082F03LogY ^ 2) * q11EdgeS002G013082F03LogH2) = N3.frac (56247225133936412149813976389363846005998755448603429327237620397834798035120750005930405564576) (164634306070015727836289320654958268727683048790562189974940746812881062762318399015287395528054455) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (164634306070015727836289320654958268727683048790562189974940746812881062762318399015287395528054455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (493902918210047183508867961964874806183049146371686569924822240438643188286955197045862186584163365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 164634306070015727836289320654958268727683048790562189974940746812881062762318399015287395528054455 + (56247225133936412149813976389363846005998755448603429327237620397834798035120750005930405564576 : Int) * 3) * (493902918210047183508867961964874806183049146371686569924822240438643188286955197045862186584163365 : Int) = (164803047745417537072738762584126360265701045056908000262922459674074567156423761265305186744748183 : Int) * 3 * 164634306070015727836289320654958268727683048790562189974940746812881062762318399015287395528054455 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G013082F03LogY ^ 2) * q11EdgeS002G013082F03LogH2)) = N3.frac (164803047745417537072738762584126360265701045056908000262922459674074567156423761265305186744748183) (493902918210047183508867961964874806183049146371686569924822240438643188286955197045862186584163365) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (493902918210047183508867961964874806183049146371686569924822240438643188286955197045862186584163365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (493902918210047183508867961964874806183049146371686569924822240438643188286955197045862186584163365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (164803047745417537072738762584126360265701045056908000262922459674074567156423761265305186744748183 : Int) * 493902918210047183508867961964874806183049146371686569924822240438643188286955197045862186584163365 = (164803047745417537072738762584126360265701045056908000262922459674074567156423761265305186744748183 : Int) * 493902918210047183508867961964874806183049146371686569924822240438643188286955197045862186584163365 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G013082F03LogY ^ 2) * q11EdgeS002G013082F03LogH2)) = q11EdgeS002G013082F03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G013082F03LogY ^ 2) 1 4 q11EdgeS002G013082F03LogH2 q11EdgeS002G013082F03LogH1 q11EdgeS002G013082F03LogH2_exact hBridge32
theorem q11EdgeS002G013082F03LogH0_exact : hsum (q11EdgeS002G013082F03LogY ^ 2) 0 6 = q11EdgeS002G013082F03LogH0 := by
  have hBridge1 : q11EdgeS002G013082F03LogY = N3.frac (47372932047) (1146884559823) := rfl
  have hInt2 : (1146884559823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1146884559823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1315344193560396465791329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (47372932047 : Int) * (47372932047 : Int) * (1315344193560396465791329 : Int) = (2244194690729679610209 : Int) * 1146884559823 * 1146884559823 := rfl
  have hBridge6 : (q11EdgeS002G013082F03LogY * q11EdgeS002G013082F03LogY) = N3.frac (2244194690729679610209) (1315344193560396465791329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G013082F03LogY ^ 2) = (q11EdgeS002G013082F03LogY * q11EdgeS002G013082F03LogY) := pow_two q11EdgeS002G013082F03LogY
  have hBridge8 : (q11EdgeS002G013082F03LogY ^ 2) = N3.frac (2244194690729679610209) (1315344193560396465791329) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G013082F03LogH0 = N3.frac (216674061924962434275166919739840977294597748110140630580976008701654023901218050585874226882847295032368393351237812487444) (216550778550040322297776369753352425333544486913282749805563402780408383833162495633951918461189789759376699325321378820695) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G013082F03LogH1 = N3.frac (164803047745417537072738762584126360265701045056908000262922459674074567156423761265305186744748183) (493902918210047183508867961964874806183049146371686569924822240438643188286955197045862186584163365) := rfl
  have hInt19 : (1315344193560396465791329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (493902918210047183508867961964874806183049146371686569924822240438643188286955197045862186584163365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (216550778550040322297776369753352425333544486913282749805563402780408383833162495633951918461189789759376699325321378820695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2244194690729679610209 : Int) * (164803047745417537072738762584126360265701045056908000262922459674074567156423761265305186744748183 : Int) * (216550778550040322297776369753352425333544486913282749805563402780408383833162495633951918461189789759376699325321378820695 : Int) = (123283374922111977390549986488551961053261196857880775412605921245640068055554951922308421657505272991694025916433666749 : Int) * 1315344193560396465791329 * 493902918210047183508867961964874806183049146371686569924822240438643188286955197045862186584163365 := rfl
  have hBridge23 : ((q11EdgeS002G013082F03LogY ^ 2) * q11EdgeS002G013082F03LogH1) = N3.frac (123283374922111977390549986488551961053261196857880775412605921245640068055554951922308421657505272991694025916433666749) (216550778550040322297776369753352425333544486913282749805563402780408383833162495633951918461189789759376699325321378820695) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (216550778550040322297776369753352425333544486913282749805563402780408383833162495633951918461189789759376699325321378820695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (216550778550040322297776369753352425333544486913282749805563402780408383833162495633951918461189789759376699325321378820695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 216550778550040322297776369753352425333544486913282749805563402780408383833162495633951918461189789759376699325321378820695 + (123283374922111977390549986488551961053261196857880775412605921245640068055554951922308421657505272991694025916433666749 : Int) * 1) * (216550778550040322297776369753352425333544486913282749805563402780408383833162495633951918461189789759376699325321378820695 : Int) = (216674061924962434275166919739840977294597748110140630580976008701654023901218050585874226882847295032368393351237812487444 : Int) * 1 * 216550778550040322297776369753352425333544486913282749805563402780408383833162495633951918461189789759376699325321378820695 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G013082F03LogY ^ 2) * q11EdgeS002G013082F03LogH1)) = N3.frac (216674061924962434275166919739840977294597748110140630580976008701654023901218050585874226882847295032368393351237812487444) (216550778550040322297776369753352425333544486913282749805563402780408383833162495633951918461189789759376699325321378820695) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (216550778550040322297776369753352425333544486913282749805563402780408383833162495633951918461189789759376699325321378820695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (216550778550040322297776369753352425333544486913282749805563402780408383833162495633951918461189789759376699325321378820695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (216674061924962434275166919739840977294597748110140630580976008701654023901218050585874226882847295032368393351237812487444 : Int) * 216550778550040322297776369753352425333544486913282749805563402780408383833162495633951918461189789759376699325321378820695 = (216674061924962434275166919739840977294597748110140630580976008701654023901218050585874226882847295032368393351237812487444 : Int) * 216550778550040322297776369753352425333544486913282749805563402780408383833162495633951918461189789759376699325321378820695 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G013082F03LogY ^ 2) * q11EdgeS002G013082F03LogH1)) = q11EdgeS002G013082F03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G013082F03LogY ^ 2) 0 5 q11EdgeS002G013082F03LogH1 q11EdgeS002G013082F03LogH0 q11EdgeS002G013082F03LogH1_exact hBridge32
theorem q11EdgeS002G013082F03LogP0_exact : (q11EdgeS002G013082F03LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G013082F03LogP0 := by
  have hBridge1 : q11EdgeS002G013082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G013082F03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G013082F03LogP1_exact : (q11EdgeS002G013082F03LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G013082F03LogP1 := by
  have hBridge1 : q11EdgeS002G013082F03LogP1 = N3.frac (2244194690729679610209) (1315344193560396465791329) := rfl
  have hBridge2 : q11EdgeS002G013082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G013082F03LogY = N3.frac (47372932047) (1146884559823) := rfl
  have hInt4 : (1146884559823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1146884559823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1315344193560396465791329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (47372932047 : Int) * (47372932047 : Int) * (1315344193560396465791329 : Int) = (2244194690729679610209 : Int) * 1146884559823 * 1146884559823 := rfl
  have hBridge8 : (q11EdgeS002G013082F03LogY * q11EdgeS002G013082F03LogY) = N3.frac (2244194690729679610209) (1315344193560396465791329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G013082F03LogY ^ 2) = (q11EdgeS002G013082F03LogY * q11EdgeS002G013082F03LogY) := pow_two q11EdgeS002G013082F03LogY
  have hBridge10 : (q11EdgeS002G013082F03LogY ^ 2) = N3.frac (2244194690729679610209) (1315344193560396465791329) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1315344193560396465791329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1315344193560396465791329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (2244194690729679610209 : Int) * (1315344193560396465791329 : Int) = (2244194690729679610209 : Int) * 1 * 1315344193560396465791329 := rfl
  have hBridge15 : (q11EdgeS002G013082F03LogP0 * (q11EdgeS002G013082F03LogY ^ 2)) = N3.frac (2244194690729679610209) (1315344193560396465791329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1315344193560396465791329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1315344193560396465791329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2244194690729679610209 : Int) * 1315344193560396465791329 = (2244194690729679610209 : Int) * 1315344193560396465791329 := rfl
  have hBridge19 : (q11EdgeS002G013082F03LogP0 * (q11EdgeS002G013082F03LogY ^ 2)) = q11EdgeS002G013082F03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G013082F03LogY ^ 2) 0 q11EdgeS002G013082F03LogP0 q11EdgeS002G013082F03LogP1 q11EdgeS002G013082F03LogP0_exact hBridge19
theorem q11EdgeS002G013082F03LogP2_exact : (q11EdgeS002G013082F03LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G013082F03LogP2 := by
  have hBridge1 : q11EdgeS002G013082F03LogP2 = N3.frac (5036409809899282313797047513974758177023681) (1730130347533049723426739698676406174130171586241) := rfl
  have hBridge2 : q11EdgeS002G013082F03LogP1 = N3.frac (2244194690729679610209) (1315344193560396465791329) := rfl
  have hBridge3 : q11EdgeS002G013082F03LogY = N3.frac (47372932047) (1146884559823) := rfl
  have hInt4 : (1146884559823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1146884559823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1315344193560396465791329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (47372932047 : Int) * (47372932047 : Int) * (1315344193560396465791329 : Int) = (2244194690729679610209 : Int) * 1146884559823 * 1146884559823 := rfl
  have hBridge8 : (q11EdgeS002G013082F03LogY * q11EdgeS002G013082F03LogY) = N3.frac (2244194690729679610209) (1315344193560396465791329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G013082F03LogY ^ 2) = (q11EdgeS002G013082F03LogY * q11EdgeS002G013082F03LogY) := pow_two q11EdgeS002G013082F03LogY
  have hBridge10 : (q11EdgeS002G013082F03LogY ^ 2) = N3.frac (2244194690729679610209) (1315344193560396465791329) := hBridge9.trans hBridge8
  have hInt11 : (1315344193560396465791329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1315344193560396465791329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1730130347533049723426739698676406174130171586241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2244194690729679610209 : Int) * (2244194690729679610209 : Int) * (1730130347533049723426739698676406174130171586241 : Int) = (5036409809899282313797047513974758177023681 : Int) * 1315344193560396465791329 * 1315344193560396465791329 := rfl
  have hBridge15 : (q11EdgeS002G013082F03LogP1 * (q11EdgeS002G013082F03LogY ^ 2)) = N3.frac (5036409809899282313797047513974758177023681) (1730130347533049723426739698676406174130171586241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1730130347533049723426739698676406174130171586241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1730130347533049723426739698676406174130171586241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5036409809899282313797047513974758177023681 : Int) * 1730130347533049723426739698676406174130171586241 = (5036409809899282313797047513974758177023681 : Int) * 1730130347533049723426739698676406174130171586241 := rfl
  have hBridge19 : (q11EdgeS002G013082F03LogP1 * (q11EdgeS002G013082F03LogY ^ 2)) = q11EdgeS002G013082F03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G013082F03LogY ^ 2) 1 q11EdgeS002G013082F03LogP1 q11EdgeS002G013082F03LogP2 q11EdgeS002G013082F03LogP1_exact hBridge19
theorem q11EdgeS002G013082F03LogP3_exact : (q11EdgeS002G013082F03LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G013082F03LogP3 := by
  have hBridge1 : q11EdgeS002G013082F03LogP3 = N3.frac (11302684155714844350374339876820130347642778931329564971842359329) (2275716906730227761405462977037133965454449719956322476654153589233504289) := rfl
  have hBridge2 : q11EdgeS002G013082F03LogP2 = N3.frac (5036409809899282313797047513974758177023681) (1730130347533049723426739698676406174130171586241) := rfl
  have hBridge3 : q11EdgeS002G013082F03LogY = N3.frac (47372932047) (1146884559823) := rfl
  have hInt4 : (1146884559823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1146884559823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1315344193560396465791329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (47372932047 : Int) * (47372932047 : Int) * (1315344193560396465791329 : Int) = (2244194690729679610209 : Int) * 1146884559823 * 1146884559823 := rfl
  have hBridge8 : (q11EdgeS002G013082F03LogY * q11EdgeS002G013082F03LogY) = N3.frac (2244194690729679610209) (1315344193560396465791329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G013082F03LogY ^ 2) = (q11EdgeS002G013082F03LogY * q11EdgeS002G013082F03LogY) := pow_two q11EdgeS002G013082F03LogY
  have hBridge10 : (q11EdgeS002G013082F03LogY ^ 2) = N3.frac (2244194690729679610209) (1315344193560396465791329) := hBridge9.trans hBridge8
  have hInt11 : (1730130347533049723426739698676406174130171586241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1315344193560396465791329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2275716906730227761405462977037133965454449719956322476654153589233504289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5036409809899282313797047513974758177023681 : Int) * (2244194690729679610209 : Int) * (2275716906730227761405462977037133965454449719956322476654153589233504289 : Int) = (11302684155714844350374339876820130347642778931329564971842359329 : Int) * 1730130347533049723426739698676406174130171586241 * 1315344193560396465791329 := rfl
  have hBridge15 : (q11EdgeS002G013082F03LogP2 * (q11EdgeS002G013082F03LogY ^ 2)) = N3.frac (11302684155714844350374339876820130347642778931329564971842359329) (2275716906730227761405462977037133965454449719956322476654153589233504289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2275716906730227761405462977037133965454449719956322476654153589233504289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2275716906730227761405462977037133965454449719956322476654153589233504289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (11302684155714844350374339876820130347642778931329564971842359329 : Int) * 2275716906730227761405462977037133965454449719956322476654153589233504289 = (11302684155714844350374339876820130347642778931329564971842359329 : Int) * 2275716906730227761405462977037133965454449719956322476654153589233504289 := rfl
  have hBridge19 : (q11EdgeS002G013082F03LogP2 * (q11EdgeS002G013082F03LogY ^ 2)) = q11EdgeS002G013082F03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G013082F03LogY ^ 2) 2 q11EdgeS002G013082F03LogP2 q11EdgeS002G013082F03LogP3 q11EdgeS002G013082F03LogP2_exact hBridge19
theorem q11EdgeS002G013082F03LogP4_exact : (q11EdgeS002G013082F03LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G013082F03LogP4 := by
  have hBridge1 : q11EdgeS002G013082F03LogP4 = N3.frac (25365423773249725014344040949151244755841576281006238942404736869985235825779634789761) (2993351019454831415205260375544695795048782705282948908635286305688746595678516345732498100510081) := rfl
  have hBridge2 : q11EdgeS002G013082F03LogP3 = N3.frac (11302684155714844350374339876820130347642778931329564971842359329) (2275716906730227761405462977037133965454449719956322476654153589233504289) := rfl
  have hBridge3 : q11EdgeS002G013082F03LogY = N3.frac (47372932047) (1146884559823) := rfl
  have hInt4 : (1146884559823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1146884559823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1315344193560396465791329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (47372932047 : Int) * (47372932047 : Int) * (1315344193560396465791329 : Int) = (2244194690729679610209 : Int) * 1146884559823 * 1146884559823 := rfl
  have hBridge8 : (q11EdgeS002G013082F03LogY * q11EdgeS002G013082F03LogY) = N3.frac (2244194690729679610209) (1315344193560396465791329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G013082F03LogY ^ 2) = (q11EdgeS002G013082F03LogY * q11EdgeS002G013082F03LogY) := pow_two q11EdgeS002G013082F03LogY
  have hBridge10 : (q11EdgeS002G013082F03LogY ^ 2) = N3.frac (2244194690729679610209) (1315344193560396465791329) := hBridge9.trans hBridge8
  have hInt11 : (2275716906730227761405462977037133965454449719956322476654153589233504289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1315344193560396465791329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2993351019454831415205260375544695795048782705282948908635286305688746595678516345732498100510081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11302684155714844350374339876820130347642778931329564971842359329 : Int) * (2244194690729679610209 : Int) * (2993351019454831415205260375544695795048782705282948908635286305688746595678516345732498100510081 : Int) = (25365423773249725014344040949151244755841576281006238942404736869985235825779634789761 : Int) * 2275716906730227761405462977037133965454449719956322476654153589233504289 * 1315344193560396465791329 := rfl
  have hBridge15 : (q11EdgeS002G013082F03LogP3 * (q11EdgeS002G013082F03LogY ^ 2)) = N3.frac (25365423773249725014344040949151244755841576281006238942404736869985235825779634789761) (2993351019454831415205260375544695795048782705282948908635286305688746595678516345732498100510081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2993351019454831415205260375544695795048782705282948908635286305688746595678516345732498100510081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2993351019454831415205260375544695795048782705282948908635286305688746595678516345732498100510081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (25365423773249725014344040949151244755841576281006238942404736869985235825779634789761 : Int) * 2993351019454831415205260375544695795048782705282948908635286305688746595678516345732498100510081 = (25365423773249725014344040949151244755841576281006238942404736869985235825779634789761 : Int) * 2993351019454831415205260375544695795048782705282948908635286305688746595678516345732498100510081 := rfl
  have hBridge19 : (q11EdgeS002G013082F03LogP3 * (q11EdgeS002G013082F03LogY ^ 2)) = q11EdgeS002G013082F03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G013082F03LogY ^ 2) 3 q11EdgeS002G013082F03LogP3 q11EdgeS002G013082F03LogP4 q11EdgeS002G013082F03LogP3_exact hBridge19
theorem q11EdgeS002G013082F03LogP5_exact : (q11EdgeS002G013082F03LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G013082F03LogP5 := by
  have hBridge1 : q11EdgeS002G013082F03LogP5 = N3.frac (56924949360035429452802031880910780221548626633893786047896698596259091419018459094260728716013182144270049) (3937286882728005859959570359151862278791717943877868178282970959643788796966590829708216699294359813806849078642206887649) := rfl
  have hBridge2 : q11EdgeS002G013082F03LogP4 = N3.frac (25365423773249725014344040949151244755841576281006238942404736869985235825779634789761) (2993351019454831415205260375544695795048782705282948908635286305688746595678516345732498100510081) := rfl
  have hBridge3 : q11EdgeS002G013082F03LogY = N3.frac (47372932047) (1146884559823) := rfl
  have hInt4 : (1146884559823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1146884559823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1315344193560396465791329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (47372932047 : Int) * (47372932047 : Int) * (1315344193560396465791329 : Int) = (2244194690729679610209 : Int) * 1146884559823 * 1146884559823 := rfl
  have hBridge8 : (q11EdgeS002G013082F03LogY * q11EdgeS002G013082F03LogY) = N3.frac (2244194690729679610209) (1315344193560396465791329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G013082F03LogY ^ 2) = (q11EdgeS002G013082F03LogY * q11EdgeS002G013082F03LogY) := pow_two q11EdgeS002G013082F03LogY
  have hBridge10 : (q11EdgeS002G013082F03LogY ^ 2) = N3.frac (2244194690729679610209) (1315344193560396465791329) := hBridge9.trans hBridge8
  have hInt11 : (2993351019454831415205260375544695795048782705282948908635286305688746595678516345732498100510081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1315344193560396465791329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3937286882728005859959570359151862278791717943877868178282970959643788796966590829708216699294359813806849078642206887649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (25365423773249725014344040949151244755841576281006238942404736869985235825779634789761 : Int) * (2244194690729679610209 : Int) * (3937286882728005859959570359151862278791717943877868178282970959643788796966590829708216699294359813806849078642206887649 : Int) = (56924949360035429452802031880910780221548626633893786047896698596259091419018459094260728716013182144270049 : Int) * 2993351019454831415205260375544695795048782705282948908635286305688746595678516345732498100510081 * 1315344193560396465791329 := rfl
  have hBridge15 : (q11EdgeS002G013082F03LogP4 * (q11EdgeS002G013082F03LogY ^ 2)) = N3.frac (56924949360035429452802031880910780221548626633893786047896698596259091419018459094260728716013182144270049) (3937286882728005859959570359151862278791717943877868178282970959643788796966590829708216699294359813806849078642206887649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3937286882728005859959570359151862278791717943877868178282970959643788796966590829708216699294359813806849078642206887649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3937286882728005859959570359151862278791717943877868178282970959643788796966590829708216699294359813806849078642206887649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (56924949360035429452802031880910780221548626633893786047896698596259091419018459094260728716013182144270049 : Int) * 3937286882728005859959570359151862278791717943877868178282970959643788796966590829708216699294359813806849078642206887649 = (56924949360035429452802031880910780221548626633893786047896698596259091419018459094260728716013182144270049 : Int) * 3937286882728005859959570359151862278791717943877868178282970959643788796966590829708216699294359813806849078642206887649 := rfl
  have hBridge19 : (q11EdgeS002G013082F03LogP4 * (q11EdgeS002G013082F03LogY ^ 2)) = q11EdgeS002G013082F03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G013082F03LogY ^ 2) 4 q11EdgeS002G013082F03LogP4 q11EdgeS002G013082F03LogP5 q11EdgeS002G013082F03LogP4_exact hBridge19
theorem q11EdgeS002G013082F03LogP6_exact : (q11EdgeS002G013082F03LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G013082F03LogP6 := by
  have hBridge1 : q11EdgeS002G013082F03LogP6 = N3.frac (127750669123847383850045641733901190122662620688542677217244750209591612462802082203524022781283281056690449695376498157153330241) (5178887439577796160255125418728224874887864125912661041764191650211791185742983290414394688787140353164100805750750027933275386447010694981395521) := rfl
  have hBridge2 : q11EdgeS002G013082F03LogP5 = N3.frac (56924949360035429452802031880910780221548626633893786047896698596259091419018459094260728716013182144270049) (3937286882728005859959570359151862278791717943877868178282970959643788796966590829708216699294359813806849078642206887649) := rfl
  have hBridge3 : q11EdgeS002G013082F03LogY = N3.frac (47372932047) (1146884559823) := rfl
  have hInt4 : (1146884559823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1146884559823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1315344193560396465791329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (47372932047 : Int) * (47372932047 : Int) * (1315344193560396465791329 : Int) = (2244194690729679610209 : Int) * 1146884559823 * 1146884559823 := rfl
  have hBridge8 : (q11EdgeS002G013082F03LogY * q11EdgeS002G013082F03LogY) = N3.frac (2244194690729679610209) (1315344193560396465791329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G013082F03LogY ^ 2) = (q11EdgeS002G013082F03LogY * q11EdgeS002G013082F03LogY) := pow_two q11EdgeS002G013082F03LogY
  have hBridge10 : (q11EdgeS002G013082F03LogY ^ 2) = N3.frac (2244194690729679610209) (1315344193560396465791329) := hBridge9.trans hBridge8
  have hInt11 : (3937286882728005859959570359151862278791717943877868178282970959643788796966590829708216699294359813806849078642206887649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1315344193560396465791329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5178887439577796160255125418728224874887864125912661041764191650211791185742983290414394688787140353164100805750750027933275386447010694981395521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (56924949360035429452802031880910780221548626633893786047896698596259091419018459094260728716013182144270049 : Int) * (2244194690729679610209 : Int) * (5178887439577796160255125418728224874887864125912661041764191650211791185742983290414394688787140353164100805750750027933275386447010694981395521 : Int) = (127750669123847383850045641733901190122662620688542677217244750209591612462802082203524022781283281056690449695376498157153330241 : Int) * 3937286882728005859959570359151862278791717943877868178282970959643788796966590829708216699294359813806849078642206887649 * 1315344193560396465791329 := rfl
  have hBridge15 : (q11EdgeS002G013082F03LogP5 * (q11EdgeS002G013082F03LogY ^ 2)) = N3.frac (127750669123847383850045641733901190122662620688542677217244750209591612462802082203524022781283281056690449695376498157153330241) (5178887439577796160255125418728224874887864125912661041764191650211791185742983290414394688787140353164100805750750027933275386447010694981395521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5178887439577796160255125418728224874887864125912661041764191650211791185742983290414394688787140353164100805750750027933275386447010694981395521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5178887439577796160255125418728224874887864125912661041764191650211791185742983290414394688787140353164100805750750027933275386447010694981395521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (127750669123847383850045641733901190122662620688542677217244750209591612462802082203524022781283281056690449695376498157153330241 : Int) * 5178887439577796160255125418728224874887864125912661041764191650211791185742983290414394688787140353164100805750750027933275386447010694981395521 = (127750669123847383850045641733901190122662620688542677217244750209591612462802082203524022781283281056690449695376498157153330241 : Int) * 5178887439577796160255125418728224874887864125912661041764191650211791185742983290414394688787140353164100805750750027933275386447010694981395521 := rfl
  have hBridge19 : (q11EdgeS002G013082F03LogP5 * (q11EdgeS002G013082F03LogY ^ 2)) = q11EdgeS002G013082F03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G013082F03LogY ^ 2) 5 q11EdgeS002G013082F03LogP5 q11EdgeS002G013082F03LogP6 q11EdgeS002G013082F03LogP5_exact hBridge19
def q11EdgeS002G013082F03LogPositive : QI := ⟨((3901500949885 : Rat) / 1099511627776), ((3901500949887 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G013082F03LogPositive_exact : logPos q11EdgeS002G013082F03LogArgument q11EdgeS002G013082F03LogK = q11EdgeS002G013082F03LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G013082F03LogArgument q11EdgeS002G013082F03LogK q11EdgeS002G013082F03LogDown q11EdgeS002G013082F03LogUp q11EdgeS002G013082F03LogY q11EdgeS002G013082F03LogH0 q11EdgeS002G013082F03LogP6 q11EdgeS002G013082F03LogPositive
    q11EdgeS002G013082F03LogDown_exact q11EdgeS002G013082F03LogUp_exact q11EdgeS002G013082F03LogY_exact q11EdgeS002G013082F03LogH0_exact q11EdgeS002G013082F03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G013082F03LogDown = N3.frac (597128745935) (549755813888) := rfl
  have hBridge5 : q11EdgeS002G013082F03LogUp = N3.frac (1194257491871) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G013082F03LogY = N3.frac (47372932047) (1146884559823) := rfl
  have hBridge7 : q11EdgeS002G013082F03LogH0 = N3.frac (216674061924962434275166919739840977294597748110140630580976008701654023901218050585874226882847295032368393351237812487444) (216550778550040322297776369753352425333544486913282749805563402780408383833162495633951918461189789759376699325321378820695) := rfl
  have hBridge8 : q11EdgeS002G013082F03LogP6 = N3.frac (127750669123847383850045641733901190122662620688542677217244750209591612462802082203524022781283281056690449695376498157153330241) (5178887439577796160255125418728224874887864125912661041764191650211791185742983290414394688787140353164100805750750027933275386447010694981395521) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (597128745935 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 597128745934 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G013082F03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (1146884559823 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1146884559822 rfl
  have hInt15 : (0 : Int) * 1146884559823 ≤ (47372932047 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 47372932047 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS002G013082F03LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (1146884559823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (216550778550040322297776369753352425333544486913282749805563402780408383833162495633951918461189789759376699325321378820695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (248358744336690945217386303756264487407251642829928670482692622034326723620675398275177105338308039537044658892563830626784219917936985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (47372932047 : Int) * (216674061924962434275166919739840977294597748110140630580976008701654023901218050585874226882847295032368393351237812487444 : Int) * (248358744336690945217386303756264487407251642829928670482692622034326723620675398275177105338308039537044658892563830626784219917936985 : Int) = (10264485611918715411945186188417789535963049021420914764126306591160736770776516550934428288209785537446148563698755494304612652717868 : Int) * 1146884559823 * 216550778550040322297776369753352425333544486913282749805563402780408383833162495633951918461189789759376699325321378820695 := rfl
  have hBridge21 : (q11EdgeS002G013082F03LogY * q11EdgeS002G013082F03LogH0) = N3.frac (10264485611918715411945186188417789535963049021420914764126306591160736770776516550934428288209785537446148563698755494304612652717868) (248358744336690945217386303756264487407251642829928670482692622034326723620675398275177105338308039537044658892563830626784219917936985) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (248358744336690945217386303756264487407251642829928670482692622034326723620675398275177105338308039537044658892563830626784219917936985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (248358744336690945217386303756264487407251642829928670482692622034326723620675398275177105338308039537044658892563830626784219917936985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (10264485611918715411945186188417789535963049021420914764126306591160736770776516550934428288209785537446148563698755494304612652717868 : Int) * (248358744336690945217386303756264487407251642829928670482692622034326723620675398275177105338308039537044658892563830626784219917936985 : Int) = (20528971223837430823890372376835579071926098042841829528252613182321473541553033101868856576419571074892297127397510988609225305435736 : Int) * 1 * 248358744336690945217386303756264487407251642829928670482692622034326723620675398275177105338308039537044658892563830626784219917936985 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS002G013082F03LogY * q11EdgeS002G013082F03LogH0)) = N3.frac (20528971223837430823890372376835579071926098042841829528252613182321473541553033101868856576419571074892297127397510988609225305435736) (248358744336690945217386303756264487407251642829928670482692622034326723620675398275177105338308039537044658892563830626784219917936985) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (1146884559823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (5178887439577796160255125418728224874887864125912661041764191650211791185742983290414394688787140353164100805750750027933275386447010694981395521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (5939586041513044258218619083237778746101927294531974907026325560116562118785232624237757227912628537681530517889048572838359495999920080827911117276348752783 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (47372932047 : Int) * (127750669123847383850045641733901190122662620688542677217244750209591612462802082203524022781283281056690449695376498157153330241 : Int) * (5939586041513044258218619083237778746101927294531974907026325560116562118785232624237757227912628537681530517889048572838359495999920080827911117276348752783 : Int) = (6051923767362803142326937423708608335893323924585268599271990608246472464821481355437651555149812816955799028132942697279645440466643133327 : Int) * 1146884559823 * 5178887439577796160255125418728224874887864125912661041764191650211791185742983290414394688787140353164100805750750027933275386447010694981395521 := rfl
  have hBridge31 : (q11EdgeS002G013082F03LogY * q11EdgeS002G013082F03LogP6) = N3.frac (6051923767362803142326937423708608335893323924585268599271990608246472464821481355437651555149812816955799028132942697279645440466643133327) (5939586041513044258218619083237778746101927294531974907026325560116562118785232624237757227912628537681530517889048572838359495999920080827911117276348752783) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (1146884559823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1146884559823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1315344193560396465791329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (47372932047 : Int) * (47372932047 : Int) * (1315344193560396465791329 : Int) = (2244194690729679610209 : Int) * 1146884559823 * 1146884559823 := rfl
  have hBridge36 : (q11EdgeS002G013082F03LogY * q11EdgeS002G013082F03LogY) = N3.frac (2244194690729679610209) (1315344193560396465791329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS002G013082F03LogY ^ 2) = (q11EdgeS002G013082F03LogY * q11EdgeS002G013082F03LogY) := pow_two q11EdgeS002G013082F03LogY
  have hBridge38 : (q11EdgeS002G013082F03LogY ^ 2) = N3.frac (2244194690729679610209) (1315344193560396465791329) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1315344193560396465791329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1315344193560396465791329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 1315344193560396465791329 - (2244194690729679610209 : Int) * 1) * (1315344193560396465791329 : Int) = (1313099998869666786181120 : Int) * 1 * 1315344193560396465791329 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS002G013082F03LogY ^ 2)) = N3.frac (1313099998869666786181120) (1315344193560396465791329) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (5939586041513044258218619083237778746101927294531974907026325560116562118785232624237757227912628537681530517889048572838359495999920080827911117276348752783 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1315344193560396465791329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (5929452125596013499978845763715384963778844160931139724059850364457858522654298351668083153069054926462311550159148304898446044006174076769065989218490122240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1313099998869666786181120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (6051923767362803142326937423708608335893323924585268599271990608246472464821481355437651555149812816955799028132942697279645440466643133327 : Int) * 1315344193560396465791329 * (5929452125596013499978845763715384963778844160931139724059850364457858522654298351668083153069054926462311550159148304898446044006174076769065989218490122240 : Int) = (6051923767362803142326937423708608335893323924585268599271990608246472464821481355437651555149812816955799028132942697279645440466643133327 : Int) * 5939586041513044258218619083237778746101927294531974907026325560116562118785232624237757227912628537681530517889048572838359495999920080827911117276348752783 * (1313099998869666786181120 : Int) := rfl
  have hBridge49 : ((q11EdgeS002G013082F03LogY * q11EdgeS002G013082F03LogP6) / ((1 : Rat) - (q11EdgeS002G013082F03LogY ^ 2))) = N3.frac (6051923767362803142326937423708608335893323924585268599271990608246472464821481355437651555149812816955799028132942697279645440466643133327) (5929452125596013499978845763715384963778844160931139724059850364457858522654298351668083153069054926462311550159148304898446044006174076769065989218490122240) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (5929452125596013499978845763715384963778844160931139724059850364457858522654298351668083153069054926462311550159148304898446044006174076769065989218490122240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (2964726062798006749989422881857692481889422080465569862029925182228929261327149175834041576534527463231155775079574152449223022003087038384532994609245061120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (6051923767362803142326937423708608335893323924585268599271990608246472464821481355437651555149812816955799028132942697279645440466643133327 : Int) * (2964726062798006749989422881857692481889422080465569862029925182228929261327149175834041576534527463231155775079574152449223022003087038384532994609245061120 : Int) = (6051923767362803142326937423708608335893323924585268599271990608246472464821481355437651555149812816955799028132942697279645440466643133327 : Int) * 1 * 5929452125596013499978845763715384963778844160931139724059850364457858522654298351668083153069054926462311550159148304898446044006174076769065989218490122240 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS002G013082F03LogY * q11EdgeS002G013082F03LogP6) / ((1 : Rat) - (q11EdgeS002G013082F03LogY ^ 2)))) = N3.frac (6051923767362803142326937423708608335893323924585268599271990608246472464821481355437651555149812816955799028132942697279645440466643133327) (2964726062798006749989422881857692481889422080465569862029925182228929261327149175834041576534527463231155775079574152449223022003087038384532994609245061120) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge60 : (q11EdgeS002G013082F03LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS002G013082F03LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS002G013082F03LogK : Rat) = N3.frac (5) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS002G013082F03LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1194257491871 : Int) * 549755813888 - (597128745935 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge70 : (q11EdgeS002G013082F03LogUp - q11EdgeS002G013082F03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1194257491870 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (597128745935 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 549755813888 * (1194257491870 : Int) = (1 : Int) * 1099511627776 * (597128745935 : Int) := rfl
  have hBridge76 : ((q11EdgeS002G013082F03LogUp - q11EdgeS002G013082F03LogDown) / q11EdgeS002G013082F03LogDown) = N3.frac (1) (1194257491870) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (248358744336690945217386303756264487407251642829928670482692622034326723620675398275177105338308039537044658892563830626784219917936985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (2964726062798006749989422881857692481889422080465569862029925182228929261327149175834041576534527463231155775079574152449223022003087038384532994609245061120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (6522397338155614849976730340086923460156728577024253696465835400903644374919728186834891468375960419108542705175063135388290648406791484445972588140339134464 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((20528971223837430823890372376835579071926098042841829528252613182321473541553033101868856576419571074892297127397510988609225305435736 : Int) * 2964726062798006749989422881857692481889422080465569862029925182228929261327149175834041576534527463231155775079574152449223022003087038384532994609245061120 - (6051923767362803142326937423708608335893323924585268599271990608246472464821481355437651555149812816955799028132942697279645440466643133327 : Int) * 248358744336690945217386303756264487407251642829928670482692622034326723620675398275177105338308039537044658892563830626784219917936985) * (6522397338155614849976730340086923460156728577024253696465835400903644374919728186834891468375960419108542705175063135388290648406791484445972588140339134464 : Int) = (539131841816327034586067284590104322036813754701595718310912293570728261787584699781889745409917219503610424180858592224703549166064448031051945853085436767 : Int) * 248358744336690945217386303756264487407251642829928670482692622034326723620675398275177105338308039537044658892563830626784219917936985 * 2964726062798006749989422881857692481889422080465569862029925182228929261327149175834041576534527463231155775079574152449223022003087038384532994609245061120 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS002G013082F03LogY * q11EdgeS002G013082F03LogH0)) - ((2 : Rat) * ((q11EdgeS002G013082F03LogY * q11EdgeS002G013082F03LogP6) / ((1 : Rat) - (q11EdgeS002G013082F03LogY ^ 2))))) = N3.frac (539131841816327034586067284590104322036813754701595718310912293570728261787584699781889745409917219503610424180858592224703549166064448031051945853085436767) (6522397338155614849976730340086923460156728577024253696465835400903644374919728186834891468375960419108542705175063135388290648406791484445972588140339134464) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS002G013082F03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (6522397338155614849976730340086923460156728577024253696465835400903644374919728186834891468375960419108542705175063135388290648406791484445972588140339134464 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (622024282279550061223671945580189081206963403417992944380363025751461446277592486079682490193935434256414671437746346987561287728003643459889658750566400000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((539131841816327034586067284590104322036813754701595718310912293570728261787584699781889745409917219503610424180858592224703549166064448031051945853085436767 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 6522397338155614849976730340086923460156728577024253696465835400903644374919728186834891468375960419108542705175063135388290648406791484445972588140339134464) * (622024282279550061223671945580189081206963403417992944380363025751461446277592486079682490193935434256414671437746346987561287728003643459889658750566400000000000000000000 : Int) = (2207187506579171198367533729093462524996178397037100333856765788257476999990640950176646637967891348528297997570093193730593448779229387978944095058295949142696815865878319 : Int) * 6522397338155614849976730340086923460156728577024253696465835400903644374919728186834891468375960419108542705175063135388290648406791484445972588140339134464 * 200000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS002G013082F03LogY * q11EdgeS002G013082F03LogH0)) - ((2 : Rat) * ((q11EdgeS002G013082F03LogY * q11EdgeS002G013082F03LogP6) / ((1 : Rat) - (q11EdgeS002G013082F03LogY ^ 2))))) + ((q11EdgeS002G013082F03LogK : Rat) * L2.lo)) = N3.frac (2207187506579171198367533729093462524996178397037100333856765788257476999990640950176646637967891348528297997570093193730593448779229387978944095058295949142696815865878319) (622024282279550061223671945580189081206963403417992944380363025751461446277592486079682490193935434256414671437746346987561287728003643459889658750566400000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (248358744336690945217386303756264487407251642829928670482692622034326723620675398275177105338308039537044658892563830626784219917936985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (2964726062798006749989422881857692481889422080465569862029925182228929261327149175834041576534527463231155775079574152449223022003087038384532994609245061120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (32611986690778074249883651700434617300783642885121268482329177004518221874598640934174457341879802095542713525875315676941453242033957422229862940701695672320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((20528971223837430823890372376835579071926098042841829528252613182321473541553033101868856576419571074892297127397510988609225305435736 : Int) * 2964726062798006749989422881857692481889422080465569862029925182228929261327149175834041576534527463231155775079574152449223022003087038384532994609245061120 + (6051923767362803142326937423708608335893323924585268599271990608246472464821481355437651555149812816955799028132942697279645440466643133327 : Int) * 248358744336690945217386303756264487407251642829928670482692622034326723620675398275177105338308039537044658892563830626784219917936985) * (32611986690778074249883651700434617300783642885121268482329177004518221874598640934174457341879802095542713525875315676941453242033957422229862940701695672320 : Int) = (2695659209081635306072659304932190741376692095097361981207687808729550492921716880331842953122175917146386334200174934151096364755061580307459419531576117029 : Int) * 248358744336690945217386303756264487407251642829928670482692622034326723620675398275177105338308039537044658892563830626784219917936985 * 2964726062798006749989422881857692481889422080465569862029925182228929261327149175834041576534527463231155775079574152449223022003087038384532994609245061120 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS002G013082F03LogY * q11EdgeS002G013082F03LogH0)) + ((2 : Rat) * ((q11EdgeS002G013082F03LogY * q11EdgeS002G013082F03LogP6) / ((1 : Rat) - (q11EdgeS002G013082F03LogY ^ 2))))) = N3.frac (2695659209081635306072659304932190741376692095097361981207687808729550492921716880331842953122175917146386334200174934151096364755061580307459419531576117029) (32611986690778074249883651700434617300783642885121268482329177004518221874598640934174457341879802095542713525875315676941453242033957422229862940701695672320) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (32611986690778074249883651700434617300783642885121268482329177004518221874598640934174457341879802095542713525875315676941453242033957422229862940701695672320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1194257491870 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (6522397338155614849976730340086923460156728577024253696465835400903644374919728186834891468375960419108542705175063135388290648406791484445972588140339134464 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((2695659209081635306072659304932190741376692095097361981207687808729550492921716880331842953122175917146386334200174934151096364755061580307459419531576117029 : Int) * 1194257491870 + (1 : Int) * 32611986690778074249883651700434617300783642885121268482329177004518221874598640934174457341879802095542713525875315676941453242033957422229862940701695672320) * (6522397338155614849976730340086923460156728577024253696465835400903644374919728186834891468375960419108542705175063135388290648406791484445972588140339134464 : Int) = (539131841821788527759692630637986317415723586013598986394225262378158036354111938075096304134956325066581484674456653597246663569301065661217509016658097313 : Int) * 32611986690778074249883651700434617300783642885121268482329177004518221874598640934174457341879802095542713525875315676941453242033957422229862940701695672320 * 1194257491870 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS002G013082F03LogY * q11EdgeS002G013082F03LogH0)) + ((2 : Rat) * ((q11EdgeS002G013082F03LogY * q11EdgeS002G013082F03LogP6) / ((1 : Rat) - (q11EdgeS002G013082F03LogY ^ 2))))) + ((q11EdgeS002G013082F03LogUp - q11EdgeS002G013082F03LogDown) / q11EdgeS002G013082F03LogDown)) = N3.frac (539131841821788527759692630637986317415723586013598986394225262378158036354111938075096304134956325066581484674456653597246663569301065661217509016658097313) (6522397338155614849976730340086923460156728577024253696465835400903644374919728186834891468375960419108542705175063135388290648406791484445972588140339134464) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS002G013082F03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (6522397338155614849976730340086923460156728577024253696465835400903644374919728186834891468375960419108542705175063135388290648406791484445972588140339134464 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (622024282279550061223671945580189081206963403417992944380363025751461446277592486079682490193935434256414671437746346987561287728003643459889658750566400000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((539131841821788527759692630637986317415723586013598986394225262378158036354111938075096304134956325066581484674456653597246663569301065661217509016658097313 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 6522397338155614849976730340086923460156728577024253696465835400903644374919728186834891468375960419108542705175063135388290648406791484445972588140339134464) * (622024282279550061223671945580189081206963403417992944380363025751461446277592486079682490193935434256414671437746346987561287728003643459889658750566400000000000000000000 : Int) = (2207187506579692046947535305778286521504661662247484501087762550694587046668121305944633391488822377514002945788961245590266550960579326686973557529838938679767077147912401 : Int) * 6522397338155614849976730340086923460156728577024253696465835400903644374919728186834891468375960419108542705175063135388290648406791484445972588140339134464 * 100000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS002G013082F03LogY * q11EdgeS002G013082F03LogH0)) + ((2 : Rat) * ((q11EdgeS002G013082F03LogY * q11EdgeS002G013082F03LogP6) / ((1 : Rat) - (q11EdgeS002G013082F03LogY ^ 2))))) + ((q11EdgeS002G013082F03LogUp - q11EdgeS002G013082F03LogDown) / q11EdgeS002G013082F03LogDown)) + ((q11EdgeS002G013082F03LogK : Rat) * L2.hi)) = N3.frac (2207187506579692046947535305778286521504661662247484501087762550694587046668121305944633391488822377514002945788961245590266550960579326686973557529838938679767077147912401) (622024282279550061223671945580189081206963403417992944380363025751461446277592486079682490193935434256414671437746346987561287728003643459889658750566400000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (622024282279550061223671945580189081206963403417992944380363025751461446277592486079682490193935434256414671437746346987561287728003643459889658750566400000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (3901500949885 : Int) * 622024282279550061223671945580189081206963403417992944380363025751461446277592486079682490193935434256414671437746346987561287728003643459889658750566400000000000000000000 ≤ (2207187506579171198367533729093462524996178397037100333856765788257476999990640950176646637967891348528297997570093193730593448779229387978944095058295949142696815865878319 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 515296759497603257402661931730076793816675341671278167306734283607786063468184362392686824894864038276908679084148527272175962124697258626944772868623715144013419636588544 rfl
  have hInt114 : (2207187506579171198367533729093462524996178397037100333856765788257476999990640950176646637967891348528297997570093193730593448779229387978944095058295949142696815865878319 : Int) * 1099511627776 < ((3901500949885 : Int)+1) * 622024282279550061223671945580189081206963403417992944380363025751461446277592486079682490193935434256414671437746346987561287728003643459889658750566400000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 106727522781946803821010013850112287390288061746714777073628742143675382809408123686995665299071395979505992353597819715385325603306384832944885881942684855986580363411455 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS002G013082F03LogY * q11EdgeS002G013082F03LogH0)) - ((2 : Rat) * ((q11EdgeS002G013082F03LogY * q11EdgeS002G013082F03LogP6) / ((1 : Rat) - (q11EdgeS002G013082F03LogY ^ 2))))) + ((q11EdgeS002G013082F03LogK : Rat) * L2.lo))) = N3.frac (3901500949885) 1099511627776 := root129_rdn_cert (3901500949885 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (622024282279550061223671945580189081206963403417992944380363025751461446277592486079682490193935434256414671437746346987561287728003643459889658750566400000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((3901500949887 : Int)-1) * 622024282279550061223671945580189081206963403417992944380363025751461446277592486079682490193935434256414671437746346987561287728003643459889658750566400000000000000000000 < (2207187506579692046947535305778286521504661662247484501087762550694587046668121305944633391488822377514002945788961245590266550960579326686973557529838938679767077147912401 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 465951547240404937556312103258063236934718748704734093139211509456091069913297830517579301800014455005897624037558690944262132339998298619591618383516991434935543766450175 rfl
  have hInt118 : (2207187506579692046947535305778286521504661662247484501087762550694587046668121305944633391488822377514002945788961245590266550960579326686973557529838938679767077147912401 : Int) * 1099511627776 ≤ (3901500949887 : Int) * 622024282279550061223671945580189081206963403417992944380363025751461446277592486079682490193935434256414671437746346987561287728003643459889658750566400000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 156072735039145123667359842322125844272244654713258851241151516295370376364294655562103188393920979250517047400187656043299155388005344840298040367049408565064456233549824 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS002G013082F03LogY * q11EdgeS002G013082F03LogH0)) + ((2 : Rat) * ((q11EdgeS002G013082F03LogY * q11EdgeS002G013082F03LogP6) / ((1 : Rat) - (q11EdgeS002G013082F03LogY ^ 2))))) + ((q11EdgeS002G013082F03LogUp - q11EdgeS002G013082F03LogDown) / q11EdgeS002G013082F03LogDown)) + ((q11EdgeS002G013082F03LogK : Rat) * L2.hi))) = N3.frac (3901500949887) 1099511627776 := root129_rup_cert (3901500949887 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS002G013082F03LogPositive.lo = N3.frac (3901500949885) (1099511627776) := rfl
  have hBridge121 : q11EdgeS002G013082F03LogPositive.hi = N3.frac (3901500949887) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (3901500949885 : Int) * 1099511627776 = (3901500949885 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS002G013082F03LogY * q11EdgeS002G013082F03LogH0)) - ((2 : Rat) * ((q11EdgeS002G013082F03LogY * q11EdgeS002G013082F03LogP6) / ((1 : Rat) - (q11EdgeS002G013082F03LogY ^ 2))))) + ((q11EdgeS002G013082F03LogK : Rat) * L2.lo))) = q11EdgeS002G013082F03LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (3901500949887 : Int) * 1099511627776 = (3901500949887 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS002G013082F03LogY * q11EdgeS002G013082F03LogH0)) + ((2 : Rat) * ((q11EdgeS002G013082F03LogY * q11EdgeS002G013082F03LogP6) / ((1 : Rat) - (q11EdgeS002G013082F03LogY ^ 2))))) + ((q11EdgeS002G013082F03LogUp - q11EdgeS002G013082F03LogDown) / q11EdgeS002G013082F03LogDown)) + ((q11EdgeS002G013082F03LogK : Rat) * L2.hi))) = q11EdgeS002G013082F03LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS002G013082F03LogValue : QI := ⟨((3901500949885 : Rat) / 1099511627776), ((3901500949887 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G013082F03LogValue_exact : logI q11EdgeS002G013082F03LogArgument = q11EdgeS002G013082F03LogValue := by
  refine q11LogI082_exact q11EdgeS002G013082F03LogArgument q11EdgeS002G013082F03LogK q11EdgeS002G013082F03LogPositive q11EdgeS002G013082F03LogValue q11EdgeS002G013082F03LogK_exact q11EdgeS002G013082F03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G013082F03LogArgument = N3.frac (214337931704241248958375494769786803970601) (6166672853910678022690587926040025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6166672853910678022690587926040025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6166672853910678022690587926040024999999 rfl
  have hInt7 : (0 : Int) * 6166672853910678022690587926040025000000 < (214337931704241248958375494769786803970601 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 214337931704241248958375494769786803970600 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G013082F03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G013082F03LogPositive.lo = N3.frac (3901500949885) (1099511627776) := rfl
  have hBridge10 : q11EdgeS002G013082F03LogPositive.hi = N3.frac (3901500949887) (1099511627776) := rfl
  have hBridge11 : q11EdgeS002G013082F03LogValue.lo = N3.frac (3901500949885) (1099511627776) := rfl
  have hBridge12 : q11EdgeS002G013082F03LogValue.hi = N3.frac (3901500949887) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3901500949885 : Int) * 1099511627776 = (3901500949885 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS002G013082F03LogPositive.lo = q11EdgeS002G013082F03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3901500949887 : Int) * 1099511627776 = (3901500949887 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS002G013082F03LogPositive.hi = q11EdgeS002G013082F03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G013082F03AtanMagnitude : Rat := ((462788025436665215949 : Rat) / 12852051068750000000)
def q11EdgeS002G013082F03AtanReduced : Rat := ((12852051068750000000 : Rat) / 462788025436665215949)
def q11EdgeS002G013082F03AtanRatio : Rat := ((12852051068750000000 : Rat) / 462788025436665215949)
def q11EdgeS002G013082F03AtanDown : Rat := ((30534453819 : Rat) / 1099511627776)
def q11EdgeS002G013082F03AtanUp : Rat := ((7633613455 : Rat) / 274877906944)
def q11EdgeS002G013082F03AtanIndex : Nat := 0
theorem q11EdgeS002G013082F03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G013082F03AtanArgument = q11EdgeS002G013082F03AtanMagnitude := by
  have hBridge1 : q11EdgeS002G013082F03AtanArgument = N3.frac (462788025436665215949) (12852051068750000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (12852051068750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12852051068749999999 rfl
  have hInt5 : (0 : Int) * 12852051068750000000 ≤ (462788025436665215949 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 462788025436665215949 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G013082F03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G013082F03AtanMagnitude = N3.frac (462788025436665215949) (12852051068750000000) := rfl
  have hInt8 : (12852051068750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (12852051068750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (462788025436665215949 : Int) * 12852051068750000000 = (462788025436665215949 : Int) * 12852051068750000000 := rfl
  have hBridge11 : q11EdgeS002G013082F03AtanArgument = q11EdgeS002G013082F03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G013082F03AtanReduced_exact : q11AtanPArg082 q11EdgeS002G013082F03AtanMagnitude = q11EdgeS002G013082F03AtanReduced := by
  have hBridge1 : q11EdgeS002G013082F03AtanMagnitude = N3.frac (462788025436665215949) (12852051068750000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (12852051068750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12852051068749999999 rfl
  have hInt5 : (1 : Int) * 12852051068750000000 < (462788025436665215949 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 449935974367915215948 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G013082F03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (12852051068750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (462788025436665215949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (462788025436665215949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 12852051068750000000 * (462788025436665215949 : Int) = (12852051068750000000 : Int) * 1 * (462788025436665215949 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G013082F03AtanMagnitude) = N3.frac (12852051068750000000) (462788025436665215949) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G013082F03AtanReduced = N3.frac (12852051068750000000) (462788025436665215949) := rfl
  have hInt14 : (462788025436665215949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (462788025436665215949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (12852051068750000000 : Int) * 462788025436665215949 = (12852051068750000000 : Int) * 462788025436665215949 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G013082F03AtanMagnitude) = q11EdgeS002G013082F03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G013082F03AtanIndex_exact : atIdx q11EdgeS002G013082F03AtanReduced = q11EdgeS002G013082F03AtanIndex := by
  have hBridge1 : q11EdgeS002G013082F03AtanReduced = N3.frac (12852051068750000000) (462788025436665215949) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (462788025436665215949 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 462788025436665215948 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (12852051068750000000 : Int) * 8 < (1 : Int) * 462788025436665215949 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 359971616886665215948 rfl
  have hBridge13 : q11EdgeS002G013082F03AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G013082F03AtanIndex]
theorem q11EdgeS002G013082F03AtanRatio_exact : (q11EdgeS002G013082F03AtanReduced - (q11EdgeS002G013082F03AtanIndex : Rat) / 4) / (1 + q11EdgeS002G013082F03AtanReduced * ((q11EdgeS002G013082F03AtanIndex : Rat) / 4)) = q11EdgeS002G013082F03AtanRatio := by
  have hBridge1 : q11EdgeS002G013082F03AtanReduced = N3.frac (12852051068750000000) (462788025436665215949) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G013082F03AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G013082F03AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G013082F03AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G013082F03AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (462788025436665215949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (462788025436665215949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((12852051068750000000 : Int) * 1 - (0 : Int) * 462788025436665215949) * (462788025436665215949 : Int) = (12852051068750000000 : Int) * 462788025436665215949 * 1 := rfl
  have hBridge16 : (q11EdgeS002G013082F03AtanReduced - ((q11EdgeS002G013082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (12852051068750000000) (462788025436665215949) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (462788025436665215949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (12852051068750000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 462788025436665215949 * 1 := rfl
  have hBridge22 : (q11EdgeS002G013082F03AtanReduced * ((q11EdgeS002G013082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G013082F03AtanReduced * ((q11EdgeS002G013082F03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (462788025436665215949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (462788025436665215949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (12852051068750000000 : Int) * 1 * (462788025436665215949 : Int) = (12852051068750000000 : Int) * 462788025436665215949 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G013082F03AtanReduced - ((q11EdgeS002G013082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G013082F03AtanReduced * ((q11EdgeS002G013082F03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (12852051068750000000) (462788025436665215949) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G013082F03AtanRatio = N3.frac (12852051068750000000) (462788025436665215949) := rfl
  have hInt35 : (462788025436665215949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (462788025436665215949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (12852051068750000000 : Int) * 462788025436665215949 = (12852051068750000000 : Int) * 462788025436665215949 := rfl
  have hBridge38 : ((q11EdgeS002G013082F03AtanReduced - ((q11EdgeS002G013082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G013082F03AtanReduced * ((q11EdgeS002G013082F03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G013082F03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G013082F03AtanDown_exact : rdn q11EdgeS002G013082F03AtanRatio = q11EdgeS002G013082F03AtanDown := by
  have hBridge1 : q11EdgeS002G013082F03AtanRatio = N3.frac (12852051068750000000) (462788025436665215949) := rfl
  have hInt2 : 0 < (462788025436665215949 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (30534453819 : Int) * 462788025436665215949 ≤ (12852051068750000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 179541639841597240769 rfl
  have hInt4 : (12852051068750000000 : Int) * 1099511627776 < ((30534453819 : Int)+1) * 462788025436665215949 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 283246385595067975179 rfl
  have hBridge5 : (rdn q11EdgeS002G013082F03AtanRatio) = N3.frac (30534453819) 1099511627776 := root129_rdn_cert (30534453819 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G013082F03AtanDown = N3.frac (30534453819) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (30534453819 : Int) * 1099511627776 = (30534453819 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G013082F03AtanRatio) = q11EdgeS002G013082F03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G013082F03AtanUp_exact : rup q11EdgeS002G013082F03AtanRatio = q11EdgeS002G013082F03AtanUp := by
  have hBridge1 : q11EdgeS002G013082F03AtanRatio = N3.frac (12852051068750000000) (462788025436665215949) := rfl
  have hInt2 : 0 < (462788025436665215949 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((30534453820 : Int)-1) * 462788025436665215949 < (12852051068750000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 179541639841597240768 rfl
  have hInt4 : (12852051068750000000 : Int) * 1099511627776 ≤ (30534453820 : Int) * 462788025436665215949 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 283246385595067975180 rfl
  have hBridge5 : (rup q11EdgeS002G013082F03AtanRatio) = N3.frac (30534453820) 1099511627776 := root129_rup_cert (30534453820 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G013082F03AtanUp = N3.frac (7633613455) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (30534453820 : Int) * 274877906944 = (7633613455 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G013082F03AtanRatio) = q11EdgeS002G013082F03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G013082F03AtanH0 : Rat := ((993910746244182647317844459187924264899519010973653177427038101375645174047421594309823722194155655346061457658765851920757 : Rat) / (385 * 2 ^ 400))
def q11EdgeS002G013082F03AtanH1 : Rat := ((821974686270041313867897812818995688784960872471589430982652849716358382528375360205935037855178569 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS002G013082F03AtanH2 : Rat := ((135972323976084032404556058011385243063967263912606441210222406252360759877 : Rat) / (385 * 2 ^ 240))
def q11EdgeS002G013082F03AtanH3 : Rat := ((16066880740031665830041351616178643260867277655575 : Rat) / (77 * 2 ^ 160))
def q11EdgeS002G013082F03AtanH4 : Rat := ((13289792839930699128605087 : Rat) / (99 * 2 ^ 80))
def q11EdgeS002G013082F03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G013082F03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G013082F03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G013082F03AtanP1 : Rat := ((932352870024643684761 : Rat) / (1 * 2 ^ 80))
def q11EdgeS002G013082F03AtanP2 : Rat := ((869281874243190120429194539338599543627121 : Rat) / (1 * 2 ^ 160))
def q11EdgeS002G013082F03AtanP3 : Rat := ((810477450311039695215105583319517882530039534779635236454003081 : Rat) / (1 * 2 ^ 240))
def q11EdgeS002G013082F03AtanP4 : Rat := ((755650976887753403309093261608015206873862440100830253668994821928932617404686748641 : Rat) / (1 * 2 ^ 320))
def q11EdgeS002G013082F03AtanP5 : Rat := ((704533357038222577891264091310547981716306604722305842655438458066369633905229586914936671867462849159801 : Rat) / (1 * 2 ^ 400))
def q11EdgeS002G013082F03AtanP6 : Rat := ((656873697462683818150177641298636552427962252528378857117565206617983471155213644242719107173139196896297802606443029557492561 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS002G013082F03AtanH6_exact : hsum (-q11EdgeS002G013082F03AtanDown ^ 2) 6 0 = q11EdgeS002G013082F03AtanH6 := by
  have hBridge1 : q11EdgeS002G013082F03AtanDown = N3.frac (30534453819) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (30534453819 : Int) * (30534453819 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (932352870024643684761 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G013082F03AtanDown * q11EdgeS002G013082F03AtanDown) = N3.frac (932352870024643684761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G013082F03AtanDown ^ 2) = (q11EdgeS002G013082F03AtanDown * q11EdgeS002G013082F03AtanDown) := pow_two q11EdgeS002G013082F03AtanDown
  have hBridge8 : (q11EdgeS002G013082F03AtanDown ^ 2) = N3.frac (932352870024643684761) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G013082F03AtanDown ^ 2)) = N3.frac (-932352870024643684761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (932352870024643684761) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G013082F03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G013082F03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G013082F03AtanH5_exact : hsum (-q11EdgeS002G013082F03AtanDown ^ 2) 5 1 = q11EdgeS002G013082F03AtanH5 := by
  have hBridge1 : q11EdgeS002G013082F03AtanDown = N3.frac (30534453819) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (30534453819 : Int) * (30534453819 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (932352870024643684761 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G013082F03AtanDown * q11EdgeS002G013082F03AtanDown) = N3.frac (932352870024643684761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G013082F03AtanDown ^ 2) = (q11EdgeS002G013082F03AtanDown * q11EdgeS002G013082F03AtanDown) := pow_two q11EdgeS002G013082F03AtanDown
  have hBridge8 : (q11EdgeS002G013082F03AtanDown ^ 2) = N3.frac (932352870024643684761) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G013082F03AtanDown ^ 2)) = N3.frac (-932352870024643684761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (932352870024643684761) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G013082F03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G013082F03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-932352870024643684761 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G013082F03AtanDown ^ 2)) * q11EdgeS002G013082F03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G013082F03AtanDown ^ 2)) * q11EdgeS002G013082F03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G013082F03AtanDown ^ 2)) * q11EdgeS002G013082F03AtanH6)) = q11EdgeS002G013082F03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G013082F03AtanDown ^ 2) 5 0 q11EdgeS002G013082F03AtanH6 q11EdgeS002G013082F03AtanH5 q11EdgeS002G013082F03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_42ae1790e2329325 : q11EdgeS002G013082F03AtanH4 = N3.frac (13289792839930699128605087) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G013082F03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G013082F03AtanH4_exact : hsum (-q11EdgeS002G013082F03AtanDown ^ 2) 4 2 = q11EdgeS002G013082F03AtanH4 := by
  have hBridge1 : q11EdgeS002G013082F03AtanDown = N3.frac (30534453819) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (30534453819 : Int) * (30534453819 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (932352870024643684761 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G013082F03AtanDown * q11EdgeS002G013082F03AtanDown) = N3.frac (932352870024643684761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G013082F03AtanDown ^ 2) = (q11EdgeS002G013082F03AtanDown * q11EdgeS002G013082F03AtanDown) := pow_two q11EdgeS002G013082F03AtanDown
  have hBridge8 : (q11EdgeS002G013082F03AtanDown ^ 2) = N3.frac (932352870024643684761) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G013082F03AtanDown ^ 2)) = N3.frac (-932352870024643684761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (932352870024643684761) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G013082F03AtanH4 = N3.frac (13289792839930699128605087) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_42ae1790e2329325
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G013082F03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-932352870024643684761 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-932352870024643684761 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G013082F03AtanDown ^ 2)) * q11EdgeS002G013082F03AtanH5) = N3.frac (-932352870024643684761) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-932352870024643684761 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13289792839930699128605087 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G013082F03AtanDown ^ 2)) * q11EdgeS002G013082F03AtanH5)) = N3.frac (13289792839930699128605087) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13289792839930699128605087 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13289792839930699128605087 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G013082F03AtanDown ^ 2)) * q11EdgeS002G013082F03AtanH5)) = q11EdgeS002G013082F03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G013082F03AtanDown ^ 2) 4 1 q11EdgeS002G013082F03AtanH5 q11EdgeS002G013082F03AtanH4 q11EdgeS002G013082F03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_bb1ce1f93014f502 : q11EdgeS002G013082F03AtanH3 = N3.frac (16066880740031665830041351616178643260867277655575) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G013082F03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G013082F03AtanH3_exact : hsum (-q11EdgeS002G013082F03AtanDown ^ 2) 3 3 = q11EdgeS002G013082F03AtanH3 := by
  have hBridge1 : q11EdgeS002G013082F03AtanDown = N3.frac (30534453819) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (30534453819 : Int) * (30534453819 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (932352870024643684761 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G013082F03AtanDown * q11EdgeS002G013082F03AtanDown) = N3.frac (932352870024643684761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G013082F03AtanDown ^ 2) = (q11EdgeS002G013082F03AtanDown * q11EdgeS002G013082F03AtanDown) := pow_two q11EdgeS002G013082F03AtanDown
  have hBridge8 : (q11EdgeS002G013082F03AtanDown ^ 2) = N3.frac (932352870024643684761) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G013082F03AtanDown ^ 2)) = N3.frac (-932352870024643684761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (932352870024643684761) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G013082F03AtanH3 = N3.frac (16066880740031665830041351616178643260867277655575) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_bb1ce1f93014f502
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G013082F03AtanH4 = N3.frac (13289792839930699128605087) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_42ae1790e2329325
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-932352870024643684761 : Int) * (13289792839930699128605087 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-1376752944038038599883077671495707906854331023 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G013082F03AtanDown ^ 2)) * q11EdgeS002G013082F03AtanH4) = N3.frac (-1376752944038038599883077671495707906854331023) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-1376752944038038599883077671495707906854331023 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16066880740031665830041351616178643260867277655575 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G013082F03AtanDown ^ 2)) * q11EdgeS002G013082F03AtanH4)) = N3.frac (16066880740031665830041351616178643260867277655575) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16066880740031665830041351616178643260867277655575 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16066880740031665830041351616178643260867277655575 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G013082F03AtanDown ^ 2)) * q11EdgeS002G013082F03AtanH4)) = q11EdgeS002G013082F03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G013082F03AtanDown ^ 2) 3 2 q11EdgeS002G013082F03AtanH4 q11EdgeS002G013082F03AtanH3 q11EdgeS002G013082F03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_aa9a85d95193af4b : q11EdgeS002G013082F03AtanH2 = N3.frac (135972323976084032404556058011385243063967263912606441210222406252360759877) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G013082F03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G013082F03AtanH2_exact : hsum (-q11EdgeS002G013082F03AtanDown ^ 2) 2 4 = q11EdgeS002G013082F03AtanH2 := by
  have hBridge1 : q11EdgeS002G013082F03AtanDown = N3.frac (30534453819) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (30534453819 : Int) * (30534453819 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (932352870024643684761 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G013082F03AtanDown * q11EdgeS002G013082F03AtanDown) = N3.frac (932352870024643684761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G013082F03AtanDown ^ 2) = (q11EdgeS002G013082F03AtanDown * q11EdgeS002G013082F03AtanDown) := pow_two q11EdgeS002G013082F03AtanDown
  have hBridge8 : (q11EdgeS002G013082F03AtanDown ^ 2) = N3.frac (932352870024643684761) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G013082F03AtanDown ^ 2)) = N3.frac (-932352870024643684761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (932352870024643684761) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G013082F03AtanH2 = N3.frac (135972323976084032404556058011385243063967263912606441210222406252360759877) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_aa9a85d95193af4b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G013082F03AtanH3 = N3.frac (16066880740031665830041351616178643260867277655575) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_bb1ce1f93014f502
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-932352870024643684761 : Int) * (16066880740031665830041351616178643260867277655575 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-14980002370312194671569909163896530949799229363243713028254249434192575 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G013082F03AtanDown ^ 2)) * q11EdgeS002G013082F03AtanH3) = N3.frac (-14980002370312194671569909163896530949799229363243713028254249434192575) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-14980002370312194671569909163896530949799229363243713028254249434192575 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (135972323976084032404556058011385243063967263912606441210222406252360759877 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G013082F03AtanDown ^ 2)) * q11EdgeS002G013082F03AtanH3)) = N3.frac (135972323976084032404556058011385243063967263912606441210222406252360759877) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (135972323976084032404556058011385243063967263912606441210222406252360759877 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (135972323976084032404556058011385243063967263912606441210222406252360759877 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G013082F03AtanDown ^ 2)) * q11EdgeS002G013082F03AtanH3)) = q11EdgeS002G013082F03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G013082F03AtanDown ^ 2) 2 3 q11EdgeS002G013082F03AtanH3 q11EdgeS002G013082F03AtanH2 q11EdgeS002G013082F03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_d20db8ab8b5f521e : q11EdgeS002G013082F03AtanH1 = N3.frac (821974686270041313867897812818995688784960872471589430982652849716358382528375360205935037855178569) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G013082F03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G013082F03AtanH1_exact : hsum (-q11EdgeS002G013082F03AtanDown ^ 2) 1 5 = q11EdgeS002G013082F03AtanH1 := by
  have hBridge1 : q11EdgeS002G013082F03AtanDown = N3.frac (30534453819) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (30534453819 : Int) * (30534453819 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (932352870024643684761 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G013082F03AtanDown * q11EdgeS002G013082F03AtanDown) = N3.frac (932352870024643684761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G013082F03AtanDown ^ 2) = (q11EdgeS002G013082F03AtanDown * q11EdgeS002G013082F03AtanDown) := pow_two q11EdgeS002G013082F03AtanDown
  have hBridge8 : (q11EdgeS002G013082F03AtanDown ^ 2) = N3.frac (932352870024643684761) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G013082F03AtanDown ^ 2)) = N3.frac (-932352870024643684761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (932352870024643684761) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G013082F03AtanH1 = N3.frac (821974686270041313867897812818995688784960872471589430982652849716358382528375360205935037855178569) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_d20db8ab8b5f521e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G013082F03AtanH2 = N3.frac (135972323976084032404556058011385243063967263912606441210222406252360759877) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_aa9a85d95193af4b
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-932352870024643684761 : Int) * (135972323976084032404556058011385243063967263912606441210222406252360759877 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-126774186503022618061848018760625112360122878573961815652723098398737299057083850968455205134397 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G013082F03AtanDown ^ 2)) * q11EdgeS002G013082F03AtanH2) = N3.frac (-126774186503022618061848018760625112360122878573961815652723098398737299057083850968455205134397) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-126774186503022618061848018760625112360122878573961815652723098398737299057083850968455205134397 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (821974686270041313867897812818995688784960872471589430982652849716358382528375360205935037855178569 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G013082F03AtanDown ^ 2)) * q11EdgeS002G013082F03AtanH2)) = N3.frac (821974686270041313867897812818995688784960872471589430982652849716358382528375360205935037855178569) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (821974686270041313867897812818995688784960872471589430982652849716358382528375360205935037855178569 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (821974686270041313867897812818995688784960872471589430982652849716358382528375360205935037855178569 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G013082F03AtanDown ^ 2)) * q11EdgeS002G013082F03AtanH2)) = q11EdgeS002G013082F03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G013082F03AtanDown ^ 2) 1 4 q11EdgeS002G013082F03AtanH2 q11EdgeS002G013082F03AtanH1 q11EdgeS002G013082F03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_a1a00a46e6bea831 : q11EdgeS002G013082F03AtanH0 = N3.frac (993910746244182647317844459187924264899519010973653177427038101375645174047421594309823722194155655346061457658765851920757) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G013082F03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G013082F03AtanH0_exact : hsum (-q11EdgeS002G013082F03AtanDown ^ 2) 0 6 = q11EdgeS002G013082F03AtanH0 := by
  have hBridge1 : q11EdgeS002G013082F03AtanDown = N3.frac (30534453819) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (30534453819 : Int) * (30534453819 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (932352870024643684761 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G013082F03AtanDown * q11EdgeS002G013082F03AtanDown) = N3.frac (932352870024643684761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G013082F03AtanDown ^ 2) = (q11EdgeS002G013082F03AtanDown * q11EdgeS002G013082F03AtanDown) := pow_two q11EdgeS002G013082F03AtanDown
  have hBridge8 : (q11EdgeS002G013082F03AtanDown ^ 2) = N3.frac (932352870024643684761) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G013082F03AtanDown ^ 2)) = N3.frac (-932352870024643684761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (932352870024643684761) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G013082F03AtanH0 = N3.frac (993910746244182647317844459187924264899519010973653177427038101375645174047421594309823722194155655346061457658765851920757) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_a1a00a46e6bea831
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G013082F03AtanH1 = N3.frac (821974686270041313867897812818995688784960872471589430982652849716358382528375360205935037855178569) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_d20db8ab8b5f521e
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-932352870024643684761 : Int) * (821974686270041313867897812818995688784960872471589430982652849716358382528375360205935037855178569 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-255456819277159699684422033235306717417719265597875012765750892504160429062265622589738818697409756761263550741933029003 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G013082F03AtanDown ^ 2)) * q11EdgeS002G013082F03AtanH1) = N3.frac (-255456819277159699684422033235306717417719265597875012765750892504160429062265622589738818697409756761263550741933029003) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-255456819277159699684422033235306717417719265597875012765750892504160429062265622589738818697409756761263550741933029003 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (993910746244182647317844459187924264899519010973653177427038101375645174047421594309823722194155655346061457658765851920757 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G013082F03AtanDown ^ 2)) * q11EdgeS002G013082F03AtanH1)) = N3.frac (993910746244182647317844459187924264899519010973653177427038101375645174047421594309823722194155655346061457658765851920757) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (993910746244182647317844459187924264899519010973653177427038101375645174047421594309823722194155655346061457658765851920757 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (993910746244182647317844459187924264899519010973653177427038101375645174047421594309823722194155655346061457658765851920757 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G013082F03AtanDown ^ 2)) * q11EdgeS002G013082F03AtanH1)) = q11EdgeS002G013082F03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G013082F03AtanDown ^ 2) 0 5 q11EdgeS002G013082F03AtanH1 q11EdgeS002G013082F03AtanH0 q11EdgeS002G013082F03AtanH1_exact hBridge33
theorem q11EdgeS002G013082F03AtanP0_exact : (q11EdgeS002G013082F03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G013082F03AtanP0 := by
  have hBridge1 : q11EdgeS002G013082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G013082F03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_9f1078ac8984d563 : q11EdgeS002G013082F03AtanP1 = N3.frac (932352870024643684761) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G013082F03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G013082F03AtanP1_exact : (q11EdgeS002G013082F03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G013082F03AtanP1 := by
  have hBridge1 : q11EdgeS002G013082F03AtanP1 = N3.frac (932352870024643684761) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_9f1078ac8984d563
  have hBridge2 : q11EdgeS002G013082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G013082F03AtanDown = N3.frac (30534453819) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (30534453819 : Int) * (30534453819 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (932352870024643684761 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G013082F03AtanDown * q11EdgeS002G013082F03AtanDown) = N3.frac (932352870024643684761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G013082F03AtanDown ^ 2) = (q11EdgeS002G013082F03AtanDown * q11EdgeS002G013082F03AtanDown) := pow_two q11EdgeS002G013082F03AtanDown
  have hBridge10 : (q11EdgeS002G013082F03AtanDown ^ 2) = N3.frac (932352870024643684761) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (932352870024643684761 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (932352870024643684761 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G013082F03AtanP0 * (q11EdgeS002G013082F03AtanDown ^ 2)) = N3.frac (932352870024643684761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (932352870024643684761 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (932352870024643684761 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G013082F03AtanP0 * (q11EdgeS002G013082F03AtanDown ^ 2)) = q11EdgeS002G013082F03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G013082F03AtanDown ^ 2) 0 q11EdgeS002G013082F03AtanP0 q11EdgeS002G013082F03AtanP1 q11EdgeS002G013082F03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_41549af357531a13 : q11EdgeS002G013082F03AtanP2 = N3.frac (869281874243190120429194539338599543627121) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G013082F03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G013082F03AtanP2_exact : (q11EdgeS002G013082F03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G013082F03AtanP2 := by
  have hBridge1 : q11EdgeS002G013082F03AtanP2 = N3.frac (869281874243190120429194539338599543627121) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_41549af357531a13
  have hBridge2 : q11EdgeS002G013082F03AtanP1 = N3.frac (932352870024643684761) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_9f1078ac8984d563
  have hBridge3 : q11EdgeS002G013082F03AtanDown = N3.frac (30534453819) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (30534453819 : Int) * (30534453819 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (932352870024643684761 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G013082F03AtanDown * q11EdgeS002G013082F03AtanDown) = N3.frac (932352870024643684761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G013082F03AtanDown ^ 2) = (q11EdgeS002G013082F03AtanDown * q11EdgeS002G013082F03AtanDown) := pow_two q11EdgeS002G013082F03AtanDown
  have hBridge10 : (q11EdgeS002G013082F03AtanDown ^ 2) = N3.frac (932352870024643684761) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (932352870024643684761 : Int) * (932352870024643684761 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (869281874243190120429194539338599543627121 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G013082F03AtanP1 * (q11EdgeS002G013082F03AtanDown ^ 2)) = N3.frac (869281874243190120429194539338599543627121) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (869281874243190120429194539338599543627121 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (869281874243190120429194539338599543627121 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G013082F03AtanP1 * (q11EdgeS002G013082F03AtanDown ^ 2)) = q11EdgeS002G013082F03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G013082F03AtanDown ^ 2) 1 q11EdgeS002G013082F03AtanP1 q11EdgeS002G013082F03AtanP2 q11EdgeS002G013082F03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_6d60c7952d5f6b26 : q11EdgeS002G013082F03AtanP3 = N3.frac (810477450311039695215105583319517882530039534779635236454003081) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G013082F03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G013082F03AtanP3_exact : (q11EdgeS002G013082F03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G013082F03AtanP3 := by
  have hBridge1 : q11EdgeS002G013082F03AtanP3 = N3.frac (810477450311039695215105583319517882530039534779635236454003081) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_6d60c7952d5f6b26
  have hBridge2 : q11EdgeS002G013082F03AtanP2 = N3.frac (869281874243190120429194539338599543627121) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_41549af357531a13
  have hBridge3 : q11EdgeS002G013082F03AtanDown = N3.frac (30534453819) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (30534453819 : Int) * (30534453819 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (932352870024643684761 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G013082F03AtanDown * q11EdgeS002G013082F03AtanDown) = N3.frac (932352870024643684761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G013082F03AtanDown ^ 2) = (q11EdgeS002G013082F03AtanDown * q11EdgeS002G013082F03AtanDown) := pow_two q11EdgeS002G013082F03AtanDown
  have hBridge10 : (q11EdgeS002G013082F03AtanDown ^ 2) = N3.frac (932352870024643684761) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (869281874243190120429194539338599543627121 : Int) * (932352870024643684761 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (810477450311039695215105583319517882530039534779635236454003081 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G013082F03AtanP2 * (q11EdgeS002G013082F03AtanDown ^ 2)) = N3.frac (810477450311039695215105583319517882530039534779635236454003081) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (810477450311039695215105583319517882530039534779635236454003081 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (810477450311039695215105583319517882530039534779635236454003081 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G013082F03AtanP2 * (q11EdgeS002G013082F03AtanDown ^ 2)) = q11EdgeS002G013082F03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G013082F03AtanDown ^ 2) 2 q11EdgeS002G013082F03AtanP2 q11EdgeS002G013082F03AtanP3 q11EdgeS002G013082F03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_bf8a0aa77f1027a4 : q11EdgeS002G013082F03AtanP4 = N3.frac (755650976887753403309093261608015206873862440100830253668994821928932617404686748641) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G013082F03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G013082F03AtanP4_exact : (q11EdgeS002G013082F03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G013082F03AtanP4 := by
  have hBridge1 : q11EdgeS002G013082F03AtanP4 = N3.frac (755650976887753403309093261608015206873862440100830253668994821928932617404686748641) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_bf8a0aa77f1027a4
  have hBridge2 : q11EdgeS002G013082F03AtanP3 = N3.frac (810477450311039695215105583319517882530039534779635236454003081) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_6d60c7952d5f6b26
  have hBridge3 : q11EdgeS002G013082F03AtanDown = N3.frac (30534453819) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (30534453819 : Int) * (30534453819 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (932352870024643684761 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G013082F03AtanDown * q11EdgeS002G013082F03AtanDown) = N3.frac (932352870024643684761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G013082F03AtanDown ^ 2) = (q11EdgeS002G013082F03AtanDown * q11EdgeS002G013082F03AtanDown) := pow_two q11EdgeS002G013082F03AtanDown
  have hBridge10 : (q11EdgeS002G013082F03AtanDown ^ 2) = N3.frac (932352870024643684761) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (810477450311039695215105583319517882530039534779635236454003081 : Int) * (932352870024643684761 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (755650976887753403309093261608015206873862440100830253668994821928932617404686748641 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G013082F03AtanP3 * (q11EdgeS002G013082F03AtanDown ^ 2)) = N3.frac (755650976887753403309093261608015206873862440100830253668994821928932617404686748641) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (755650976887753403309093261608015206873862440100830253668994821928932617404686748641 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (755650976887753403309093261608015206873862440100830253668994821928932617404686748641 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G013082F03AtanP3 * (q11EdgeS002G013082F03AtanDown ^ 2)) = q11EdgeS002G013082F03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G013082F03AtanDown ^ 2) 3 q11EdgeS002G013082F03AtanP3 q11EdgeS002G013082F03AtanP4 q11EdgeS002G013082F03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_ae0112d637cfe0b4 : q11EdgeS002G013082F03AtanP5 = N3.frac (704533357038222577891264091310547981716306604722305842655438458066369633905229586914936671867462849159801) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G013082F03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G013082F03AtanP5_exact : (q11EdgeS002G013082F03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G013082F03AtanP5 := by
  have hBridge1 : q11EdgeS002G013082F03AtanP5 = N3.frac (704533357038222577891264091310547981716306604722305842655438458066369633905229586914936671867462849159801) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_ae0112d637cfe0b4
  have hBridge2 : q11EdgeS002G013082F03AtanP4 = N3.frac (755650976887753403309093261608015206873862440100830253668994821928932617404686748641) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_bf8a0aa77f1027a4
  have hBridge3 : q11EdgeS002G013082F03AtanDown = N3.frac (30534453819) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (30534453819 : Int) * (30534453819 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (932352870024643684761 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G013082F03AtanDown * q11EdgeS002G013082F03AtanDown) = N3.frac (932352870024643684761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G013082F03AtanDown ^ 2) = (q11EdgeS002G013082F03AtanDown * q11EdgeS002G013082F03AtanDown) := pow_two q11EdgeS002G013082F03AtanDown
  have hBridge10 : (q11EdgeS002G013082F03AtanDown ^ 2) = N3.frac (932352870024643684761) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (755650976887753403309093261608015206873862440100830253668994821928932617404686748641 : Int) * (932352870024643684761 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (704533357038222577891264091310547981716306604722305842655438458066369633905229586914936671867462849159801 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G013082F03AtanP4 * (q11EdgeS002G013082F03AtanDown ^ 2)) = N3.frac (704533357038222577891264091310547981716306604722305842655438458066369633905229586914936671867462849159801) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (704533357038222577891264091310547981716306604722305842655438458066369633905229586914936671867462849159801 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (704533357038222577891264091310547981716306604722305842655438458066369633905229586914936671867462849159801 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G013082F03AtanP4 * (q11EdgeS002G013082F03AtanDown ^ 2)) = q11EdgeS002G013082F03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G013082F03AtanDown ^ 2) 4 q11EdgeS002G013082F03AtanP4 q11EdgeS002G013082F03AtanP5 q11EdgeS002G013082F03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_dc623f98d5c9ca94 : q11EdgeS002G013082F03AtanP6 = N3.frac (656873697462683818150177641298636552427962252528378857117565206617983471155213644242719107173139196896297802606443029557492561) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS002G013082F03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G013082F03AtanP6_exact : (q11EdgeS002G013082F03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G013082F03AtanP6 := by
  have hBridge1 : q11EdgeS002G013082F03AtanP6 = N3.frac (656873697462683818150177641298636552427962252528378857117565206617983471155213644242719107173139196896297802606443029557492561) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_dc623f98d5c9ca94
  have hBridge2 : q11EdgeS002G013082F03AtanP5 = N3.frac (704533357038222577891264091310547981716306604722305842655438458066369633905229586914936671867462849159801) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_ae0112d637cfe0b4
  have hBridge3 : q11EdgeS002G013082F03AtanDown = N3.frac (30534453819) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (30534453819 : Int) * (30534453819 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (932352870024643684761 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G013082F03AtanDown * q11EdgeS002G013082F03AtanDown) = N3.frac (932352870024643684761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G013082F03AtanDown ^ 2) = (q11EdgeS002G013082F03AtanDown * q11EdgeS002G013082F03AtanDown) := pow_two q11EdgeS002G013082F03AtanDown
  have hBridge10 : (q11EdgeS002G013082F03AtanDown ^ 2) = N3.frac (932352870024643684761) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (704533357038222577891264091310547981716306604722305842655438458066369633905229586914936671867462849159801 : Int) * (932352870024643684761 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (656873697462683818150177641298636552427962252528378857117565206617983471155213644242719107173139196896297802606443029557492561 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G013082F03AtanP5 * (q11EdgeS002G013082F03AtanDown ^ 2)) = N3.frac (656873697462683818150177641298636552427962252528378857117565206617983471155213644242719107173139196896297802606443029557492561) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (656873697462683818150177641298636552427962252528378857117565206617983471155213644242719107173139196896297802606443029557492561 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (656873697462683818150177641298636552427962252528378857117565206617983471155213644242719107173139196896297802606443029557492561 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G013082F03AtanP5 * (q11EdgeS002G013082F03AtanDown ^ 2)) = q11EdgeS002G013082F03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G013082F03AtanDown ^ 2) 5 q11EdgeS002G013082F03AtanP5 q11EdgeS002G013082F03AtanP6 q11EdgeS002G013082F03AtanP5_exact hBridge19
def q11EdgeS002G013082F03AtanSeries : QI := ⟨((476958450392741401448257204451563934783973543701826521161758103040599049959325405805762913816148371708331783913174545922726765935108082296260600394144749906389 : Rat) / (5005 * 2 ^ 520)), ((476958450408365752958032850846298203240339339822155519914084562658208440695936457935058308040519029747094722618654170155553746189733161053301273891256448390699 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS002G013082F03AtanShifted : QI := ⟨((476958450392741401448257204451563934783973543701826521161758103040599049959325405805762913816148371708331783913174545922726765935108082296260600394144749906389 : Rat) / (5005 * 2 ^ 520)), ((476958450408365752958032850846298203240339339822155519914084562658208440695936457935058308040519029747094722618654170155553746189733161053301273891256448390699 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS002G013082F03AtanPositive : QI := ⟨((505599916816174503987229791983941812927604919782459340719457480845571700380961840056189836141350851116182716987201607029900066338838878138343558805341028427941422848024468673 : Rat) / (95462799072265625 * 2 ^ 520)), ((505599916816472514843775648976989880449941437686146530420221379100169411937809589311605838477979456565686548206097635059379672973949942724853838696773946079881097845907170111 : Rat) / (95462799072265625 * 2 ^ 520))⟩
def q11EdgeS002G013082F03AtanValue : QI := ⟨((1696582218365 : Rat) / 1099511627776), ((1696582218367 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_62723846f544869c : q11EdgeS002G013082F03AtanSeries.lo = N3.frac (476958450392741401448257204451563934783973543701826521161758103040599049959325405805762913816148371708331783913174545922726765935108082296260600394144749906389) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G013082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b6d8a6c371f11757 : q11EdgeS002G013082F03AtanSeries.hi = N3.frac (476958450408365752958032850846298203240339339822155519914084562658208440695936457935058308040519029747094722618654170155553746189733161053301273891256448390699) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G013082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G013082F03AtanSeries_exact : atser q11EdgeS002G013082F03AtanRatio = q11EdgeS002G013082F03AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G013082F03AtanRatio q11EdgeS002G013082F03AtanDown q11EdgeS002G013082F03AtanUp q11EdgeS002G013082F03AtanH0 q11EdgeS002G013082F03AtanP6 q11EdgeS002G013082F03AtanSeries
    q11EdgeS002G013082F03AtanDown_exact q11EdgeS002G013082F03AtanUp_exact q11EdgeS002G013082F03AtanH0_exact q11EdgeS002G013082F03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G013082F03AtanDown = N3.frac (30534453819) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G013082F03AtanUp = N3.frac (7633613455) (274877906944) := rfl
  have hBridge6 : q11EdgeS002G013082F03AtanH0 = N3.frac (993910746244182647317844459187924264899519010973653177427038101375645174047421594309823722194155655346061457658765851920757) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_a1a00a46e6bea831
  have hBridge7 : q11EdgeS002G013082F03AtanP6 = N3.frac (656873697462683818150177641298636552427962252528378857117565206617983471155213644242719107173139196896297802606443029557492561) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_dc623f98d5c9ca94
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (30534453819 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 30534453819 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G013082F03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (30534453819 : Int) * (993910746244182647317844459187924264899519010973653177427038101375645174047421594309823722194155655346061457658765851920757 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (30348521781400822741927885853698703709043885915887567171868508148408077938281211987476665623368131209861994042417409766008547064020983 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G013082F03AtanDown * q11EdgeS002G013082F03AtanH0) = N3.frac (30348521781400822741927885853698703709043885915887567171868508148408077938281211987476665623368131209861994042417409766008547064020983) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (30534453819 : Int) * (656873697462683818150177641298636552427962252528378857117565206617983471155213644242719107173139196896297802606443029557492561 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (20057279580090096521105193194879564997776985724103000199592294255198009474894189601208001804967130444888753385757612517877708609290540459 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G013082F03AtanDown * q11EdgeS002G013082F03AtanP6) = N3.frac (20057279580090096521105193194879564997776985724103000199592294255198009474894189601208001804967130444888753385757612517877708609290540459) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (20057279580090096521105193194879564997776985724103000199592294255198009474894189601208001804967130444888753385757612517877708609290540459 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (20057279580090096521105193194879564997776985724103000199592294255198009474894189601208001804967130444888753385757612517877708609290540459 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G013082F03AtanDown * q11EdgeS002G013082F03AtanP6) / (13 : Rat)) = N3.frac (20057279580090096521105193194879564997776985724103000199592294255198009474894189601208001804967130444888753385757612517877708609290540459) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((30348521781400822741927885853698703709043885915887567171868508148408077938281211987476665623368131209861994042417409766008547064020983 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (20057279580090096521105193194879564997776985724103000199592294255198009474894189601208001804967130444888753385757612517877708609290540459 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (476958450392741401448257204451563934783973543701826521161758103040599049959325405805762913816148371708331783913174545922726765935108082296260600394144749906389 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G013082F03AtanDown * q11EdgeS002G013082F03AtanH0) - ((q11EdgeS002G013082F03AtanDown * q11EdgeS002G013082F03AtanP6) / (13 : Rat))) = N3.frac (476958450392741401448257204451563934783973543701826521161758103040599049959325405805762913816148371708331783913174545922726765935108082296260600394144749906389) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((30348521781400822741927885853698703709043885915887567171868508148408077938281211987476665623368131209861994042417409766008547064020983 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (20057279580090096521105193194879564997776985724103000199592294255198009474894189601208001804967130444888753385757612517877708609290540459 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (476958450392741401463701309728233309105224542461883786210046382048158360113011472382265381111816897701261945302999236365291106042141443935026436023298466059819 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G013082F03AtanDown * q11EdgeS002G013082F03AtanH0) + ((q11EdgeS002G013082F03AtanDown * q11EdgeS002G013082F03AtanP6) / (13 : Rat))) = N3.frac (476958450392741401463701309728233309105224542461883786210046382048158360113011472382265381111816897701261945302999236365291106042141443935026436023298466059819) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((7633613455 : Int) * 1099511627776 - (30534453819 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS002G013082F03AtanUp - q11EdgeS002G013082F03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((476958450392741401463701309728233309105224542461883786210046382048158360113011472382265381111816897701261945302999236365291106042141443935026436023298466059819 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (476958450408365752958032850846298203240339339822155519914084562658208440695936457935058308040519029747094722618654170155553746189733161053301273891256448390699 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G013082F03AtanDown * q11EdgeS002G013082F03AtanH0) + ((q11EdgeS002G013082F03AtanDown * q11EdgeS002G013082F03AtanP6) / (13 : Rat))) + (q11EdgeS002G013082F03AtanUp - q11EdgeS002G013082F03AtanDown)) = N3.frac (476958450408365752958032850846298203240339339822155519914084562658208440695936457935058308040519029747094722618654170155553746189733161053301273891256448390699) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G013082F03AtanSeries.lo = N3.frac (476958450392741401448257204451563934783973543701826521161758103040599049959325405805762913816148371708331783913174545922726765935108082296260600394144749906389) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_62723846f544869c
  have hBridge52 : q11EdgeS002G013082F03AtanSeries.hi = N3.frac (476958450408365752958032850846298203240339339822155519914084562658208440695936457935058308040519029747094722618654170155553746189733161053301273891256448390699) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b6d8a6c371f11757
  have hInt53 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (476958450392741401448257204451563934783973543701826521161758103040599049959325405805762913816148371708331783913174545922726765935108082296260600394144749906389 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (476958450392741401448257204451563934783973543701826521161758103040599049959325405805762913816148371708331783913174545922726765935108082296260600394144749906389 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G013082F03AtanDown * q11EdgeS002G013082F03AtanH0) - ((q11EdgeS002G013082F03AtanDown * q11EdgeS002G013082F03AtanP6) / (13 : Rat))) = q11EdgeS002G013082F03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (476958450408365752958032850846298203240339339822155519914084562658208440695936457935058308040519029747094722618654170155553746189733161053301273891256448390699 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (476958450408365752958032850846298203240339339822155519914084562658208440695936457935058308040519029747094722618654170155553746189733161053301273891256448390699 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G013082F03AtanDown * q11EdgeS002G013082F03AtanH0) + ((q11EdgeS002G013082F03AtanDown * q11EdgeS002G013082F03AtanP6) / (13 : Rat))) + (q11EdgeS002G013082F03AtanUp - q11EdgeS002G013082F03AtanDown)) = q11EdgeS002G013082F03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_44b1b47e6f7e4f0b : q11EdgeS002G013082F03AtanShifted.lo = N3.frac (476958450392741401448257204451563934783973543701826521161758103040599049959325405805762913816148371708331783913174545922726765935108082296260600394144749906389) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G013082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b32fe1b04065477f : q11EdgeS002G013082F03AtanShifted.hi = N3.frac (476958450408365752958032850846298203240339339822155519914084562658208440695936457935058308040519029747094722618654170155553746189733161053301273891256448390699) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G013082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G013082F03AtanShifted_exact : atanS q11EdgeS002G013082F03AtanReduced = q11EdgeS002G013082F03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G013082F03AtanReduced q11EdgeS002G013082F03AtanRatio q11EdgeS002G013082F03AtanIndex q11EdgeS002G013082F03AtanSeries q11EdgeS002G013082F03AtanShifted
    q11EdgeS002G013082F03AtanIndex_exact q11EdgeS002G013082F03AtanRatio_exact q11EdgeS002G013082F03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G013082F03AtanSeries.lo = N3.frac (476958450392741401448257204451563934783973543701826521161758103040599049959325405805762913816148371708331783913174545922726765935108082296260600394144749906389) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_62723846f544869c
  have hBridge5 : q11EdgeS002G013082F03AtanSeries.hi = N3.frac (476958450408365752958032850846298203240339339822155519914084562658208440695936457935058308040519029747094722618654170155553746189733161053301273891256448390699) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b6d8a6c371f11757
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (476958450392741401448257204451563934783973543701826521161758103040599049959325405805762913816148371708331783913174545922726765935108082296260600394144749906389 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (476958450392741401448257204451563934783973543701826521161758103040599049959325405805762913816148371708331783913174545922726765935108082296260600394144749906389 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G013082F03AtanSeries.lo) = N3.frac (476958450392741401448257204451563934783973543701826521161758103040599049959325405805762913816148371708331783913174545922726765935108082296260600394144749906389) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (476958450408365752958032850846298203240339339822155519914084562658208440695936457935058308040519029747094722618654170155553746189733161053301273891256448390699 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (476958450408365752958032850846298203240339339822155519914084562658208440695936457935058308040519029747094722618654170155553746189733161053301273891256448390699 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G013082F03AtanSeries.hi) = N3.frac (476958450408365752958032850846298203240339339822155519914084562658208440695936457935058308040519029747094722618654170155553746189733161053301273891256448390699) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G013082F03AtanShifted.lo = N3.frac (476958450392741401448257204451563934783973543701826521161758103040599049959325405805762913816148371708331783913174545922726765935108082296260600394144749906389) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_44b1b47e6f7e4f0b
  have hBridge17 : q11EdgeS002G013082F03AtanShifted.hi = N3.frac (476958450408365752958032850846298203240339339822155519914084562658208440695936457935058308040519029747094722618654170155553746189733161053301273891256448390699) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b32fe1b04065477f
  have hInt18 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (476958450392741401448257204451563934783973543701826521161758103040599049959325405805762913816148371708331783913174545922726765935108082296260600394144749906389 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (476958450392741401448257204451563934783973543701826521161758103040599049959325405805762913816148371708331783913174545922726765935108082296260600394144749906389 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G013082F03AtanSeries.lo) = q11EdgeS002G013082F03AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (476958450408365752958032850846298203240339339822155519914084562658208440695936457935058308040519029747094722618654170155553746189733161053301273891256448390699 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (476958450408365752958032850846298203240339339822155519914084562658208440695936457935058308040519029747094722618654170155553746189733161053301273891256448390699 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G013082F03AtanSeries.hi) = q11EdgeS002G013082F03AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G013082F03AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_e371d1d938c156d0 : q11EdgeS002G013082F03AtanPositive.lo = N3.frac (505599916816174503987229791983941812927604919782459340719457480845571700380961840056189836141350851116182716987201607029900066338838878138343558805341028427941422848024468673) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G013082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_072cc9cb82578a9a : q11EdgeS002G013082F03AtanPositive.hi = N3.frac (505599916816472514843775648976989880449941437686146530420221379100169411937809589311605838477979456565686548206097635059379672973949942724853838696773946079881097845907170111) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G013082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G013082F03AtanPositive_exact : atanP q11EdgeS002G013082F03AtanMagnitude = q11EdgeS002G013082F03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G013082F03AtanMagnitude q11EdgeS002G013082F03AtanReduced q11EdgeS002G013082F03AtanShifted q11EdgeS002G013082F03AtanPositive
    q11EdgeS002G013082F03AtanReduced_exact q11EdgeS002G013082F03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G013082F03AtanMagnitude = N3.frac (462788025436665215949) (12852051068750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (12852051068750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12852051068749999999 rfl
  have hInt7 : (1 : Int) * 12852051068750000000 < (462788025436665215949 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 449935974367915215948 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G013082F03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G013082F03AtanShifted.lo = N3.frac (476958450392741401448257204451563934783973543701826521161758103040599049959325405805762913816148371708331783913174545922726765935108082296260600394144749906389) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_44b1b47e6f7e4f0b
  have hBridge24 : q11EdgeS002G013082F03AtanShifted.hi = N3.frac (476958450408365752958032850846298203240339339822155519914084562658208440695936457935058308040519029747094722618654170155553746189733161053301273891256448390699) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b32fe1b04065477f
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (476958450408365752958032850846298203240339339822155519914084562658208440695936457935058308040519029747094722618654170155553746189733161053301273891256448390699 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (505599916816174503987229791983941812927604919782459340719457480845571700380961840056189836141350851116182716987201607029900066338838878138343558805341028427941422848024468673 : Int) * 100000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G013082F03AtanShifted.hi) = N3.frac (505599916816174503987229791983941812927604919782459340719457480845571700380961840056189836141350851116182716987201607029900066338838878138343558805341028427941422848024468673) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (476958450392741401448257204451563934783973543701826521161758103040599049959325405805762913816148371708331783913174545922726765935108082296260600394144749906389 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (505599916816472514843775648976989880449941437686146530420221379100169411937809589311605838477979456565686548206097635059379672973949942724853838696773946079881097845907170111 : Int) * 200000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G013082F03AtanShifted.lo) = N3.frac (505599916816472514843775648976989880449941437686146530420221379100169411937809589311605838477979456565686548206097635059379672973949942724853838696773946079881097845907170111) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G013082F03AtanPositive.lo = N3.frac (505599916816174503987229791983941812927604919782459340719457480845571700380961840056189836141350851116182716987201607029900066338838878138343558805341028427941422848024468673) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e371d1d938c156d0
  have hBridge46 : q11EdgeS002G013082F03AtanPositive.hi = N3.frac (505599916816472514843775648976989880449941437686146530420221379100169411937809589311605838477979456565686548206097635059379672973949942724853838696773946079881097845907170111) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_072cc9cb82578a9a
  have hInt47 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (505599916816174503987229791983941812927604919782459340719457480845571700380961840056189836141350851116182716987201607029900066338838878138343558805341028427941422848024468673 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (505599916816174503987229791983941812927604919782459340719457480845571700380961840056189836141350851116182716987201607029900066338838878138343558805341028427941422848024468673 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G013082F03AtanShifted.hi) = q11EdgeS002G013082F03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (505599916816472514843775648976989880449941437686146530420221379100169411937809589311605838477979456565686548206097635059379672973949942724853838696773946079881097845907170111 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (505599916816472514843775648976989880449941437686146530420221379100169411937809589311605838477979456565686548206097635059379672973949942724853838696773946079881097845907170111 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G013082F03AtanShifted.lo) = q11EdgeS002G013082F03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G013082F03AtanValue_exact : atanI q11EdgeS002G013082F03AtanArgument = q11EdgeS002G013082F03AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G013082F03AtanArgument q11EdgeS002G013082F03AtanMagnitude q11EdgeS002G013082F03AtanPositive q11EdgeS002G013082F03AtanValue
    q11EdgeS002G013082F03AtanMagnitude_exact q11EdgeS002G013082F03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G013082F03AtanArgument = N3.frac (462788025436665215949) (12852051068750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (12852051068750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12852051068749999999 rfl
  have hInt7 : (0 : Int) * 12852051068750000000 ≤ (462788025436665215949 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 462788025436665215949 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G013082F03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G013082F03AtanPositive.lo = N3.frac (505599916816174503987229791983941812927604919782459340719457480845571700380961840056189836141350851116182716987201607029900066338838878138343558805341028427941422848024468673) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e371d1d938c156d0
  have hBridge10 : q11EdgeS002G013082F03AtanPositive.hi = N3.frac (505599916816472514843775648976989880449941437686146530420221379100169411937809589311605838477979456565686548206097635059379672973949942724853838696773946079881097845907170111) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_072cc9cb82578a9a
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1696582218365 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) ≤ (505599916816174503987229791983941812927604919782459340719457480845571700380961840056189836141350851116182716987201607029900066338838878138343558805341028427941422848024468673 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 91039083159572451127408925166508053395552907401576162376815432493901120990741622182931301185052100790488023776271421794078159981272846504555837006131132408901416527748661248 rfl
  have hInt13 : (505599916816174503987229791983941812927604919782459340719457480845571700380961840056189836141350851116182716987201607029900066338838878138343558805341028427941422848024468673 : Int) * 1099511627776 < ((1696582218365 : Int)+1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 236627316690831350060911363485934621741332961407334623050462033452521872029366300760884035056770905340315733304897341313944487398970281340082348605565405191098583472251338751 rfl
  have hBridge14 : (rdn q11EdgeS002G013082F03AtanPositive.lo) = N3.frac (1696582218365) 1099511627776 := root129_rdn_cert (1696582218365 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1696582218367 : Int)-1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) < (505599916816472514843775648976989880449941437686146530420221379100169411937809589311605838477979456565686548206097635059379672973949942724853838696773946079881097845907170111 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 91039085284823897154282073809449417389536178798481497517513076461674071194974412424253450692050729696422215089146664253192210663215933446685495987590455487319828135344603135 rfl
  have hInt17 : (505599916816472514843775648976989880449941437686146530420221379100169411937809589311605838477979456565686548206097635059379672973949942724853838696773946079881097845907170111 : Int) * 1099511627776 ≤ (1696582218367 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 236627314565579904034038214842993257747349690010429287909764389484748921825133510519561885549772276434381541992022098854830436717027194397952689624106082112680171864655396864 rfl
  have hBridge18 : (rup q11EdgeS002G013082F03AtanPositive.hi) = N3.frac (1696582218367) 1099511627776 := root129_rup_cert (1696582218367 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G013082F03AtanValue.lo = N3.frac (1696582218365) (1099511627776) := rfl
  have hBridge20 : q11EdgeS002G013082F03AtanValue.hi = N3.frac (1696582218367) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1696582218365 : Int) * 1099511627776 = (1696582218365 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G013082F03AtanPositive.lo) = q11EdgeS002G013082F03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1696582218367 : Int) * 1099511627776 = (1696582218367 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G013082F03AtanPositive.hi) = q11EdgeS002G013082F03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G013082F03 : EV := ⟨⟨((5294249538637 : Rat) / 1099511627776), ((1323562384661 : Rat) / 274877906944)⟩, ⟨((3901500949885 : Rat) / 2199023255552), ((3901500949887 : Rat) / 2199023255552)⟩, ⟨((1696582218365 : Rat) / 1099511627776), ((1696582218367 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS002G013082F03AtU_exact : edge q11EdgeS002G013082F03U q11EdgeS002G013082Y = q11EdgeS002G013082F03 := by
  refine q11Edge082_exact q11EdgeS002G013082F03U q11EdgeS002G013082Y q11EdgeS002G013082F03LogArgument q11EdgeS002G013082F03AtanArgument q11EdgeS002G013082F03LogValue q11EdgeS002G013082F03AtanValue q11EdgeS002G013082F03
    q11EdgeS002G013082F03LogArgument_exact q11EdgeS002G013082F03AtanArgument_exact q11EdgeS002G013082F03LogValue_exact q11EdgeS002G013082F03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G013082F03U = N3.frac (462788025436665215949) (78528165991004005000) := rfl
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
  have hInt18 : (0 : Int) * 78528165991004005000 ≤ (462788025436665215949 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 462788025436665215949 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G013082F03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (15705633198200801 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15705633198200800 rfl
  have hInt22 : (0 : Int) * 15705633198200801 ≤ (2570410213750000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2570410213750000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G013082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G013082F03LogValue.lo = N3.frac (3901500949885) (1099511627776) := rfl
  have hBridge25 : q11EdgeS002G013082F03LogValue.hi = N3.frac (3901500949887) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (3901500949885 : Int) * (2199023255552 : Int) = (3901500949885 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G013082F03LogValue.lo) = N3.frac (3901500949885) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (3901500949887 : Int) * (2199023255552 : Int) = (3901500949887 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G013082F03LogValue.hi) = N3.frac (3901500949887) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G013082F03AtanValue.lo = N3.frac (1696582218365) (1099511627776) := rfl
  have hBridge37 : q11EdgeS002G013082F03AtanValue.hi = N3.frac (1696582218367) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((3901500949885 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1702477694333 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G013082F03LogValue.lo) - (1 : Rat)) = N3.frac (1702477694333) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (78528165991004005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (172685263230065475420170485760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (462788025436665215949 : Int) * (1702477694333 : Int) * (172685263230065475420170485760000 : Int) = (787886290510335552369275058517017 : Int) * 78528165991004005000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS002G013082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G013082F03LogValue.lo) - (1 : Rat))) = N3.frac (787886290510335552369275058517017) (172685263230065475420170485760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (15705633198200801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1079282895187909221376065536 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (2570410213750000 : Int) * (1696582218365 : Int) * (1079282895187909221376065536 : Int) = (272557016409501801594921875 : Int) * 15705633198200801 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS002G013082Y * q11EdgeS002G013082F03AtanValue.lo) = N3.frac (272557016409501801594921875) (1079282895187909221376065536) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (172685263230065475420170485760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1079282895187909221376065536 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (172685263230065475420170485760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((787886290510335552369275058517017 : Int) * 1079282895187909221376065536 + (272557016409501801594921875 : Int) * 172685263230065475420170485760000) * (172685263230065475420170485760000 : Int) = (831495413135855840624462558517017 : Int) * 172685263230065475420170485760000 * 1079282895187909221376065536 := rfl
  have hBridge57 : ((q11EdgeS002G013082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G013082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS002G013082Y * q11EdgeS002G013082F03AtanValue.lo)) = N3.frac (831495413135855840624462558517017) (172685263230065475420170485760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((3901500949887 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1702477694335 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G013082F03LogValue.hi) - (1 : Rat)) = N3.frac (1702477694335) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (78528165991004005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (34537052646013095084034097152000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (462788025436665215949 : Int) * (1702477694335 : Int) * (34537052646013095084034097152000 : Int) = (157577258102252225684029677789783 : Int) * 78528165991004005000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS002G013082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G013082F03LogValue.hi) - (1 : Rat))) = N3.frac (157577258102252225684029677789783) (34537052646013095084034097152000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (15705633198200801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1079282895187909221376065536 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (2570410213750000 : Int) * (1696582218367 : Int) * (1079282895187909221376065536 : Int) = (272557016409823102871640625 : Int) * 15705633198200801 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS002G013082Y * q11EdgeS002G013082F03AtanValue.hi) = N3.frac (272557016409823102871640625) (1079282895187909221376065536) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (34537052646013095084034097152000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1079282895187909221376065536 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (34537052646013095084034097152000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((157577258102252225684029677789783 : Int) * 1079282895187909221376065536 + (272557016409823102871640625 : Int) * 34537052646013095084034097152000) * (34537052646013095084034097152000 : Int) = (166299082627366564975922177789783 : Int) * 34537052646013095084034097152000 * 1079282895187909221376065536 := rfl
  have hBridge77 : ((q11EdgeS002G013082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G013082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS002G013082Y * q11EdgeS002G013082F03AtanValue.hi)) = N3.frac (166299082627366564975922177789783) (34537052646013095084034097152000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (172685263230065475420170485760000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (5294249538637 : Int) * 172685263230065475420170485760000 ≤ (831495413135855840624462558517017 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 99424325339998081446835956744192 rfl
  have hInt80 : (831495413135855840624462558517017 : Int) * 1099511627776 < ((5294249538637 : Int)+1) * 172685263230065475420170485760000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 73260937890067393973334529015807 rfl
  have hBridge81 : (rdn ((q11EdgeS002G013082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G013082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS002G013082Y * q11EdgeS002G013082F03AtanValue.lo))) = N3.frac (5294249538637) 1099511627776 := root129_rdn_cert (5294249538637 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (34537052646013095084034097152000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((5294249538644 : Int)-1) * 34537052646013095084034097152000 < (166299082627366564975922177789783 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27503658929853786086140027076607 rfl
  have hInt84 : (166299082627366564975922177789783 : Int) * 1099511627776 ≤ (5294249538644 : Int) * 34537052646013095084034097152000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7033393716159308997894070075392 rfl
  have hBridge85 : (rup ((q11EdgeS002G013082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G013082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS002G013082Y * q11EdgeS002G013082F03AtanValue.hi))) = N3.frac (5294249538644) 1099511627776 := root129_rup_cert (5294249538644 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G013082F03.g.lo = N3.frac (5294249538637) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (5294249538637 : Int) * 1099511627776 = (5294249538637 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G013082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G013082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS002G013082Y * q11EdgeS002G013082F03AtanValue.lo))) = q11EdgeS002G013082F03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G013082F03.g.hi = N3.frac (1323562384661) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (5294249538644 : Int) * 274877906944 = (1323562384661 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G013082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G013082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS002G013082Y * q11EdgeS002G013082F03AtanValue.hi))) = q11EdgeS002G013082F03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G013082F03.l.lo = N3.frac (3901500949885) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (3901500949885 : Int) * 2199023255552 = (3901500949885 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G013082F03LogValue.lo) = q11EdgeS002G013082F03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G013082F03.l.hi = N3.frac (3901500949887) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (3901500949887 : Int) * 2199023255552 = (3901500949887 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G013082F03LogValue.hi) = q11EdgeS002G013082F03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G013082F03.a.lo = N3.frac (1696582218365) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1696582218365 : Int) * 1099511627776 = (1696582218365 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS002G013082F03AtanValue.lo = q11EdgeS002G013082F03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G013082F03.a.hi = N3.frac (1696582218367) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1696582218367 : Int) * 1099511627776 = (1696582218367 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS002G013082F03AtanValue.hi = q11EdgeS002G013082F03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G013082F03_exact : edge (q11EdgeS002G013082X + frequencyEdge 3) q11EdgeS002G013082Y = q11EdgeS002G013082F03 := by
  rw [q11EdgeS002G013082F03U_exact]
  exact q11EdgeS002G013082F03AtU_exact

end Li2Lean.P0.Q11Data
end
