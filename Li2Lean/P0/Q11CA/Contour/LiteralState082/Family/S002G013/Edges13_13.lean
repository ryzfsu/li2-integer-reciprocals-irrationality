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
def q11EdgeS002G013082F04U : Rat := ((541316191427669220949 : Rat) / 78528165991004005000)
def q11EdgeS002G013082F04LogArgument : Rat := ((293188394318430786584227695565124580460601 : Rat) / 6166672853910678022690587926040025000000)
def q11EdgeS002G013082F04AtanArgument : Rat := ((541316191427669220949 : Rat) / 12852051068750000000)
theorem q11EdgeS002G013082F04U_exact : q11EdgeS002G013082X + frequencyEdge 4 = q11EdgeS002G013082F04U := by
  have hBridge1 : q11EdgeS002G013082X = N3.frac (187939444468151198449) (78528165991004005000) := rfl
  have hBridge2 : frequencyEdge 4 = N3.frac (9) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (78528165991004005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (78528165991004005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((187939444468151198449 : Int) * 2 + (9 : Int) * 78528165991004005000) * (78528165991004005000 : Int) = (541316191427669220949 : Int) * 78528165991004005000 * 2 := rfl
  have hBridge7 : (q11EdgeS002G013082X + frequencyEdge 4) = N3.frac (541316191427669220949) (78528165991004005000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G013082F04U = N3.frac (541316191427669220949) (78528165991004005000) := rfl
  have hInt9 : (78528165991004005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (78528165991004005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (541316191427669220949 : Int) * 78528165991004005000 = (541316191427669220949 : Int) * 78528165991004005000 := rfl
  have hBridge12 : (q11EdgeS002G013082X + frequencyEdge 4) = q11EdgeS002G013082F04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G013082F04LogArgument_exact : q11EdgeS002G013082F04U ^ 2 + q11EdgeS002G013082Y ^ 2 = q11EdgeS002G013082F04LogArgument := by
  have hBridge1 : q11EdgeS002G013082F04U = N3.frac (541316191427669220949) (78528165991004005000) := rfl
  have hInt2 : (78528165991004005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (78528165991004005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6166672853910678022690587926040025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (541316191427669220949 : Int) * (541316191427669220949 : Int) * (6166672853910678022690587926040025000000 : Int) = (293023219101757028567001133065124580460601 : Int) * 78528165991004005000 * 78528165991004005000 := rfl
  have hBridge6 : (q11EdgeS002G013082F04U * q11EdgeS002G013082F04U) = N3.frac (293023219101757028567001133065124580460601) (6166672853910678022690587926040025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G013082F04U ^ 2) = (q11EdgeS002G013082F04U * q11EdgeS002G013082F04U) := pow_two q11EdgeS002G013082F04U
  have hBridge8 : (q11EdgeS002G013082F04U ^ 2) = N3.frac (293023219101757028567001133065124580460601) (6166672853910678022690587926040025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((293023219101757028567001133065124580460601 : Int) * 246666914156427120907623517041601 + (6607008666950320689062500000000 : Int) * 6166672853910678022690587926040025000000) * (6166672853910678022690587926040025000000 : Int) = (293188394318430786584227695565124580460601 : Int) * 6166672853910678022690587926040025000000 * 246666914156427120907623517041601 := rfl
  have hBridge21 : ((q11EdgeS002G013082F04U ^ 2) + (q11EdgeS002G013082Y ^ 2)) = N3.frac (293188394318430786584227695565124580460601) (6166672853910678022690587926040025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G013082F04LogArgument = N3.frac (293188394318430786584227695565124580460601) (6166672853910678022690587926040025000000) := rfl
  have hInt23 : (6166672853910678022690587926040025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6166672853910678022690587926040025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (293188394318430786584227695565124580460601 : Int) * 6166672853910678022690587926040025000000 = (293188394318430786584227695565124580460601 : Int) * 6166672853910678022690587926040025000000 := rfl
  have hBridge26 : ((q11EdgeS002G013082F04U ^ 2) + (q11EdgeS002G013082Y ^ 2)) = q11EdgeS002G013082F04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G013082F04AtanArgument_exact : q11EdgeS002G013082F04U / q11EdgeS002G013082Y = q11EdgeS002G013082F04AtanArgument := by
  have hBridge1 : q11EdgeS002G013082F04U = N3.frac (541316191427669220949) (78528165991004005000) := rfl
  have hBridge2 : q11EdgeS002G013082Y = N3.frac (2570410213750000) (15705633198200801) := rfl
  have hInt3 : (78528165991004005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (15705633198200801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (12852051068750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (2570410213750000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (541316191427669220949 : Int) * 15705633198200801 * (12852051068750000000 : Int) = (541316191427669220949 : Int) * 78528165991004005000 * (2570410213750000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G013082F04U / q11EdgeS002G013082Y) = N3.frac (541316191427669220949) (12852051068750000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G013082F04AtanArgument = N3.frac (541316191427669220949) (12852051068750000000) := rfl
  have hInt10 : (12852051068750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (12852051068750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (541316191427669220949 : Int) * 12852051068750000000 = (541316191427669220949 : Int) * 12852051068750000000 := rfl
  have hBridge13 : (q11EdgeS002G013082F04U / q11EdgeS002G013082Y) = q11EdgeS002G013082F04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G013082F04LogK : Int := 6
def q11EdgeS002G013082F04LogDown : Rat := ((204199994875 : Rat) / 274877906944)
def q11EdgeS002G013082F04LogUp : Rat := ((816799979501 : Rat) / 1099511627776)
def q11EdgeS002G013082F04LogY : Rat := ((-70677912069 : Rat) / 479077901819)
theorem q11EdgeS002G013082F04LogK_exact : logRed q11EdgeS002G013082F04LogArgument = q11EdgeS002G013082F04LogK := by
  have hBridge1 : q11EdgeS002G013082F04LogArgument = N3.frac (293188394318430786584227695565124580460601) (6166672853910678022690587926040025000000) := rfl
  have hInt2 : (6166672853910678022690587926040025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (153762161080078844620880042800205899401 : Int) * 293188394318430786584227695565124580460601 + (-7310470683621773564561330516406578541362 : Int) * 6166672853910678022690587926040025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G013082F04LogArgument.num = (293188394318430786584227695565124580460601 : Int) ∧ q11EdgeS002G013082F04LogArgument.den = (6166672853910678022690587926040025000000 : Nat) := N3.canonical hInt2 (153762161080078844620880042800205899401) (-7310470683621773564561330516406578541362) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 137 ≤ 293188394318430786584227695565124580460601 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (293188394318430786584227695565124580460601 : Nat) < 2 ^ (137 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 293188394318430786584227695565124580460601 = 137 := N3.log2 hInt5 hInt6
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
  have hInt21 : (293188394318430786584227695565124580460601 : Int) * 1 * (197333531325141696726098813633280800000000 : Int) = (293188394318430786584227695565124580460601 : Int) * 6166672853910678022690587926040025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS002G013082F04LogArgument / pow2z (5 : Int)) = N3.frac (293188394318430786584227695565124580460601) (197333531325141696726098813633280800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (197333531325141696726098813633280800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 197333531325141696726098813633280799999999 rfl
  have hInt41 : (4 : Int) * 197333531325141696726098813633280800000000 < (293188394318430786584227695565124580460601 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 90231057654725572848287832162250541381802 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS002G013082F04LogArgument / pow2z (5 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (137 : Int) - 132 = 5 := rfl
  have he : (Nat.log2 q11EdgeS002G013082F04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G013082F04LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 293188394318430786584227695565124580460601 : Int) - (Nat.log2 6166672853910678022690587926040025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS002G013082F04LogArgument (5) he hBridge42
theorem q11EdgeS002G013082F04LogDown_exact : rdn (q11EdgeS002G013082F04LogArgument / pow2z q11EdgeS002G013082F04LogK) = q11EdgeS002G013082F04LogDown := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G013082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS002G013082F04LogK]
  have hBridge8 : pow2z q11EdgeS002G013082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G013082F04LogArgument = N3.frac (293188394318430786584227695565124580460601) (6166672853910678022690587926040025000000) := rfl
  have hInt10 : (6166672853910678022690587926040025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (394667062650283393452197627266561600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (293188394318430786584227695565124580460601 : Int) * 1 * (394667062650283393452197627266561600000000 : Int) = (293188394318430786584227695565124580460601 : Int) * 6166672853910678022690587926040025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS002G013082F04LogArgument / pow2z q11EdgeS002G013082F04LogK) = N3.frac (293188394318430786584227695565124580460601) (394667062650283393452197627266561600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (394667062650283393452197627266561600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (816799979500 : Int) * 394667062650283393452197627266561600000000 ≤ (293188394318430786584227695565124580460601 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12892794270800297355347762977289345253376 rfl
  have hInt18 : (293188394318430786584227695565124580460601 : Int) * 1099511627776 < ((816799979500 : Int)+1) * 394667062650283393452197627266561600000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 381774268379483096096849864289272254746623 rfl
  have hBridge19 : (rdn (q11EdgeS002G013082F04LogArgument / pow2z q11EdgeS002G013082F04LogK)) = N3.frac (816799979500) 1099511627776 := root129_rdn_cert (816799979500 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G013082F04LogDown = N3.frac (204199994875) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (816799979500 : Int) * 274877906944 = (204199994875 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G013082F04LogArgument / pow2z q11EdgeS002G013082F04LogK)) = q11EdgeS002G013082F04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G013082F04LogUp_exact : rup (q11EdgeS002G013082F04LogArgument / pow2z q11EdgeS002G013082F04LogK) = q11EdgeS002G013082F04LogUp := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G013082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS002G013082F04LogK]
  have hBridge8 : pow2z q11EdgeS002G013082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G013082F04LogArgument = N3.frac (293188394318430786584227695565124580460601) (6166672853910678022690587926040025000000) := rfl
  have hInt10 : (6166672853910678022690587926040025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (394667062650283393452197627266561600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (293188394318430786584227695565124580460601 : Int) * 1 * (394667062650283393452197627266561600000000 : Int) = (293188394318430786584227695565124580460601 : Int) * 6166672853910678022690587926040025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS002G013082F04LogArgument / pow2z q11EdgeS002G013082F04LogK) = N3.frac (293188394318430786584227695565124580460601) (394667062650283393452197627266561600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (394667062650283393452197627266561600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((816799979501 : Int)-1) * 394667062650283393452197627266561600000000 < (293188394318430786584227695565124580460601 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12892794270800297355347762977289345253375 rfl
  have hInt18 : (293188394318430786584227695565124580460601 : Int) * 1099511627776 ≤ (816799979501 : Int) * 394667062650283393452197627266561600000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 381774268379483096096849864289272254746624 rfl
  have hBridge19 : (rup (q11EdgeS002G013082F04LogArgument / pow2z q11EdgeS002G013082F04LogK)) = N3.frac (816799979501) 1099511627776 := root129_rup_cert (816799979501 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G013082F04LogUp = N3.frac (816799979501) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (816799979501 : Int) * 1099511627776 = (816799979501 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G013082F04LogArgument / pow2z q11EdgeS002G013082F04LogK)) = q11EdgeS002G013082F04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G013082F04LogY_exact : logCoordinate q11EdgeS002G013082F04LogDown = q11EdgeS002G013082F04LogY := by
  have hBridge1 : q11EdgeS002G013082F04LogDown = N3.frac (204199994875) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((204199994875 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-70677912069 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS002G013082F04LogDown - (1 : Rat)) = N3.frac (-70677912069) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((204199994875 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (479077901819 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS002G013082F04LogDown + (1 : Rat)) = N3.frac (479077901819) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (479077901819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (479077901819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-70677912069 : Int) * 274877906944 * (479077901819 : Int) = (-70677912069 : Int) * 274877906944 * (479077901819 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G013082F04LogDown - (1 : Rat)) / (q11EdgeS002G013082F04LogDown + (1 : Rat))) = N3.frac (-70677912069) (479077901819) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G013082F04LogDown = ((q11EdgeS002G013082F04LogDown - (1 : Rat)) / (q11EdgeS002G013082F04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G013082F04LogDown = N3.frac (-70677912069) (479077901819) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G013082F04LogY = N3.frac (-70677912069) (479077901819) := rfl
  have hInt23 : (479077901819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (479077901819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-70677912069 : Int) * 479077901819 = (-70677912069 : Int) * 479077901819 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G013082F04LogDown = q11EdgeS002G013082F04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G013082F04LogH0 : Rat := ((247003449153429276906436965157799913167703642906913393073144185143139887667504254605012549331899599654246069269425495212 : Rat) / 245200932751661343695068244142515207164621065951689061001886223837802586070960695646959661967675343198050420355955723385)
def q11EdgeS002G013082F04LogH1 : Rat := ((1082512842375042581861075765213917419061083066523251200787042346125499992239583884994917487419521 : Rat) / 3205022590351020824012598177273445293979974117289745785384121338092600551103263205600580451960355)
def q11EdgeS002G013082F04LogH2 : Rat := ((945674809136067592714901633917034274667328753213247651942927564880176992 : Rat) / 4654762882463323107432381526409663258304980544950878149933513847514306185)
def q11EdgeS002G013082F04LogH3 : Rat := ((589435446626562345335013264646739644069834609991 : Rat) / 4056161892372546836919070655810165233885689144317)
def q11EdgeS002G013082F04LogH4 : Rat := ((2569630301414149101343220 : Rat) / 22722047965118244947367339)
def q11EdgeS002G013082F04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G013082F04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G013082F04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G013082F04LogP1 : Rat := ((4995367254433295860761 : Rat) / 229515636011295403508761)
def q11EdgeS002G013082F04LogP2 : Rat := ((24953694006664444424466231143540615899499121 : Rat) / 52677427173669439440507411114417730310203755121)
def q11EdgeS002G013082F04LogP3 : Rat := ((124652865918039955767865764800630709154667680556521287902457891081 : Rat) / 12090293201203436642681510458206917554038910506365917272554581422115081)
def q11EdgeS002G013082F04LogP4 : Rat := ((622686844578241013740687710065164246321217811383040513069489770173441849697498679772641 : Rat) / 2774911333637247466677574179457528393056254647004108905094477348997922555067760351169333724641)
def q11EdgeS002G013082F04LogP5 : Rat := ((3110549473172540233266075400359852191985380765894982929223667307400176956626460261171140694418561581873239801 : Rat) / 636885539614704788818359075694844693934080690783607950654249932046240483301196612070025096019935956358572520405079801)
def q11EdgeS002G013082F04LogP6 : Rat := ((15538336981580847184672845421894473323063142169346275912019707370026565910390252758091783376338013368992347989838127668366059348561 : Rat) / 146175189691066043716734451070124504472203829370501095336582853176952697161813270551876227089342356935922926610353994372913249653263607636561)
theorem q11EdgeS002G013082F04LogH6_exact : hsum (q11EdgeS002G013082F04LogY ^ 2) 6 0 = q11EdgeS002G013082F04LogH6 := by
  have hBridge1 : q11EdgeS002G013082F04LogY = N3.frac (-70677912069) (479077901819) := rfl
  have hInt2 : (479077901819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (479077901819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (229515636011295403508761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-70677912069 : Int) * (-70677912069 : Int) * (229515636011295403508761 : Int) = (4995367254433295860761 : Int) * 479077901819 * 479077901819 := rfl
  have hBridge6 : (q11EdgeS002G013082F04LogY * q11EdgeS002G013082F04LogY) = N3.frac (4995367254433295860761) (229515636011295403508761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G013082F04LogY ^ 2) = (q11EdgeS002G013082F04LogY * q11EdgeS002G013082F04LogY) := pow_two q11EdgeS002G013082F04LogY
  have hBridge8 : (q11EdgeS002G013082F04LogY ^ 2) = N3.frac (4995367254433295860761) (229515636011295403508761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G013082F04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G013082F04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G013082F04LogH5_exact : hsum (q11EdgeS002G013082F04LogY ^ 2) 5 1 = q11EdgeS002G013082F04LogH5 := by
  have hBridge1 : q11EdgeS002G013082F04LogY = N3.frac (-70677912069) (479077901819) := rfl
  have hInt2 : (479077901819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (479077901819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (229515636011295403508761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-70677912069 : Int) * (-70677912069 : Int) * (229515636011295403508761 : Int) = (4995367254433295860761 : Int) * 479077901819 * 479077901819 := rfl
  have hBridge6 : (q11EdgeS002G013082F04LogY * q11EdgeS002G013082F04LogY) = N3.frac (4995367254433295860761) (229515636011295403508761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G013082F04LogY ^ 2) = (q11EdgeS002G013082F04LogY * q11EdgeS002G013082F04LogY) := pow_two q11EdgeS002G013082F04LogY
  have hBridge8 : (q11EdgeS002G013082F04LogY ^ 2) = N3.frac (4995367254433295860761) (229515636011295403508761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G013082F04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G013082F04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (229515636011295403508761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4995367254433295860761 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 229515636011295403508761 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G013082F04LogY ^ 2) * q11EdgeS002G013082F04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G013082F04LogY ^ 2) * q11EdgeS002G013082F04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G013082F04LogY ^ 2) * q11EdgeS002G013082F04LogH6)) = q11EdgeS002G013082F04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G013082F04LogY ^ 2) 5 0 q11EdgeS002G013082F04LogH6 q11EdgeS002G013082F04LogH5 q11EdgeS002G013082F04LogH6_exact hBridge32
theorem q11EdgeS002G013082F04LogH4_exact : hsum (q11EdgeS002G013082F04LogY ^ 2) 4 2 = q11EdgeS002G013082F04LogH4 := by
  have hBridge1 : q11EdgeS002G013082F04LogY = N3.frac (-70677912069) (479077901819) := rfl
  have hInt2 : (479077901819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (479077901819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (229515636011295403508761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-70677912069 : Int) * (-70677912069 : Int) * (229515636011295403508761 : Int) = (4995367254433295860761 : Int) * 479077901819 * 479077901819 := rfl
  have hBridge6 : (q11EdgeS002G013082F04LogY * q11EdgeS002G013082F04LogY) = N3.frac (4995367254433295860761) (229515636011295403508761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G013082F04LogY ^ 2) = (q11EdgeS002G013082F04LogY * q11EdgeS002G013082F04LogY) := pow_two q11EdgeS002G013082F04LogY
  have hBridge8 : (q11EdgeS002G013082F04LogY ^ 2) = N3.frac (4995367254433295860761) (229515636011295403508761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G013082F04LogH4 = N3.frac (2569630301414149101343220) (22722047965118244947367339) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G013082F04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (229515636011295403508761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2524671996124249438596371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4995367254433295860761 : Int) * (1 : Int) * (2524671996124249438596371 : Int) = (4995367254433295860761 : Int) * 229515636011295403508761 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G013082F04LogY ^ 2) * q11EdgeS002G013082F04LogH5) = N3.frac (4995367254433295860761) (2524671996124249438596371) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2524671996124249438596371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (22722047965118244947367339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2524671996124249438596371 + (4995367254433295860761 : Int) * 9) * (22722047965118244947367339 : Int) = (2569630301414149101343220 : Int) * 9 * 2524671996124249438596371 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G013082F04LogY ^ 2) * q11EdgeS002G013082F04LogH5)) = N3.frac (2569630301414149101343220) (22722047965118244947367339) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (22722047965118244947367339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (22722047965118244947367339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2569630301414149101343220 : Int) * 22722047965118244947367339 = (2569630301414149101343220 : Int) * 22722047965118244947367339 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G013082F04LogY ^ 2) * q11EdgeS002G013082F04LogH5)) = q11EdgeS002G013082F04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G013082F04LogY ^ 2) 4 1 q11EdgeS002G013082F04LogH5 q11EdgeS002G013082F04LogH4 q11EdgeS002G013082F04LogH5_exact hBridge32
theorem q11EdgeS002G013082F04LogH3_exact : hsum (q11EdgeS002G013082F04LogY ^ 2) 3 3 = q11EdgeS002G013082F04LogH3 := by
  have hBridge1 : q11EdgeS002G013082F04LogY = N3.frac (-70677912069) (479077901819) := rfl
  have hInt2 : (479077901819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (479077901819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (229515636011295403508761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-70677912069 : Int) * (-70677912069 : Int) * (229515636011295403508761 : Int) = (4995367254433295860761 : Int) * 479077901819 * 479077901819 := rfl
  have hBridge6 : (q11EdgeS002G013082F04LogY * q11EdgeS002G013082F04LogY) = N3.frac (4995367254433295860761) (229515636011295403508761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G013082F04LogY ^ 2) = (q11EdgeS002G013082F04LogY * q11EdgeS002G013082F04LogY) := pow_two q11EdgeS002G013082F04LogY
  have hBridge8 : (q11EdgeS002G013082F04LogY ^ 2) = N3.frac (4995367254433295860761) (229515636011295403508761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G013082F04LogH3 = N3.frac (589435446626562345335013264646739644069834609991) (4056161892372546836919070655810165233885689144317) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G013082F04LogH4 = N3.frac (2569630301414149101343220) (22722047965118244947367339) := rfl
  have hInt19 : (229515636011295403508761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (22722047965118244947367339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (579451698910363833845581522258595033412241306331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4995367254433295860761 : Int) * (2569630301414149101343220 : Int) * (579451698910363833845581522258595033412241306331 : Int) = (1426249673742644498490248912592087236799043380 : Int) * 229515636011295403508761 * 22722047965118244947367339 := rfl
  have hBridge23 : ((q11EdgeS002G013082F04LogY ^ 2) * q11EdgeS002G013082F04LogH4) = N3.frac (1426249673742644498490248912592087236799043380) (579451698910363833845581522258595033412241306331) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (579451698910363833845581522258595033412241306331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4056161892372546836919070655810165233885689144317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 579451698910363833845581522258595033412241306331 + (1426249673742644498490248912592087236799043380 : Int) * 7) * (4056161892372546836919070655810165233885689144317 : Int) = (589435446626562345335013264646739644069834609991 : Int) * 7 * 579451698910363833845581522258595033412241306331 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G013082F04LogY ^ 2) * q11EdgeS002G013082F04LogH4)) = N3.frac (589435446626562345335013264646739644069834609991) (4056161892372546836919070655810165233885689144317) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4056161892372546836919070655810165233885689144317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4056161892372546836919070655810165233885689144317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (589435446626562345335013264646739644069834609991 : Int) * 4056161892372546836919070655810165233885689144317 = (589435446626562345335013264646739644069834609991 : Int) * 4056161892372546836919070655810165233885689144317 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G013082F04LogY ^ 2) * q11EdgeS002G013082F04LogH4)) = q11EdgeS002G013082F04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G013082F04LogY ^ 2) 3 2 q11EdgeS002G013082F04LogH4 q11EdgeS002G013082F04LogH3 q11EdgeS002G013082F04LogH4_exact hBridge32
theorem q11EdgeS002G013082F04LogH2_exact : hsum (q11EdgeS002G013082F04LogY ^ 2) 2 4 = q11EdgeS002G013082F04LogH2 := by
  have hBridge1 : q11EdgeS002G013082F04LogY = N3.frac (-70677912069) (479077901819) := rfl
  have hInt2 : (479077901819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (479077901819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (229515636011295403508761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-70677912069 : Int) * (-70677912069 : Int) * (229515636011295403508761 : Int) = (4995367254433295860761 : Int) * 479077901819 * 479077901819 := rfl
  have hBridge6 : (q11EdgeS002G013082F04LogY * q11EdgeS002G013082F04LogY) = N3.frac (4995367254433295860761) (229515636011295403508761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G013082F04LogY ^ 2) = (q11EdgeS002G013082F04LogY * q11EdgeS002G013082F04LogY) := pow_two q11EdgeS002G013082F04LogY
  have hBridge8 : (q11EdgeS002G013082F04LogY ^ 2) = N3.frac (4995367254433295860761) (229515636011295403508761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G013082F04LogH2 = N3.frac (945674809136067592714901633917034274667328753213247651942927564880176992) (4654762882463323107432381526409663258304980544950878149933513847514306185) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G013082F04LogH3 = N3.frac (589435446626562345335013264646739644069834609991) (4056161892372546836919070655810165233885689144317) := rfl
  have hInt19 : (229515636011295403508761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4056161892372546836919070655810165233885689144317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (930952576492664621486476305281932651660996108990175629986702769502861237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4995367254433295860761 : Int) * (589435446626562345335013264646739644069834609991 : Int) * (930952576492664621486476305281932651660996108990175629986702769502861237 : Int) = (2944446528680594245685065727020324601266528844614404391244959075463151 : Int) * 229515636011295403508761 * 4056161892372546836919070655810165233885689144317 := rfl
  have hBridge23 : ((q11EdgeS002G013082F04LogY ^ 2) * q11EdgeS002G013082F04LogH3) = N3.frac (2944446528680594245685065727020324601266528844614404391244959075463151) (930952576492664621486476305281932651660996108990175629986702769502861237) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (930952576492664621486476305281932651660996108990175629986702769502861237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4654762882463323107432381526409663258304980544950878149933513847514306185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 930952576492664621486476305281932651660996108990175629986702769502861237 + (2944446528680594245685065727020324601266528844614404391244959075463151 : Int) * 5) * (4654762882463323107432381526409663258304980544950878149933513847514306185 : Int) = (945674809136067592714901633917034274667328753213247651942927564880176992 : Int) * 5 * 930952576492664621486476305281932651660996108990175629986702769502861237 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G013082F04LogY ^ 2) * q11EdgeS002G013082F04LogH3)) = N3.frac (945674809136067592714901633917034274667328753213247651942927564880176992) (4654762882463323107432381526409663258304980544950878149933513847514306185) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4654762882463323107432381526409663258304980544950878149933513847514306185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4654762882463323107432381526409663258304980544950878149933513847514306185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (945674809136067592714901633917034274667328753213247651942927564880176992 : Int) * 4654762882463323107432381526409663258304980544950878149933513847514306185 = (945674809136067592714901633917034274667328753213247651942927564880176992 : Int) * 4654762882463323107432381526409663258304980544950878149933513847514306185 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G013082F04LogY ^ 2) * q11EdgeS002G013082F04LogH3)) = q11EdgeS002G013082F04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G013082F04LogY ^ 2) 2 3 q11EdgeS002G013082F04LogH3 q11EdgeS002G013082F04LogH2 q11EdgeS002G013082F04LogH3_exact hBridge32
theorem q11EdgeS002G013082F04LogH1_exact : hsum (q11EdgeS002G013082F04LogY ^ 2) 1 5 = q11EdgeS002G013082F04LogH1 := by
  have hBridge1 : q11EdgeS002G013082F04LogY = N3.frac (-70677912069) (479077901819) := rfl
  have hInt2 : (479077901819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (479077901819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (229515636011295403508761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-70677912069 : Int) * (-70677912069 : Int) * (229515636011295403508761 : Int) = (4995367254433295860761 : Int) * 479077901819 * 479077901819 := rfl
  have hBridge6 : (q11EdgeS002G013082F04LogY * q11EdgeS002G013082F04LogY) = N3.frac (4995367254433295860761) (229515636011295403508761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G013082F04LogY ^ 2) = (q11EdgeS002G013082F04LogY * q11EdgeS002G013082F04LogY) := pow_two q11EdgeS002G013082F04LogY
  have hBridge8 : (q11EdgeS002G013082F04LogY ^ 2) = N3.frac (4995367254433295860761) (229515636011295403508761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G013082F04LogH1 = N3.frac (1082512842375042581861075765213917419061083066523251200787042346125499992239583884994917487419521) (3205022590351020824012598177273445293979974117289745785384121338092600551103263205600580451960355) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G013082F04LogH2 = N3.frac (945674809136067592714901633917034274667328753213247651942927564880176992) (4654762882463323107432381526409663258304980544950878149933513847514306185) := rfl
  have hInt19 : (229515636011295403508761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4654762882463323107432381526409663258304980544950878149933513847514306185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1068340863450340274670866059091148431326658039096581928461373779364200183701087735200193483986785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4995367254433295860761 : Int) * (945674809136067592714901633917034274667328753213247651942927564880176992 : Int) * (1068340863450340274670866059091148431326658039096581928461373779364200183701087735200193483986785 : Int) = (4723992974900769063403235374256329244808342475556424108556188920433269512832049931574667810912 : Int) * 229515636011295403508761 * 4654762882463323107432381526409663258304980544950878149933513847514306185 := rfl
  have hBridge23 : ((q11EdgeS002G013082F04LogY ^ 2) * q11EdgeS002G013082F04LogH2) = N3.frac (4723992974900769063403235374256329244808342475556424108556188920433269512832049931574667810912) (1068340863450340274670866059091148431326658039096581928461373779364200183701087735200193483986785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1068340863450340274670866059091148431326658039096581928461373779364200183701087735200193483986785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3205022590351020824012598177273445293979974117289745785384121338092600551103263205600580451960355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1068340863450340274670866059091148431326658039096581928461373779364200183701087735200193483986785 + (4723992974900769063403235374256329244808342475556424108556188920433269512832049931574667810912 : Int) * 3) * (3205022590351020824012598177273445293979974117289745785384121338092600551103263205600580451960355 : Int) = (1082512842375042581861075765213917419061083066523251200787042346125499992239583884994917487419521 : Int) * 3 * 1068340863450340274670866059091148431326658039096581928461373779364200183701087735200193483986785 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G013082F04LogY ^ 2) * q11EdgeS002G013082F04LogH2)) = N3.frac (1082512842375042581861075765213917419061083066523251200787042346125499992239583884994917487419521) (3205022590351020824012598177273445293979974117289745785384121338092600551103263205600580451960355) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3205022590351020824012598177273445293979974117289745785384121338092600551103263205600580451960355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3205022590351020824012598177273445293979974117289745785384121338092600551103263205600580451960355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1082512842375042581861075765213917419061083066523251200787042346125499992239583884994917487419521 : Int) * 3205022590351020824012598177273445293979974117289745785384121338092600551103263205600580451960355 = (1082512842375042581861075765213917419061083066523251200787042346125499992239583884994917487419521 : Int) * 3205022590351020824012598177273445293979974117289745785384121338092600551103263205600580451960355 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G013082F04LogY ^ 2) * q11EdgeS002G013082F04LogH2)) = q11EdgeS002G013082F04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G013082F04LogY ^ 2) 1 4 q11EdgeS002G013082F04LogH2 q11EdgeS002G013082F04LogH1 q11EdgeS002G013082F04LogH2_exact hBridge32
theorem q11EdgeS002G013082F04LogH0_exact : hsum (q11EdgeS002G013082F04LogY ^ 2) 0 6 = q11EdgeS002G013082F04LogH0 := by
  have hBridge1 : q11EdgeS002G013082F04LogY = N3.frac (-70677912069) (479077901819) := rfl
  have hInt2 : (479077901819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (479077901819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (229515636011295403508761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-70677912069 : Int) * (-70677912069 : Int) * (229515636011295403508761 : Int) = (4995367254433295860761 : Int) * 479077901819 * 479077901819 := rfl
  have hBridge6 : (q11EdgeS002G013082F04LogY * q11EdgeS002G013082F04LogY) = N3.frac (4995367254433295860761) (229515636011295403508761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G013082F04LogY ^ 2) = (q11EdgeS002G013082F04LogY * q11EdgeS002G013082F04LogY) := pow_two q11EdgeS002G013082F04LogY
  have hBridge8 : (q11EdgeS002G013082F04LogY ^ 2) = N3.frac (4995367254433295860761) (229515636011295403508761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G013082F04LogH0 = N3.frac (247003449153429276906436965157799913167703642906913393073144185143139887667504254605012549331899599654246069269425495212) (245200932751661343695068244142515207164621065951689061001886223837802586070960695646959661967675343198050420355955723385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G013082F04LogH1 = N3.frac (1082512842375042581861075765213917419061083066523251200787042346125499992239583884994917487419521) (3205022590351020824012598177273445293979974117289745785384121338092600551103263205600580451960355) := rfl
  have hInt19 : (229515636011295403508761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3205022590351020824012598177273445293979974117289745785384121338092600551103263205600580451960355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (245200932751661343695068244142515207164621065951689061001886223837802586070960695646959661967675343198050420355955723385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4995367254433295860761 : Int) * (1082512842375042581861075765213917419061083066523251200787042346125499992239583884994917487419521 : Int) * (245200932751661343695068244142515207164621065951689061001886223837802586070960695646959661967675343198050420355955723385 : Int) = (1802516401767933211368721015284706003082576955224332071257961305337301596543558958052887364224256456195648913469771827 : Int) * 229515636011295403508761 * 3205022590351020824012598177273445293979974117289745785384121338092600551103263205600580451960355 := rfl
  have hBridge23 : ((q11EdgeS002G013082F04LogY ^ 2) * q11EdgeS002G013082F04LogH1) = N3.frac (1802516401767933211368721015284706003082576955224332071257961305337301596543558958052887364224256456195648913469771827) (245200932751661343695068244142515207164621065951689061001886223837802586070960695646959661967675343198050420355955723385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (245200932751661343695068244142515207164621065951689061001886223837802586070960695646959661967675343198050420355955723385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (245200932751661343695068244142515207164621065951689061001886223837802586070960695646959661967675343198050420355955723385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 245200932751661343695068244142515207164621065951689061001886223837802586070960695646959661967675343198050420355955723385 + (1802516401767933211368721015284706003082576955224332071257961305337301596543558958052887364224256456195648913469771827 : Int) * 1) * (245200932751661343695068244142515207164621065951689061001886223837802586070960695646959661967675343198050420355955723385 : Int) = (247003449153429276906436965157799913167703642906913393073144185143139887667504254605012549331899599654246069269425495212 : Int) * 1 * 245200932751661343695068244142515207164621065951689061001886223837802586070960695646959661967675343198050420355955723385 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G013082F04LogY ^ 2) * q11EdgeS002G013082F04LogH1)) = N3.frac (247003449153429276906436965157799913167703642906913393073144185143139887667504254605012549331899599654246069269425495212) (245200932751661343695068244142515207164621065951689061001886223837802586070960695646959661967675343198050420355955723385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (245200932751661343695068244142515207164621065951689061001886223837802586070960695646959661967675343198050420355955723385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (245200932751661343695068244142515207164621065951689061001886223837802586070960695646959661967675343198050420355955723385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (247003449153429276906436965157799913167703642906913393073144185143139887667504254605012549331899599654246069269425495212 : Int) * 245200932751661343695068244142515207164621065951689061001886223837802586070960695646959661967675343198050420355955723385 = (247003449153429276906436965157799913167703642906913393073144185143139887667504254605012549331899599654246069269425495212 : Int) * 245200932751661343695068244142515207164621065951689061001886223837802586070960695646959661967675343198050420355955723385 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G013082F04LogY ^ 2) * q11EdgeS002G013082F04LogH1)) = q11EdgeS002G013082F04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G013082F04LogY ^ 2) 0 5 q11EdgeS002G013082F04LogH1 q11EdgeS002G013082F04LogH0 q11EdgeS002G013082F04LogH1_exact hBridge32
theorem q11EdgeS002G013082F04LogP0_exact : (q11EdgeS002G013082F04LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G013082F04LogP0 := by
  have hBridge1 : q11EdgeS002G013082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G013082F04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G013082F04LogP1_exact : (q11EdgeS002G013082F04LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G013082F04LogP1 := by
  have hBridge1 : q11EdgeS002G013082F04LogP1 = N3.frac (4995367254433295860761) (229515636011295403508761) := rfl
  have hBridge2 : q11EdgeS002G013082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G013082F04LogY = N3.frac (-70677912069) (479077901819) := rfl
  have hInt4 : (479077901819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (479077901819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (229515636011295403508761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-70677912069 : Int) * (-70677912069 : Int) * (229515636011295403508761 : Int) = (4995367254433295860761 : Int) * 479077901819 * 479077901819 := rfl
  have hBridge8 : (q11EdgeS002G013082F04LogY * q11EdgeS002G013082F04LogY) = N3.frac (4995367254433295860761) (229515636011295403508761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G013082F04LogY ^ 2) = (q11EdgeS002G013082F04LogY * q11EdgeS002G013082F04LogY) := pow_two q11EdgeS002G013082F04LogY
  have hBridge10 : (q11EdgeS002G013082F04LogY ^ 2) = N3.frac (4995367254433295860761) (229515636011295403508761) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (229515636011295403508761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (229515636011295403508761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (4995367254433295860761 : Int) * (229515636011295403508761 : Int) = (4995367254433295860761 : Int) * 1 * 229515636011295403508761 := rfl
  have hBridge15 : (q11EdgeS002G013082F04LogP0 * (q11EdgeS002G013082F04LogY ^ 2)) = N3.frac (4995367254433295860761) (229515636011295403508761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (229515636011295403508761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (229515636011295403508761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4995367254433295860761 : Int) * 229515636011295403508761 = (4995367254433295860761 : Int) * 229515636011295403508761 := rfl
  have hBridge19 : (q11EdgeS002G013082F04LogP0 * (q11EdgeS002G013082F04LogY ^ 2)) = q11EdgeS002G013082F04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G013082F04LogY ^ 2) 0 q11EdgeS002G013082F04LogP0 q11EdgeS002G013082F04LogP1 q11EdgeS002G013082F04LogP0_exact hBridge19
theorem q11EdgeS002G013082F04LogP2_exact : (q11EdgeS002G013082F04LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G013082F04LogP2 := by
  have hBridge1 : q11EdgeS002G013082F04LogP2 = N3.frac (24953694006664444424466231143540615899499121) (52677427173669439440507411114417730310203755121) := rfl
  have hBridge2 : q11EdgeS002G013082F04LogP1 = N3.frac (4995367254433295860761) (229515636011295403508761) := rfl
  have hBridge3 : q11EdgeS002G013082F04LogY = N3.frac (-70677912069) (479077901819) := rfl
  have hInt4 : (479077901819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (479077901819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (229515636011295403508761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-70677912069 : Int) * (-70677912069 : Int) * (229515636011295403508761 : Int) = (4995367254433295860761 : Int) * 479077901819 * 479077901819 := rfl
  have hBridge8 : (q11EdgeS002G013082F04LogY * q11EdgeS002G013082F04LogY) = N3.frac (4995367254433295860761) (229515636011295403508761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G013082F04LogY ^ 2) = (q11EdgeS002G013082F04LogY * q11EdgeS002G013082F04LogY) := pow_two q11EdgeS002G013082F04LogY
  have hBridge10 : (q11EdgeS002G013082F04LogY ^ 2) = N3.frac (4995367254433295860761) (229515636011295403508761) := hBridge9.trans hBridge8
  have hInt11 : (229515636011295403508761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (229515636011295403508761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (52677427173669439440507411114417730310203755121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4995367254433295860761 : Int) * (4995367254433295860761 : Int) * (52677427173669439440507411114417730310203755121 : Int) = (24953694006664444424466231143540615899499121 : Int) * 229515636011295403508761 * 229515636011295403508761 := rfl
  have hBridge15 : (q11EdgeS002G013082F04LogP1 * (q11EdgeS002G013082F04LogY ^ 2)) = N3.frac (24953694006664444424466231143540615899499121) (52677427173669439440507411114417730310203755121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (52677427173669439440507411114417730310203755121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (52677427173669439440507411114417730310203755121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (24953694006664444424466231143540615899499121 : Int) * 52677427173669439440507411114417730310203755121 = (24953694006664444424466231143540615899499121 : Int) * 52677427173669439440507411114417730310203755121 := rfl
  have hBridge19 : (q11EdgeS002G013082F04LogP1 * (q11EdgeS002G013082F04LogY ^ 2)) = q11EdgeS002G013082F04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G013082F04LogY ^ 2) 1 q11EdgeS002G013082F04LogP1 q11EdgeS002G013082F04LogP2 q11EdgeS002G013082F04LogP1_exact hBridge19
theorem q11EdgeS002G013082F04LogP3_exact : (q11EdgeS002G013082F04LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G013082F04LogP3 := by
  have hBridge1 : q11EdgeS002G013082F04LogP3 = N3.frac (124652865918039955767865764800630709154667680556521287902457891081) (12090293201203436642681510458206917554038910506365917272554581422115081) := rfl
  have hBridge2 : q11EdgeS002G013082F04LogP2 = N3.frac (24953694006664444424466231143540615899499121) (52677427173669439440507411114417730310203755121) := rfl
  have hBridge3 : q11EdgeS002G013082F04LogY = N3.frac (-70677912069) (479077901819) := rfl
  have hInt4 : (479077901819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (479077901819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (229515636011295403508761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-70677912069 : Int) * (-70677912069 : Int) * (229515636011295403508761 : Int) = (4995367254433295860761 : Int) * 479077901819 * 479077901819 := rfl
  have hBridge8 : (q11EdgeS002G013082F04LogY * q11EdgeS002G013082F04LogY) = N3.frac (4995367254433295860761) (229515636011295403508761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G013082F04LogY ^ 2) = (q11EdgeS002G013082F04LogY * q11EdgeS002G013082F04LogY) := pow_two q11EdgeS002G013082F04LogY
  have hBridge10 : (q11EdgeS002G013082F04LogY ^ 2) = N3.frac (4995367254433295860761) (229515636011295403508761) := hBridge9.trans hBridge8
  have hInt11 : (52677427173669439440507411114417730310203755121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (229515636011295403508761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (12090293201203436642681510458206917554038910506365917272554581422115081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (24953694006664444424466231143540615899499121 : Int) * (4995367254433295860761 : Int) * (12090293201203436642681510458206917554038910506365917272554581422115081 : Int) = (124652865918039955767865764800630709154667680556521287902457891081 : Int) * 52677427173669439440507411114417730310203755121 * 229515636011295403508761 := rfl
  have hBridge15 : (q11EdgeS002G013082F04LogP2 * (q11EdgeS002G013082F04LogY ^ 2)) = N3.frac (124652865918039955767865764800630709154667680556521287902457891081) (12090293201203436642681510458206917554038910506365917272554581422115081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (12090293201203436642681510458206917554038910506365917272554581422115081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (12090293201203436642681510458206917554038910506365917272554581422115081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (124652865918039955767865764800630709154667680556521287902457891081 : Int) * 12090293201203436642681510458206917554038910506365917272554581422115081 = (124652865918039955767865764800630709154667680556521287902457891081 : Int) * 12090293201203436642681510458206917554038910506365917272554581422115081 := rfl
  have hBridge19 : (q11EdgeS002G013082F04LogP2 * (q11EdgeS002G013082F04LogY ^ 2)) = q11EdgeS002G013082F04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G013082F04LogY ^ 2) 2 q11EdgeS002G013082F04LogP2 q11EdgeS002G013082F04LogP3 q11EdgeS002G013082F04LogP2_exact hBridge19
theorem q11EdgeS002G013082F04LogP4_exact : (q11EdgeS002G013082F04LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G013082F04LogP4 := by
  have hBridge1 : q11EdgeS002G013082F04LogP4 = N3.frac (622686844578241013740687710065164246321217811383040513069489770173441849697498679772641) (2774911333637247466677574179457528393056254647004108905094477348997922555067760351169333724641) := rfl
  have hBridge2 : q11EdgeS002G013082F04LogP3 = N3.frac (124652865918039955767865764800630709154667680556521287902457891081) (12090293201203436642681510458206917554038910506365917272554581422115081) := rfl
  have hBridge3 : q11EdgeS002G013082F04LogY = N3.frac (-70677912069) (479077901819) := rfl
  have hInt4 : (479077901819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (479077901819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (229515636011295403508761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-70677912069 : Int) * (-70677912069 : Int) * (229515636011295403508761 : Int) = (4995367254433295860761 : Int) * 479077901819 * 479077901819 := rfl
  have hBridge8 : (q11EdgeS002G013082F04LogY * q11EdgeS002G013082F04LogY) = N3.frac (4995367254433295860761) (229515636011295403508761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G013082F04LogY ^ 2) = (q11EdgeS002G013082F04LogY * q11EdgeS002G013082F04LogY) := pow_two q11EdgeS002G013082F04LogY
  have hBridge10 : (q11EdgeS002G013082F04LogY ^ 2) = N3.frac (4995367254433295860761) (229515636011295403508761) := hBridge9.trans hBridge8
  have hInt11 : (12090293201203436642681510458206917554038910506365917272554581422115081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (229515636011295403508761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2774911333637247466677574179457528393056254647004108905094477348997922555067760351169333724641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (124652865918039955767865764800630709154667680556521287902457891081 : Int) * (4995367254433295860761 : Int) * (2774911333637247466677574179457528393056254647004108905094477348997922555067760351169333724641 : Int) = (622686844578241013740687710065164246321217811383040513069489770173441849697498679772641 : Int) * 12090293201203436642681510458206917554038910506365917272554581422115081 * 229515636011295403508761 := rfl
  have hBridge15 : (q11EdgeS002G013082F04LogP3 * (q11EdgeS002G013082F04LogY ^ 2)) = N3.frac (622686844578241013740687710065164246321217811383040513069489770173441849697498679772641) (2774911333637247466677574179457528393056254647004108905094477348997922555067760351169333724641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2774911333637247466677574179457528393056254647004108905094477348997922555067760351169333724641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2774911333637247466677574179457528393056254647004108905094477348997922555067760351169333724641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (622686844578241013740687710065164246321217811383040513069489770173441849697498679772641 : Int) * 2774911333637247466677574179457528393056254647004108905094477348997922555067760351169333724641 = (622686844578241013740687710065164246321217811383040513069489770173441849697498679772641 : Int) * 2774911333637247466677574179457528393056254647004108905094477348997922555067760351169333724641 := rfl
  have hBridge19 : (q11EdgeS002G013082F04LogP3 * (q11EdgeS002G013082F04LogY ^ 2)) = q11EdgeS002G013082F04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G013082F04LogY ^ 2) 3 q11EdgeS002G013082F04LogP3 q11EdgeS002G013082F04LogP4 q11EdgeS002G013082F04LogP3_exact hBridge19
theorem q11EdgeS002G013082F04LogP5_exact : (q11EdgeS002G013082F04LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G013082F04LogP5 := by
  have hBridge1 : q11EdgeS002G013082F04LogP5 = N3.frac (3110549473172540233266075400359852191985380765894982929223667307400176956626460261171140694418561581873239801) (636885539614704788818359075694844693934080690783607950654249932046240483301196612070025096019935956358572520405079801) := rfl
  have hBridge2 : q11EdgeS002G013082F04LogP4 = N3.frac (622686844578241013740687710065164246321217811383040513069489770173441849697498679772641) (2774911333637247466677574179457528393056254647004108905094477348997922555067760351169333724641) := rfl
  have hBridge3 : q11EdgeS002G013082F04LogY = N3.frac (-70677912069) (479077901819) := rfl
  have hInt4 : (479077901819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (479077901819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (229515636011295403508761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-70677912069 : Int) * (-70677912069 : Int) * (229515636011295403508761 : Int) = (4995367254433295860761 : Int) * 479077901819 * 479077901819 := rfl
  have hBridge8 : (q11EdgeS002G013082F04LogY * q11EdgeS002G013082F04LogY) = N3.frac (4995367254433295860761) (229515636011295403508761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G013082F04LogY ^ 2) = (q11EdgeS002G013082F04LogY * q11EdgeS002G013082F04LogY) := pow_two q11EdgeS002G013082F04LogY
  have hBridge10 : (q11EdgeS002G013082F04LogY ^ 2) = N3.frac (4995367254433295860761) (229515636011295403508761) := hBridge9.trans hBridge8
  have hInt11 : (2774911333637247466677574179457528393056254647004108905094477348997922555067760351169333724641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (229515636011295403508761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (636885539614704788818359075694844693934080690783607950654249932046240483301196612070025096019935956358572520405079801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (622686844578241013740687710065164246321217811383040513069489770173441849697498679772641 : Int) * (4995367254433295860761 : Int) * (636885539614704788818359075694844693934080690783607950654249932046240483301196612070025096019935956358572520405079801 : Int) = (3110549473172540233266075400359852191985380765894982929223667307400176956626460261171140694418561581873239801 : Int) * 2774911333637247466677574179457528393056254647004108905094477348997922555067760351169333724641 * 229515636011295403508761 := rfl
  have hBridge15 : (q11EdgeS002G013082F04LogP4 * (q11EdgeS002G013082F04LogY ^ 2)) = N3.frac (3110549473172540233266075400359852191985380765894982929223667307400176956626460261171140694418561581873239801) (636885539614704788818359075694844693934080690783607950654249932046240483301196612070025096019935956358572520405079801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (636885539614704788818359075694844693934080690783607950654249932046240483301196612070025096019935956358572520405079801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (636885539614704788818359075694844693934080690783607950654249932046240483301196612070025096019935956358572520405079801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3110549473172540233266075400359852191985380765894982929223667307400176956626460261171140694418561581873239801 : Int) * 636885539614704788818359075694844693934080690783607950654249932046240483301196612070025096019935956358572520405079801 = (3110549473172540233266075400359852191985380765894982929223667307400176956626460261171140694418561581873239801 : Int) * 636885539614704788818359075694844693934080690783607950654249932046240483301196612070025096019935956358572520405079801 := rfl
  have hBridge19 : (q11EdgeS002G013082F04LogP4 * (q11EdgeS002G013082F04LogY ^ 2)) = q11EdgeS002G013082F04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G013082F04LogY ^ 2) 4 q11EdgeS002G013082F04LogP4 q11EdgeS002G013082F04LogP5 q11EdgeS002G013082F04LogP4_exact hBridge19
theorem q11EdgeS002G013082F04LogP6_exact : (q11EdgeS002G013082F04LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G013082F04LogP6 := by
  have hBridge1 : q11EdgeS002G013082F04LogP6 = N3.frac (15538336981580847184672845421894473323063142169346275912019707370026565910390252758091783376338013368992347989838127668366059348561) (146175189691066043716734451070124504472203829370501095336582853176952697161813270551876227089342356935922926610353994372913249653263607636561) := rfl
  have hBridge2 : q11EdgeS002G013082F04LogP5 = N3.frac (3110549473172540233266075400359852191985380765894982929223667307400176956626460261171140694418561581873239801) (636885539614704788818359075694844693934080690783607950654249932046240483301196612070025096019935956358572520405079801) := rfl
  have hBridge3 : q11EdgeS002G013082F04LogY = N3.frac (-70677912069) (479077901819) := rfl
  have hInt4 : (479077901819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (479077901819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (229515636011295403508761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-70677912069 : Int) * (-70677912069 : Int) * (229515636011295403508761 : Int) = (4995367254433295860761 : Int) * 479077901819 * 479077901819 := rfl
  have hBridge8 : (q11EdgeS002G013082F04LogY * q11EdgeS002G013082F04LogY) = N3.frac (4995367254433295860761) (229515636011295403508761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G013082F04LogY ^ 2) = (q11EdgeS002G013082F04LogY * q11EdgeS002G013082F04LogY) := pow_two q11EdgeS002G013082F04LogY
  have hBridge10 : (q11EdgeS002G013082F04LogY ^ 2) = N3.frac (4995367254433295860761) (229515636011295403508761) := hBridge9.trans hBridge8
  have hInt11 : (636885539614704788818359075694844693934080690783607950654249932046240483301196612070025096019935956358572520405079801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (229515636011295403508761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (146175189691066043716734451070124504472203829370501095336582853176952697161813270551876227089342356935922926610353994372913249653263607636561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3110549473172540233266075400359852191985380765894982929223667307400176956626460261171140694418561581873239801 : Int) * (4995367254433295860761 : Int) * (146175189691066043716734451070124504472203829370501095336582853176952697161813270551876227089342356935922926610353994372913249653263607636561 : Int) = (15538336981580847184672845421894473323063142169346275912019707370026565910390252758091783376338013368992347989838127668366059348561 : Int) * 636885539614704788818359075694844693934080690783607950654249932046240483301196612070025096019935956358572520405079801 * 229515636011295403508761 := rfl
  have hBridge15 : (q11EdgeS002G013082F04LogP5 * (q11EdgeS002G013082F04LogY ^ 2)) = N3.frac (15538336981580847184672845421894473323063142169346275912019707370026565910390252758091783376338013368992347989838127668366059348561) (146175189691066043716734451070124504472203829370501095336582853176952697161813270551876227089342356935922926610353994372913249653263607636561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (146175189691066043716734451070124504472203829370501095336582853176952697161813270551876227089342356935922926610353994372913249653263607636561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (146175189691066043716734451070124504472203829370501095336582853176952697161813270551876227089342356935922926610353994372913249653263607636561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (15538336981580847184672845421894473323063142169346275912019707370026565910390252758091783376338013368992347989838127668366059348561 : Int) * 146175189691066043716734451070124504472203829370501095336582853176952697161813270551876227089342356935922926610353994372913249653263607636561 = (15538336981580847184672845421894473323063142169346275912019707370026565910390252758091783376338013368992347989838127668366059348561 : Int) * 146175189691066043716734451070124504472203829370501095336582853176952697161813270551876227089342356935922926610353994372913249653263607636561 := rfl
  have hBridge19 : (q11EdgeS002G013082F04LogP5 * (q11EdgeS002G013082F04LogY ^ 2)) = q11EdgeS002G013082F04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G013082F04LogY ^ 2) 5 q11EdgeS002G013082F04LogP5 q11EdgeS002G013082F04LogP6 q11EdgeS002G013082F04LogP5_exact hBridge19
def q11EdgeS002G013082F04LogPositive : QI := ⟨((2122967804047 : Rat) / 549755813888), ((4245935608167 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G013082F04LogPositive_exact : logPos q11EdgeS002G013082F04LogArgument q11EdgeS002G013082F04LogK = q11EdgeS002G013082F04LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G013082F04LogArgument q11EdgeS002G013082F04LogK q11EdgeS002G013082F04LogDown q11EdgeS002G013082F04LogUp q11EdgeS002G013082F04LogY q11EdgeS002G013082F04LogH0 q11EdgeS002G013082F04LogP6 q11EdgeS002G013082F04LogPositive
    q11EdgeS002G013082F04LogDown_exact q11EdgeS002G013082F04LogUp_exact q11EdgeS002G013082F04LogY_exact q11EdgeS002G013082F04LogH0_exact q11EdgeS002G013082F04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G013082F04LogDown = N3.frac (204199994875) (274877906944) := rfl
  have hBridge5 : q11EdgeS002G013082F04LogUp = N3.frac (816799979501) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G013082F04LogY = N3.frac (-70677912069) (479077901819) := rfl
  have hBridge7 : q11EdgeS002G013082F04LogH0 = N3.frac (247003449153429276906436965157799913167703642906913393073144185143139887667504254605012549331899599654246069269425495212) (245200932751661343695068244142515207164621065951689061001886223837802586070960695646959661967675343198050420355955723385) := rfl
  have hBridge8 : q11EdgeS002G013082F04LogP6 = N3.frac (15538336981580847184672845421894473323063142169346275912019707370026565910390252758091783376338013368992347989838127668366059348561) (146175189691066043716734451070124504472203829370501095336582853176952697161813270551876227089342356935922926610353994372913249653263607636561) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (204199994875 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 204199994874 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G013082F04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (479077901819 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 479077901818 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-70677912069 : Int) * 1 < (0 : Int) * 479077901819 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 70677912068 rfl
  have hBridge16 : q11EdgeS002G013082F04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G013082F04LogY) = N3.frac (70677912069) (479077901819) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-70677912069) (479077901819))
  have hInt18 : (479077901819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (245200932751661343695068244142515207164621065951689061001886223837802586070960695646959661967675343198050420355955723385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (117470348386727634723883518941812622261726776404342415763877950117575444710408005116162081622003396420302728755502235079750152337315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-70677912069 : Int) * (247003449153429276906436965157799913167703642906913393073144185143139887667504254605012549331899599654246069269425495212 : Int) * (117470348386727634723883518941812622261726776404342415763877950117575444710408005116162081622003396420302728755502235079750152337315 : Int) = (-17457688060005786923003404163514198972362793324025800347822118402905497159130403215656465288321524601099106486313338220740516513628 : Int) * 479077901819 * 245200932751661343695068244142515207164621065951689061001886223837802586070960695646959661967675343198050420355955723385 := rfl
  have hBridge22 : (q11EdgeS002G013082F04LogY * q11EdgeS002G013082F04LogH0) = N3.frac (-17457688060005786923003404163514198972362793324025800347822118402905497159130403215656465288321524601099106486313338220740516513628) (117470348386727634723883518941812622261726776404342415763877950117575444710408005116162081622003396420302728755502235079750152337315) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (117470348386727634723883518941812622261726776404342415763877950117575444710408005116162081622003396420302728755502235079750152337315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (117470348386727634723883518941812622261726776404342415763877950117575444710408005116162081622003396420302728755502235079750152337315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-17457688060005786923003404163514198972362793324025800347822118402905497159130403215656465288321524601099106486313338220740516513628 : Int) * (117470348386727634723883518941812622261726776404342415763877950117575444710408005116162081622003396420302728755502235079750152337315 : Int) = (-34915376120011573846006808327028397944725586648051600695644236805810994318260806431312930576643049202198212972626676441481033027256 : Int) * 1 * 117470348386727634723883518941812622261726776404342415763877950117575444710408005116162081622003396420302728755502235079750152337315 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G013082F04LogY * q11EdgeS002G013082F04LogH0)) = N3.frac (-34915376120011573846006808327028397944725586648051600695644236805810994318260806431312930576643049202198212972626676441481033027256) (117470348386727634723883518941812622261726776404342415763877950117575444710408005116162081622003396420302728755502235079750152337315) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (479077901819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (146175189691066043716734451070124504472203829370501095336582853176952697161813270551876227089342356935922926610353994372913249653263607636561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (70029303175190239033170469197067966837640492581716752326491398893267036484494417985463043067748105817426137508786313385021012290390458412234109392804459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (70677912069 : Int) * (15538336981580847184672845421894473323063142169346275912019707370026565910390252758091783376338013368992347989838127668366059348561 : Int) * (70029303175190239033170469197067966837640492581716752326491398893267036484494417985463043067748105817426137508786313385021012290390458412234109392804459 : Int) = (1098217214882661989932833573260686792924522991979901996122341657693848871608595217911095793704214044115787622359628092888372335541629779682709 : Int) * 479077901819 * 146175189691066043716734451070124504472203829370501095336582853176952697161813270551876227089342356935922926610353994372913249653263607636561 := rfl
  have hBridge32 : ((-q11EdgeS002G013082F04LogY) * q11EdgeS002G013082F04LogP6) = N3.frac (1098217214882661989932833573260686792924522991979901996122341657693848871608595217911095793704214044115787622359628092888372335541629779682709) (70029303175190239033170469197067966837640492581716752326491398893267036484494417985463043067748105817426137508786313385021012290390458412234109392804459) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (479077901819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (479077901819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (229515636011295403508761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-70677912069 : Int) * (-70677912069 : Int) * (229515636011295403508761 : Int) = (4995367254433295860761 : Int) * 479077901819 * 479077901819 := rfl
  have hBridge37 : (q11EdgeS002G013082F04LogY * q11EdgeS002G013082F04LogY) = N3.frac (4995367254433295860761) (229515636011295403508761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G013082F04LogY ^ 2) = (q11EdgeS002G013082F04LogY * q11EdgeS002G013082F04LogY) := pow_two q11EdgeS002G013082F04LogY
  have hBridge39 : (q11EdgeS002G013082F04LogY ^ 2) = N3.frac (4995367254433295860761) (229515636011295403508761) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (229515636011295403508761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (229515636011295403508761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 229515636011295403508761 - (4995367254433295860761 : Int) * 1) * (229515636011295403508761 : Int) = (224520268756862107648000 : Int) * 1 * 229515636011295403508761 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G013082F04LogY ^ 2)) = N3.frac (224520268756862107648000) (229515636011295403508761) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (70029303175190239033170469197067966837640492581716752326491398893267036484494417985463043067748105817426137508786313385021012290390458412234109392804459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (229515636011295403508761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (68505127768182627681392072416735576690745179063842203180209708920055157372524540751159421951791369938714561995328441659219696870257797048543647629312000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (224520268756862107648000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1098217214882661989932833573260686792924522991979901996122341657693848871608595217911095793704214044115787622359628092888372335541629779682709 : Int) * 229515636011295403508761 * (68505127768182627681392072416735576690745179063842203180209708920055157372524540751159421951791369938714561995328441659219696870257797048543647629312000 : Int) = (1098217214882661989932833573260686792924522991979901996122341657693848871608595217911095793704214044115787622359628092888372335541629779682709 : Int) * 70029303175190239033170469197067966837640492581716752326491398893267036484494417985463043067748105817426137508786313385021012290390458412234109392804459 * (224520268756862107648000 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G013082F04LogY) * q11EdgeS002G013082F04LogP6) / ((1 : Rat) - (q11EdgeS002G013082F04LogY ^ 2))) = N3.frac (1098217214882661989932833573260686792924522991979901996122341657693848871608595217911095793704214044115787622359628092888372335541629779682709) (68505127768182627681392072416735576690745179063842203180209708920055157372524540751159421951791369938714561995328441659219696870257797048543647629312000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (68505127768182627681392072416735576690745179063842203180209708920055157372524540751159421951791369938714561995328441659219696870257797048543647629312000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (34252563884091313840696036208367788345372589531921101590104854460027578686262270375579710975895684969357280997664220829609848435128898524271823814656000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (1098217214882661989932833573260686792924522991979901996122341657693848871608595217911095793704214044115787622359628092888372335541629779682709 : Int) * (34252563884091313840696036208367788345372589531921101590104854460027578686262270375579710975895684969357280997664220829609848435128898524271823814656000 : Int) = (1098217214882661989932833573260686792924522991979901996122341657693848871608595217911095793704214044115787622359628092888372335541629779682709 : Int) * 1 * 68505127768182627681392072416735576690745179063842203180209708920055157372524540751159421951791369938714561995328441659219696870257797048543647629312000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G013082F04LogY) * q11EdgeS002G013082F04LogP6) / ((1 : Rat) - (q11EdgeS002G013082F04LogY ^ 2)))) = N3.frac (1098217214882661989932833573260686792924522991979901996122341657693848871608595217911095793704214044115787622359628092888372335541629779682709) (34252563884091313840696036208367788345372589531921101590104854460027578686262270375579710975895684969357280997664220829609848435128898524271823814656000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (6 : Rat) = N3.frac (6) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (6 : Int)
  have hBridge61 : (q11EdgeS002G013082F04LogK : Rat) = (6 : Rat) := by simp only [q11EdgeS002G013082F04LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS002G013082F04LogK : Rat) = N3.frac (6) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (6 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G013082F04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((816799979501 : Int) * 274877906944 - (204199994875 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge71 : (q11EdgeS002G013082F04LogUp - q11EdgeS002G013082F04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (816799979500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (204199994875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 274877906944 * (816799979500 : Int) = (1 : Int) * 1099511627776 * (204199994875 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G013082F04LogUp - q11EdgeS002G013082F04LogDown) / q11EdgeS002G013082F04LogDown) = N3.frac (1) (816799979500) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (117470348386727634723883518941812622261726776404342415763877950117575444710408005116162081622003396420302728755502235079750152337315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (34252563884091313840696036208367788345372589531921101590104854460027578686262270375579710975895684969357280997664220829609848435128898524271823814656000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (2637447419075031165733594788044319702593689393957924822438073793422123558842194818919637745143967742640510636820145003879958329504925186368930433728512000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-34915376120011573846006808327028397944725586648051600695644236805810994318260806431312930576643049202198212972626676441481033027256 : Int) * 34252563884091313840696036208367788345372589531921101590104854460027578686262270375579710975895684969357280997664220829609848435128898524271823814656000 - (1098217214882661989932833573260686792924522991979901996122341657693848871608595217911095793704214044115787622359628092888372335541629779682709 : Int) * 117470348386727634723883518941812622261726776404342415763877950117575444710408005116162081622003396420302728755502235079750152337315) * (2637447419075031165733594788044319702593689393957924822438073793422123558842194818919637745143967742640510636820145003879958329504925186368930433728512000 : Int) = (-783920963105755113798149743889963574052343684442352868527713711247575152013718163864254793208049368844053599944947891292892314588909831460032892040957393 : Int) * 117470348386727634723883518941812622261726776404342415763877950117575444710408005116162081622003396420302728755502235079750152337315 * 34252563884091313840696036208367788345372589531921101590104854460027578686262270375579710975895684969357280997664220829609848435128898524271823814656000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G013082F04LogY * q11EdgeS002G013082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS002G013082F04LogY) * q11EdgeS002G013082F04LogP6) / ((1 : Rat) - (q11EdgeS002G013082F04LogY ^ 2))))) = N3.frac (-783920963105755113798149743889963574052343684442352868527713711247575152013718163864254793208049368844053599944947891292892314588909831460032892040957393) (2637447419075031165733594788044319702593689393957924822438073793422123558842194818919637745143967742640510636820145003879958329504925186368930433728512000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (6 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G013082F04LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (2637447419075031165733594788044319702593689393957924822438073793422123558842194818919637745143967742640510636820145003879958329504925186368930433728512000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (10061063457775234854635600235154417810797460151511859216453833745659345851296214366606284123016234369813959643631534591216882055301380868411752448000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-783920963105755113798149743889963574052343684442352868527713711247575152013718163864254793208049368844053599944947891292892314588909831460032892040957393 : Int) * 500000000000000000000 + (2079441541679835928251 : Int) * 2637447419075031165733594788044319702593689393957924822438073793422123558842194818919637745143967742640510636820145003879958329504925186368930433728512000) * (10061063457775234854635600235154417810797460151511859216453833745659345851296214366606284123016234369813959643631534591216882055301380868411752448000000000000000000000 : Int) = (38852365460723949885231749618139036466500221328480803902474076407939841850280188565440667761736508549737960248069094418673765472993499362311436347695676162543174701271 : Int) * 2637447419075031165733594788044319702593689393957924822438073793422123558842194818919637745143967742640510636820145003879958329504925186368930433728512000 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G013082F04LogY * q11EdgeS002G013082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS002G013082F04LogY) * q11EdgeS002G013082F04LogP6) / ((1 : Rat) - (q11EdgeS002G013082F04LogY ^ 2))))) + ((q11EdgeS002G013082F04LogK : Rat) * L2.lo)) = N3.frac (38852365460723949885231749618139036466500221328480803902474076407939841850280188565440667761736508549737960248069094418673765472993499362311436347695676162543174701271) (10061063457775234854635600235154417810797460151511859216453833745659345851296214366606284123016234369813959643631534591216882055301380868411752448000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (117470348386727634723883518941812622261726776404342415763877950117575444710408005116162081622003396420302728755502235079750152337315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (34252563884091313840696036208367788345372589531921101590104854460027578686262270375579710975895684969357280997664220829609848435128898524271823814656000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (2637447419075031165733594788044319702593689393957924822438073793422123558842194818919637745143967742640510636820145003879958329504925186368930433728512000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-34915376120011573846006808327028397944725586648051600695644236805810994318260806431312930576643049202198212972626676441481033027256 : Int) * 34252563884091313840696036208367788345372589531921101590104854460027578686262270375579710975895684969357280997664220829609848435128898524271823814656000 + (1098217214882661989932833573260686792924522991979901996122341657693848871608595217911095793704214044115787622359628092888372335541629779682709 : Int) * 117470348386727634723883518941812622261726776404342415763877950117575444710408005116162081622003396420302728755502235079750152337315) * (2637447419075031165733594788044319702593689393957924822438073793422123558842194818919637745143967742640510636820145003879958329504925186368930433728512000 : Int) = (-783920962936629662706219797440307203770197918331976327762808803844734536728865437636531129649740616613604637151116597449509588284100491786621905969820207 : Int) * 117470348386727634723883518941812622261726776404342415763877950117575444710408005116162081622003396420302728755502235079750152337315 * 34252563884091313840696036208367788345372589531921101590104854460027578686262270375579710975895684969357280997664220829609848435128898524271823814656000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G013082F04LogY * q11EdgeS002G013082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G013082F04LogY) * q11EdgeS002G013082F04LogP6) / ((1 : Rat) - (q11EdgeS002G013082F04LogY ^ 2))))) = N3.frac (-783920962936629662706219797440307203770197918331976327762808803844734536728865437636531129649740616613604637151116597449509588284100491786621905969820207) (2637447419075031165733594788044319702593689393957924822438073793422123558842194818919637745143967742640510636820145003879958329504925186368930433728512000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (2637447419075031165733594788044319702593689393957924822438073793422123558842194818919637745143967742640510636820145003879958329504925186368930433728512000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (816799979500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (2637447419075031165733594788044319702593689393957924822438073793422123558842194818919637745143967742640510636820145003879958329504925186368930433728512000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-783920962936629662706219797440307203770197918331976327762808803844734536728865437636531129649740616613604637151116597449509588284100491786621905969820207 : Int) * 816799979500 + (1 : Int) * 2637447419075031165733594788044319702593689393957924822438073793422123558842194818919637745143967742640510636820145003879958329504925186368930433728512000) * (2637447419075031165733594788044319702593689393957924822438073793422123558842194818919637745143967742640510636820145003879958329504925186368930433728512000 : Int) = (-783920962933400662356967179510076716064799635198701972197086210896948996543966199941530434783881308955353198932709405830793166653876934307327276302938671 : Int) * 2637447419075031165733594788044319702593689393957924822438073793422123558842194818919637745143967742640510636820145003879958329504925186368930433728512000 * 816799979500 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G013082F04LogY * q11EdgeS002G013082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G013082F04LogY) * q11EdgeS002G013082F04LogP6) / ((1 : Rat) - (q11EdgeS002G013082F04LogY ^ 2))))) + ((q11EdgeS002G013082F04LogUp - q11EdgeS002G013082F04LogDown) / q11EdgeS002G013082F04LogDown)) = N3.frac (-783920962933400662356967179510076716064799635198701972197086210896948996543966199941530434783881308955353198932709405830793166653876934307327276302938671) (2637447419075031165733594788044319702593689393957924822438073793422123558842194818919637745143967742640510636820145003879958329504925186368930433728512000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (6 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G013082F04LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (2637447419075031165733594788044319702593689393957924822438073793422123558842194818919637745143967742640510636820145003879958329504925186368930433728512000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (10061063457775234854635600235154417810797460151511859216453833745659345851296214366606284123016234369813959643631534591216882055301380868411752448000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-783920962933400662356967179510076716064799635198701972197086210896948996543966199941530434783881308955353198932709405830793166653876934307327276302938671 : Int) * 250000000000000000000 + (1039720770839917964127 : Int) * 2637447419075031165733594788044319702593689393957924822438073793422123558842194818919637745143967742640510636820145003879958329504925186368930433728512000) * (10061063457775234854635600235154417810797460151511859216453833745659345851296214366606284123016234369813959643631534591216882055301380868411752448000000000000000000000 : Int) = (38852365461381429939923091967742067796539991904850725832963386240376875329605980522087614095725542167910484614383418957545310165055700927771585600453886432922102247209 : Int) * 2637447419075031165733594788044319702593689393957924822438073793422123558842194818919637745143967742640510636820145003879958329504925186368930433728512000 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G013082F04LogY * q11EdgeS002G013082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G013082F04LogY) * q11EdgeS002G013082F04LogP6) / ((1 : Rat) - (q11EdgeS002G013082F04LogY ^ 2))))) + ((q11EdgeS002G013082F04LogUp - q11EdgeS002G013082F04LogDown) / q11EdgeS002G013082F04LogDown)) + ((q11EdgeS002G013082F04LogK : Rat) * L2.hi)) = N3.frac (38852365461381429939923091967742067796539991904850725832963386240376875329605980522087614095725542167910484614383418957545310165055700927771585600453886432922102247209) (10061063457775234854635600235154417810797460151511859216453833745659345851296214366606284123016234369813959643631534591216882055301380868411752448000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (10061063457775234854635600235154417810797460151511859216453833745659345851296214366606284123016234369813959643631534591216882055301380868411752448000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (4245935608094 : Int) * 10061063457775234854635600235154417810797460151511859216453833745659345851296214366606284123016234369813959643631534591216882055301380868411752448000000000000000000000 ≤ (38852365460723949885231749618139036466500221328480803902474076407939841850280188565440667761736508549737960248069094418673765472993499362311436347695676162543174701271 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7416238808538426405456017691023439261962552311897949782442163387929766475258884514642463499268113479795406161380505403603937363713438240412090042807175673219746103296 rfl
  have hInt115 : (38852365460723949885231749618139036466500221328480803902474076407939841850280188565440667761736508549737960248069094418673765472993499362311436347695676162543174701271 : Int) * 1099511627776 < ((4245935608094 : Int)+1) * 10061063457775234854635600235154417810797460151511859216453833745659345851296214366606284123016234369813959643631534591216882055301380868411752448000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2644824649236808449179582544130978548834907839613909434011670357729579376037329851963820623748120890018553482251029187612944691587942627999662405192824326780253896703 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G013082F04LogY * q11EdgeS002G013082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS002G013082F04LogY) * q11EdgeS002G013082F04LogP6) / ((1 : Rat) - (q11EdgeS002G013082F04LogY ^ 2))))) + ((q11EdgeS002G013082F04LogK : Rat) * L2.lo))) = N3.frac (4245935608094) 1099511627776 := root129_rdn_cert (4245935608094 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (10061063457775234854635600235154417810797460151511859216453833745659345851296214366606284123016234369813959643631534591216882055301380868411752448000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((4245935608167 : Int)-1) * 10061063457775234854635600235154417810797460151511859216453833745659345851296214366606284123016234369813959643631534591216882055301380868411752448000000000000000000000 < (38852365461381429939923091967742067796539991904850725832963386240376875329605980522087614095725542167910484614383418957545310165055700927771585600453886432922102247209 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5926635012652848938206245875859790126628004321385464227410619578567222455143436742988115492158359258476187220502705372832338863318139074855745919622878036675142877183 rfl
  have hInt119 : (38852365461381429939923091967742067796539991904850725832963386240376875329605980522087614095725542167910484614383418957545310165055700927771585600453886432922102247209 : Int) * 1099511627776 ≤ (4245935608167 : Int) * 10061063457775234854635600235154417810797460151511859216453833745659345851296214366606284123016234369813959643631534591216882055301380868411752448000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4134428445122385916429354359294627684169455830126394989043214167092123396152777623618168630857875111337772423128829218384543191983241793556006528377121963324857122816 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G013082F04LogY * q11EdgeS002G013082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G013082F04LogY) * q11EdgeS002G013082F04LogP6) / ((1 : Rat) - (q11EdgeS002G013082F04LogY ^ 2))))) + ((q11EdgeS002G013082F04LogUp - q11EdgeS002G013082F04LogDown) / q11EdgeS002G013082F04LogDown)) + ((q11EdgeS002G013082F04LogK : Rat) * L2.hi))) = N3.frac (4245935608167) 1099511627776 := root129_rup_cert (4245935608167 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G013082F04LogPositive.lo = N3.frac (2122967804047) (549755813888) := rfl
  have hBridge122 : q11EdgeS002G013082F04LogPositive.hi = N3.frac (4245935608167) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (4245935608094 : Int) * 549755813888 = (2122967804047 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G013082F04LogY * q11EdgeS002G013082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS002G013082F04LogY) * q11EdgeS002G013082F04LogP6) / ((1 : Rat) - (q11EdgeS002G013082F04LogY ^ 2))))) + ((q11EdgeS002G013082F04LogK : Rat) * L2.lo))) = q11EdgeS002G013082F04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (4245935608167 : Int) * 1099511627776 = (4245935608167 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G013082F04LogY * q11EdgeS002G013082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G013082F04LogY) * q11EdgeS002G013082F04LogP6) / ((1 : Rat) - (q11EdgeS002G013082F04LogY ^ 2))))) + ((q11EdgeS002G013082F04LogUp - q11EdgeS002G013082F04LogDown) / q11EdgeS002G013082F04LogDown)) + ((q11EdgeS002G013082F04LogK : Rat) * L2.hi))) = q11EdgeS002G013082F04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G013082F04LogValue : QI := ⟨((2122967804047 : Rat) / 549755813888), ((4245935608167 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G013082F04LogValue_exact : logI q11EdgeS002G013082F04LogArgument = q11EdgeS002G013082F04LogValue := by
  refine q11LogI082_exact q11EdgeS002G013082F04LogArgument q11EdgeS002G013082F04LogK q11EdgeS002G013082F04LogPositive q11EdgeS002G013082F04LogValue q11EdgeS002G013082F04LogK_exact q11EdgeS002G013082F04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G013082F04LogArgument = N3.frac (293188394318430786584227695565124580460601) (6166672853910678022690587926040025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6166672853910678022690587926040025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6166672853910678022690587926040024999999 rfl
  have hInt7 : (0 : Int) * 6166672853910678022690587926040025000000 < (293188394318430786584227695565124580460601 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 293188394318430786584227695565124580460600 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G013082F04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G013082F04LogPositive.lo = N3.frac (2122967804047) (549755813888) := rfl
  have hBridge10 : q11EdgeS002G013082F04LogPositive.hi = N3.frac (4245935608167) (1099511627776) := rfl
  have hBridge11 : q11EdgeS002G013082F04LogValue.lo = N3.frac (2122967804047) (549755813888) := rfl
  have hBridge12 : q11EdgeS002G013082F04LogValue.hi = N3.frac (4245935608167) (1099511627776) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2122967804047 : Int) * 549755813888 = (2122967804047 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS002G013082F04LogPositive.lo = q11EdgeS002G013082F04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4245935608167 : Int) * 1099511627776 = (4245935608167 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS002G013082F04LogPositive.hi = q11EdgeS002G013082F04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G013082F04AtanMagnitude : Rat := ((541316191427669220949 : Rat) / 12852051068750000000)
def q11EdgeS002G013082F04AtanReduced : Rat := ((12852051068750000000 : Rat) / 541316191427669220949)
def q11EdgeS002G013082F04AtanRatio : Rat := ((12852051068750000000 : Rat) / 541316191427669220949)
def q11EdgeS002G013082F04AtanDown : Rat := ((1631553311 : Rat) / 68719476736)
def q11EdgeS002G013082F04AtanUp : Rat := ((26104852977 : Rat) / 1099511627776)
def q11EdgeS002G013082F04AtanIndex : Nat := 0
theorem q11EdgeS002G013082F04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G013082F04AtanArgument = q11EdgeS002G013082F04AtanMagnitude := by
  have hBridge1 : q11EdgeS002G013082F04AtanArgument = N3.frac (541316191427669220949) (12852051068750000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (12852051068750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12852051068749999999 rfl
  have hInt5 : (0 : Int) * 12852051068750000000 ≤ (541316191427669220949 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 541316191427669220949 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G013082F04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G013082F04AtanMagnitude = N3.frac (541316191427669220949) (12852051068750000000) := rfl
  have hInt8 : (12852051068750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (12852051068750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (541316191427669220949 : Int) * 12852051068750000000 = (541316191427669220949 : Int) * 12852051068750000000 := rfl
  have hBridge11 : q11EdgeS002G013082F04AtanArgument = q11EdgeS002G013082F04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G013082F04AtanReduced_exact : q11AtanPArg082 q11EdgeS002G013082F04AtanMagnitude = q11EdgeS002G013082F04AtanReduced := by
  have hBridge1 : q11EdgeS002G013082F04AtanMagnitude = N3.frac (541316191427669220949) (12852051068750000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (12852051068750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12852051068749999999 rfl
  have hInt5 : (1 : Int) * 12852051068750000000 < (541316191427669220949 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 528464140358919220948 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G013082F04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (12852051068750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (541316191427669220949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (541316191427669220949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 12852051068750000000 * (541316191427669220949 : Int) = (12852051068750000000 : Int) * 1 * (541316191427669220949 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G013082F04AtanMagnitude) = N3.frac (12852051068750000000) (541316191427669220949) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G013082F04AtanReduced = N3.frac (12852051068750000000) (541316191427669220949) := rfl
  have hInt14 : (541316191427669220949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (541316191427669220949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (12852051068750000000 : Int) * 541316191427669220949 = (12852051068750000000 : Int) * 541316191427669220949 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G013082F04AtanMagnitude) = q11EdgeS002G013082F04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G013082F04AtanIndex_exact : atIdx q11EdgeS002G013082F04AtanReduced = q11EdgeS002G013082F04AtanIndex := by
  have hBridge1 : q11EdgeS002G013082F04AtanReduced = N3.frac (12852051068750000000) (541316191427669220949) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (541316191427669220949 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 541316191427669220948 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (12852051068750000000 : Int) * 8 < (1 : Int) * 541316191427669220949 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 438499782877669220948 rfl
  have hBridge13 : q11EdgeS002G013082F04AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G013082F04AtanIndex]
theorem q11EdgeS002G013082F04AtanRatio_exact : (q11EdgeS002G013082F04AtanReduced - (q11EdgeS002G013082F04AtanIndex : Rat) / 4) / (1 + q11EdgeS002G013082F04AtanReduced * ((q11EdgeS002G013082F04AtanIndex : Rat) / 4)) = q11EdgeS002G013082F04AtanRatio := by
  have hBridge1 : q11EdgeS002G013082F04AtanReduced = N3.frac (12852051068750000000) (541316191427669220949) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G013082F04AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G013082F04AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G013082F04AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G013082F04AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (541316191427669220949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (541316191427669220949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((12852051068750000000 : Int) * 1 - (0 : Int) * 541316191427669220949) * (541316191427669220949 : Int) = (12852051068750000000 : Int) * 541316191427669220949 * 1 := rfl
  have hBridge16 : (q11EdgeS002G013082F04AtanReduced - ((q11EdgeS002G013082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (12852051068750000000) (541316191427669220949) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (541316191427669220949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (12852051068750000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 541316191427669220949 * 1 := rfl
  have hBridge22 : (q11EdgeS002G013082F04AtanReduced * ((q11EdgeS002G013082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G013082F04AtanReduced * ((q11EdgeS002G013082F04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (541316191427669220949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (541316191427669220949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (12852051068750000000 : Int) * 1 * (541316191427669220949 : Int) = (12852051068750000000 : Int) * 541316191427669220949 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G013082F04AtanReduced - ((q11EdgeS002G013082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G013082F04AtanReduced * ((q11EdgeS002G013082F04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (12852051068750000000) (541316191427669220949) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G013082F04AtanRatio = N3.frac (12852051068750000000) (541316191427669220949) := rfl
  have hInt35 : (541316191427669220949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (541316191427669220949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (12852051068750000000 : Int) * 541316191427669220949 = (12852051068750000000 : Int) * 541316191427669220949 := rfl
  have hBridge38 : ((q11EdgeS002G013082F04AtanReduced - ((q11EdgeS002G013082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G013082F04AtanReduced * ((q11EdgeS002G013082F04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G013082F04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G013082F04AtanDown_exact : rdn q11EdgeS002G013082F04AtanRatio = q11EdgeS002G013082F04AtanDown := by
  have hBridge1 : q11EdgeS002G013082F04AtanRatio = N3.frac (12852051068750000000) (541316191427669220949) := rfl
  have hInt2 : 0 < (541316191427669220949 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (26104852976 : Int) * 541316191427669220949 ≤ (12852051068750000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 114016434365895805776 rfl
  have hInt4 : (12852051068750000000 : Int) * 1099511627776 < ((26104852976 : Int)+1) * 541316191427669220949 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 427299757061773415172 rfl
  have hBridge5 : (rdn q11EdgeS002G013082F04AtanRatio) = N3.frac (26104852976) 1099511627776 := root129_rdn_cert (26104852976 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G013082F04AtanDown = N3.frac (1631553311) (68719476736) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (26104852976 : Int) * 68719476736 = (1631553311 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G013082F04AtanRatio) = q11EdgeS002G013082F04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G013082F04AtanUp_exact : rup q11EdgeS002G013082F04AtanRatio = q11EdgeS002G013082F04AtanUp := by
  have hBridge1 : q11EdgeS002G013082F04AtanRatio = N3.frac (12852051068750000000) (541316191427669220949) := rfl
  have hInt2 : 0 < (541316191427669220949 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((26104852977 : Int)-1) * 541316191427669220949 < (12852051068750000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 114016434365895805775 rfl
  have hInt4 : (12852051068750000000 : Int) * 1099511627776 ≤ (26104852977 : Int) * 541316191427669220949 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 427299757061773415173 rfl
  have hBridge5 : (rup q11EdgeS002G013082F04AtanRatio) = N3.frac (26104852977) 1099511627776 := root129_rup_cert (26104852977 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G013082F04AtanUp = N3.frac (26104852977) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (26104852977 : Int) * 1099511627776 = (26104852977 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G013082F04AtanRatio) = q11EdgeS002G013082F04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G013082F04AtanH0 : Rat := ((8136171510669497284828891060167193900466798843218751297864292381535636283164472432193126622918452942728835755653 : Rat) / (3465 * 2 ^ 360))
def q11EdgeS002G013082F04AtanH1 : Rat := ((574214142172392331487970581225558508784515368578521091801960057171494126250068474813132347 : Rat) / (3465 * 2 ^ 288))
def q11EdgeS002G013082F04AtanH2 : Rat := ((72952045907719940723861256846289014125899617957930076676041995584773 : Rat) / (3465 * 2 ^ 216))
def q11EdgeS002G013082F04AtanH3 : Rat := ((2206806271017127692264650466064201658705798335 : Rat) / (693 * 2 ^ 144))
def q11EdgeS002G013082F04AtanH4 : Rat := ((51922073615706381786167 : Rat) / (99 * 2 ^ 72))
def q11EdgeS002G013082F04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G013082F04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G013082F04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G013082F04AtanP1 : Rat := ((2661966206635062721 : Rat) / (1 * 2 ^ 72))
def q11EdgeS002G013082F04AtanP2 : Rat := ((7086064085267065440388117711603923841 : Rat) / (1 * 2 ^ 144))
def q11EdgeS002G013082F04AtanP3 : Rat := ((18862863133031325826273755462497640651739198394742231361 : Rat) / (1 * 2 ^ 216))
def q11EdgeS002G013082F04AtanP4 : Rat := ((50212304220511772876029222703347604204563926380706976678939219907728193281 : Rat) / (1 * 2 ^ 288))
def q11EdgeS002G013082F04AtanP5 : Rat := ((133663456992281473967095208799944399309115588327095270013541769835785573135677497239445777601 : Rat) / (1 * 2 ^ 360))
def q11EdgeS002G013082F04AtanP6 : Rat := ((355807605575472365236060950665399953406391278748493148545014313873320908348584659814150803718606175861251912321 : Rat) / (1 * 2 ^ 432))
theorem q11EdgeS002G013082F04AtanH6_exact : hsum (-q11EdgeS002G013082F04AtanDown ^ 2) 6 0 = q11EdgeS002G013082F04AtanH6 := by
  have hBridge1 : q11EdgeS002G013082F04AtanDown = N3.frac (1631553311) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1631553311 : Int) * (1631553311 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (2661966206635062721 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS002G013082F04AtanDown * q11EdgeS002G013082F04AtanDown) = N3.frac (2661966206635062721) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G013082F04AtanDown ^ 2) = (q11EdgeS002G013082F04AtanDown * q11EdgeS002G013082F04AtanDown) := pow_two q11EdgeS002G013082F04AtanDown
  have hBridge8 : (q11EdgeS002G013082F04AtanDown ^ 2) = N3.frac (2661966206635062721) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G013082F04AtanDown ^ 2)) = N3.frac (-2661966206635062721) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2661966206635062721) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G013082F04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G013082F04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G013082F04AtanH5_exact : hsum (-q11EdgeS002G013082F04AtanDown ^ 2) 5 1 = q11EdgeS002G013082F04AtanH5 := by
  have hBridge1 : q11EdgeS002G013082F04AtanDown = N3.frac (1631553311) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1631553311 : Int) * (1631553311 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (2661966206635062721 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS002G013082F04AtanDown * q11EdgeS002G013082F04AtanDown) = N3.frac (2661966206635062721) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G013082F04AtanDown ^ 2) = (q11EdgeS002G013082F04AtanDown * q11EdgeS002G013082F04AtanDown) := pow_two q11EdgeS002G013082F04AtanDown
  have hBridge8 : (q11EdgeS002G013082F04AtanDown ^ 2) = N3.frac (2661966206635062721) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G013082F04AtanDown ^ 2)) = N3.frac (-2661966206635062721) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2661966206635062721) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G013082F04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G013082F04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-2661966206635062721 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G013082F04AtanDown ^ 2)) * q11EdgeS002G013082F04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G013082F04AtanDown ^ 2)) * q11EdgeS002G013082F04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G013082F04AtanDown ^ 2)) * q11EdgeS002G013082F04AtanH6)) = q11EdgeS002G013082F04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G013082F04AtanDown ^ 2) 5 0 q11EdgeS002G013082F04AtanH6 q11EdgeS002G013082F04AtanH5 q11EdgeS002G013082F04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_529c4f45fa246f3e : q11EdgeS002G013082F04AtanH4 = N3.frac (51922073615706381786167) (((99 * 2 ^ 72 : Nat) : Int)) := by simp only [q11EdgeS002G013082F04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G013082F04AtanH4_exact : hsum (-q11EdgeS002G013082F04AtanDown ^ 2) 4 2 = q11EdgeS002G013082F04AtanH4 := by
  have hBridge1 : q11EdgeS002G013082F04AtanDown = N3.frac (1631553311) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1631553311 : Int) * (1631553311 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (2661966206635062721 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS002G013082F04AtanDown * q11EdgeS002G013082F04AtanDown) = N3.frac (2661966206635062721) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G013082F04AtanDown ^ 2) = (q11EdgeS002G013082F04AtanDown * q11EdgeS002G013082F04AtanDown) := pow_two q11EdgeS002G013082F04AtanDown
  have hBridge8 : (q11EdgeS002G013082F04AtanDown ^ 2) = N3.frac (2661966206635062721) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G013082F04AtanDown ^ 2)) = N3.frac (-2661966206635062721) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2661966206635062721) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G013082F04AtanH4 = N3.frac (51922073615706381786167) (((99 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_529c4f45fa246f3e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G013082F04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-2661966206635062721 : Int) * (1 : Int) * (((11 * 2 ^ 72 : Nat) : Int) : Int) = (-2661966206635062721 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G013082F04AtanDown ^ 2)) * q11EdgeS002G013082F04AtanH5) = N3.frac (-2661966206635062721) (((11 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 72 : Nat) : Int) + (-2661966206635062721 : Int) * 9) * (((99 * 2 ^ 72 : Nat) : Int) : Int) = (51922073615706381786167 : Int) * 9 * ((11 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G013082F04AtanDown ^ 2)) * q11EdgeS002G013082F04AtanH5)) = N3.frac (51922073615706381786167) (((99 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (51922073615706381786167 : Int) * ((99 * 2 ^ 72 : Nat) : Int) = (51922073615706381786167 : Int) * ((99 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G013082F04AtanDown ^ 2)) * q11EdgeS002G013082F04AtanH5)) = q11EdgeS002G013082F04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G013082F04AtanDown ^ 2) 4 1 q11EdgeS002G013082F04AtanH5 q11EdgeS002G013082F04AtanH4 q11EdgeS002G013082F04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_25e7b8ebb64dbfc5 : q11EdgeS002G013082F04AtanH3 = N3.frac (2206806271017127692264650466064201658705798335) (((693 * 2 ^ 144 : Nat) : Int)) := by simp only [q11EdgeS002G013082F04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G013082F04AtanH3_exact : hsum (-q11EdgeS002G013082F04AtanDown ^ 2) 3 3 = q11EdgeS002G013082F04AtanH3 := by
  have hBridge1 : q11EdgeS002G013082F04AtanDown = N3.frac (1631553311) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1631553311 : Int) * (1631553311 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (2661966206635062721 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS002G013082F04AtanDown * q11EdgeS002G013082F04AtanDown) = N3.frac (2661966206635062721) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G013082F04AtanDown ^ 2) = (q11EdgeS002G013082F04AtanDown * q11EdgeS002G013082F04AtanDown) := pow_two q11EdgeS002G013082F04AtanDown
  have hBridge8 : (q11EdgeS002G013082F04AtanDown ^ 2) = N3.frac (2661966206635062721) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G013082F04AtanDown ^ 2)) = N3.frac (-2661966206635062721) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2661966206635062721) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G013082F04AtanH3 = N3.frac (2206806271017127692264650466064201658705798335) (((693 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_25e7b8ebb64dbfc5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G013082F04AtanH4 = N3.frac (51922073615706381786167) (((99 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_529c4f45fa246f3e
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-2661966206635062721 : Int) * (51922073615706381786167 : Int) * (((99 * 2 ^ 144 : Nat) : Int) : Int) = (-138214805343428392483663275426590055180407 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((99 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G013082F04AtanDown ^ 2)) * q11EdgeS002G013082F04AtanH4) = N3.frac (-138214805343428392483663275426590055180407) (((99 * 2 ^ 144 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 144 : Nat) : Int) + (-138214805343428392483663275426590055180407 : Int) * 7) * (((693 * 2 ^ 144 : Nat) : Int) : Int) = (2206806271017127692264650466064201658705798335 : Int) * 7 * ((99 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G013082F04AtanDown ^ 2)) * q11EdgeS002G013082F04AtanH4)) = N3.frac (2206806271017127692264650466064201658705798335) (((693 * 2 ^ 144 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (2206806271017127692264650466064201658705798335 : Int) * ((693 * 2 ^ 144 : Nat) : Int) = (2206806271017127692264650466064201658705798335 : Int) * ((693 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G013082F04AtanDown ^ 2)) * q11EdgeS002G013082F04AtanH4)) = q11EdgeS002G013082F04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G013082F04AtanDown ^ 2) 3 2 q11EdgeS002G013082F04AtanH4 q11EdgeS002G013082F04AtanH3 q11EdgeS002G013082F04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_6a638143068eac94 : q11EdgeS002G013082F04AtanH2 = N3.frac (72952045907719940723861256846289014125899617957930076676041995584773) (((3465 * 2 ^ 216 : Nat) : Int)) := by simp only [q11EdgeS002G013082F04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G013082F04AtanH2_exact : hsum (-q11EdgeS002G013082F04AtanDown ^ 2) 2 4 = q11EdgeS002G013082F04AtanH2 := by
  have hBridge1 : q11EdgeS002G013082F04AtanDown = N3.frac (1631553311) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1631553311 : Int) * (1631553311 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (2661966206635062721 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS002G013082F04AtanDown * q11EdgeS002G013082F04AtanDown) = N3.frac (2661966206635062721) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G013082F04AtanDown ^ 2) = (q11EdgeS002G013082F04AtanDown * q11EdgeS002G013082F04AtanDown) := pow_two q11EdgeS002G013082F04AtanDown
  have hBridge8 : (q11EdgeS002G013082F04AtanDown ^ 2) = N3.frac (2661966206635062721) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G013082F04AtanDown ^ 2)) = N3.frac (-2661966206635062721) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2661966206635062721) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G013082F04AtanH2 = N3.frac (72952045907719940723861256846289014125899617957930076676041995584773) (((3465 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_6a638143068eac94
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G013082F04AtanH3 = N3.frac (2206806271017127692264650466064201658705798335) (((693 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_25e7b8ebb64dbfc5
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-2661966206635062721 : Int) * (2206806271017127692264650466064201658705798335 : Int) * (((693 * 2 ^ 216 : Nat) : Int) : Int) = (-5874443718037931559187267698919094218936630930091484639102369535 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((693 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G013082F04AtanDown ^ 2)) * q11EdgeS002G013082F04AtanH3) = N3.frac (-5874443718037931559187267698919094218936630930091484639102369535) (((693 * 2 ^ 216 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 216 : Nat) : Int) + (-5874443718037931559187267698919094218936630930091484639102369535 : Int) * 5) * (((3465 * 2 ^ 216 : Nat) : Int) : Int) = (72952045907719940723861256846289014125899617957930076676041995584773 : Int) * 5 * ((693 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G013082F04AtanDown ^ 2)) * q11EdgeS002G013082F04AtanH3)) = N3.frac (72952045907719940723861256846289014125899617957930076676041995584773) (((3465 * 2 ^ 216 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (72952045907719940723861256846289014125899617957930076676041995584773 : Int) * ((3465 * 2 ^ 216 : Nat) : Int) = (72952045907719940723861256846289014125899617957930076676041995584773 : Int) * ((3465 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G013082F04AtanDown ^ 2)) * q11EdgeS002G013082F04AtanH3)) = q11EdgeS002G013082F04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G013082F04AtanDown ^ 2) 2 3 q11EdgeS002G013082F04AtanH3 q11EdgeS002G013082F04AtanH2 q11EdgeS002G013082F04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_1b867f6de0111d96 : q11EdgeS002G013082F04AtanH1 = N3.frac (574214142172392331487970581225558508784515368578521091801960057171494126250068474813132347) (((3465 * 2 ^ 288 : Nat) : Int)) := by simp only [q11EdgeS002G013082F04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G013082F04AtanH1_exact : hsum (-q11EdgeS002G013082F04AtanDown ^ 2) 1 5 = q11EdgeS002G013082F04AtanH1 := by
  have hBridge1 : q11EdgeS002G013082F04AtanDown = N3.frac (1631553311) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1631553311 : Int) * (1631553311 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (2661966206635062721 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS002G013082F04AtanDown * q11EdgeS002G013082F04AtanDown) = N3.frac (2661966206635062721) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G013082F04AtanDown ^ 2) = (q11EdgeS002G013082F04AtanDown * q11EdgeS002G013082F04AtanDown) := pow_two q11EdgeS002G013082F04AtanDown
  have hBridge8 : (q11EdgeS002G013082F04AtanDown ^ 2) = N3.frac (2661966206635062721) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G013082F04AtanDown ^ 2)) = N3.frac (-2661966206635062721) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2661966206635062721) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G013082F04AtanH1 = N3.frac (574214142172392331487970581225558508784515368578521091801960057171494126250068474813132347) (((3465 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_1b867f6de0111d96
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G013082F04AtanH2 = N3.frac (72952045907719940723861256846289014125899617957930076676041995584773) (((3465 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_6a638143068eac94
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-2661966206635062721 : Int) * (72952045907719940723861256846289014125899617957930076676041995584773 : Int) * (((3465 * 2 ^ 288 : Nat) : Int) : Int) = (-194195880911240201495915384019561531511485592415521841775836140105092799407573927547333 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((3465 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G013082F04AtanDown ^ 2)) * q11EdgeS002G013082F04AtanH2) = N3.frac (-194195880911240201495915384019561531511485592415521841775836140105092799407573927547333) (((3465 * 2 ^ 288 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 288 : Nat) : Int) + (-194195880911240201495915384019561531511485592415521841775836140105092799407573927547333 : Int) * 3) * (((3465 * 2 ^ 288 : Nat) : Int) : Int) = (574214142172392331487970581225558508784515368578521091801960057171494126250068474813132347 : Int) * 3 * ((3465 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G013082F04AtanDown ^ 2)) * q11EdgeS002G013082F04AtanH2)) = N3.frac (574214142172392331487970581225558508784515368578521091801960057171494126250068474813132347) (((3465 * 2 ^ 288 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (574214142172392331487970581225558508784515368578521091801960057171494126250068474813132347 : Int) * ((3465 * 2 ^ 288 : Nat) : Int) = (574214142172392331487970581225558508784515368578521091801960057171494126250068474813132347 : Int) * ((3465 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G013082F04AtanDown ^ 2)) * q11EdgeS002G013082F04AtanH2)) = q11EdgeS002G013082F04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G013082F04AtanDown ^ 2) 1 4 q11EdgeS002G013082F04AtanH2 q11EdgeS002G013082F04AtanH1 q11EdgeS002G013082F04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_d3eba387ba852b78 : q11EdgeS002G013082F04AtanH0 = N3.frac (8136171510669497284828891060167193900466798843218751297864292381535636283164472432193126622918452942728835755653) (((3465 * 2 ^ 360 : Nat) : Int)) := by simp only [q11EdgeS002G013082F04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G013082F04AtanH0_exact : hsum (-q11EdgeS002G013082F04AtanDown ^ 2) 0 6 = q11EdgeS002G013082F04AtanH0 := by
  have hBridge1 : q11EdgeS002G013082F04AtanDown = N3.frac (1631553311) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1631553311 : Int) * (1631553311 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (2661966206635062721 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS002G013082F04AtanDown * q11EdgeS002G013082F04AtanDown) = N3.frac (2661966206635062721) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G013082F04AtanDown ^ 2) = (q11EdgeS002G013082F04AtanDown * q11EdgeS002G013082F04AtanDown) := pow_two q11EdgeS002G013082F04AtanDown
  have hBridge8 : (q11EdgeS002G013082F04AtanDown ^ 2) = N3.frac (2661966206635062721) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G013082F04AtanDown ^ 2)) = N3.frac (-2661966206635062721) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2661966206635062721) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G013082F04AtanH0 = N3.frac (8136171510669497284828891060167193900466798843218751297864292381535636283164472432193126622918452942728835755653) (((3465 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_d3eba387ba852b78
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G013082F04AtanH1 = N3.frac (574214142172392331487970581225558508784515368578521091801960057171494126250068474813132347) (((3465 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_1b867f6de0111d96
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-2661966206635062721 : Int) * (574214142172392331487970581225558508784515368578521091801960057171494126250068474813132347 : Int) * (((3465 * 2 ^ 360 : Nat) : Int) : Int) = (-1528538641834849808159207707858899389941188748577054136470834823467988857645824408590406484770613276818936187 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((3465 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G013082F04AtanDown ^ 2)) * q11EdgeS002G013082F04AtanH1) = N3.frac (-1528538641834849808159207707858899389941188748577054136470834823467988857645824408590406484770613276818936187) (((3465 * 2 ^ 360 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 360 : Nat) : Int) + (-1528538641834849808159207707858899389941188748577054136470834823467988857645824408590406484770613276818936187 : Int) * 1) * (((3465 * 2 ^ 360 : Nat) : Int) : Int) = (8136171510669497284828891060167193900466798843218751297864292381535636283164472432193126622918452942728835755653 : Int) * 1 * ((3465 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G013082F04AtanDown ^ 2)) * q11EdgeS002G013082F04AtanH1)) = N3.frac (8136171510669497284828891060167193900466798843218751297864292381535636283164472432193126622918452942728835755653) (((3465 * 2 ^ 360 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8136171510669497284828891060167193900466798843218751297864292381535636283164472432193126622918452942728835755653 : Int) * ((3465 * 2 ^ 360 : Nat) : Int) = (8136171510669497284828891060167193900466798843218751297864292381535636283164472432193126622918452942728835755653 : Int) * ((3465 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G013082F04AtanDown ^ 2)) * q11EdgeS002G013082F04AtanH1)) = q11EdgeS002G013082F04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G013082F04AtanDown ^ 2) 0 5 q11EdgeS002G013082F04AtanH1 q11EdgeS002G013082F04AtanH0 q11EdgeS002G013082F04AtanH1_exact hBridge33
theorem q11EdgeS002G013082F04AtanP0_exact : (q11EdgeS002G013082F04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G013082F04AtanP0 := by
  have hBridge1 : q11EdgeS002G013082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G013082F04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_78ad2c789e72a894 : q11EdgeS002G013082F04AtanP1 = N3.frac (2661966206635062721) (((1 * 2 ^ 72 : Nat) : Int)) := by simp only [q11EdgeS002G013082F04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G013082F04AtanP1_exact : (q11EdgeS002G013082F04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G013082F04AtanP1 := by
  have hBridge1 : q11EdgeS002G013082F04AtanP1 = N3.frac (2661966206635062721) (((1 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_78ad2c789e72a894
  have hBridge2 : q11EdgeS002G013082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G013082F04AtanDown = N3.frac (1631553311) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1631553311 : Int) * (1631553311 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (2661966206635062721 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS002G013082F04AtanDown * q11EdgeS002G013082F04AtanDown) = N3.frac (2661966206635062721) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G013082F04AtanDown ^ 2) = (q11EdgeS002G013082F04AtanDown * q11EdgeS002G013082F04AtanDown) := pow_two q11EdgeS002G013082F04AtanDown
  have hBridge10 : (q11EdgeS002G013082F04AtanDown ^ 2) = N3.frac (2661966206635062721) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (2661966206635062721 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (2661966206635062721 : Int) * 1 * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G013082F04AtanP0 * (q11EdgeS002G013082F04AtanDown ^ 2)) = N3.frac (2661966206635062721) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2661966206635062721 : Int) * ((1 * 2 ^ 72 : Nat) : Int) = (2661966206635062721 : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G013082F04AtanP0 * (q11EdgeS002G013082F04AtanDown ^ 2)) = q11EdgeS002G013082F04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G013082F04AtanDown ^ 2) 0 q11EdgeS002G013082F04AtanP0 q11EdgeS002G013082F04AtanP1 q11EdgeS002G013082F04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_939655e2443ab105 : q11EdgeS002G013082F04AtanP2 = N3.frac (7086064085267065440388117711603923841) (((1 * 2 ^ 144 : Nat) : Int)) := by simp only [q11EdgeS002G013082F04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G013082F04AtanP2_exact : (q11EdgeS002G013082F04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G013082F04AtanP2 := by
  have hBridge1 : q11EdgeS002G013082F04AtanP2 = N3.frac (7086064085267065440388117711603923841) (((1 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_939655e2443ab105
  have hBridge2 : q11EdgeS002G013082F04AtanP1 = N3.frac (2661966206635062721) (((1 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_78ad2c789e72a894
  have hBridge3 : q11EdgeS002G013082F04AtanDown = N3.frac (1631553311) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1631553311 : Int) * (1631553311 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (2661966206635062721 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS002G013082F04AtanDown * q11EdgeS002G013082F04AtanDown) = N3.frac (2661966206635062721) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G013082F04AtanDown ^ 2) = (q11EdgeS002G013082F04AtanDown * q11EdgeS002G013082F04AtanDown) := pow_two q11EdgeS002G013082F04AtanDown
  have hBridge10 : (q11EdgeS002G013082F04AtanDown ^ 2) = N3.frac (2661966206635062721) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2661966206635062721 : Int) * (2661966206635062721 : Int) * (((1 * 2 ^ 144 : Nat) : Int) : Int) = (7086064085267065440388117711603923841 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G013082F04AtanP1 * (q11EdgeS002G013082F04AtanDown ^ 2)) = N3.frac (7086064085267065440388117711603923841) (((1 * 2 ^ 144 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7086064085267065440388117711603923841 : Int) * ((1 * 2 ^ 144 : Nat) : Int) = (7086064085267065440388117711603923841 : Int) * ((1 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G013082F04AtanP1 * (q11EdgeS002G013082F04AtanDown ^ 2)) = q11EdgeS002G013082F04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G013082F04AtanDown ^ 2) 1 q11EdgeS002G013082F04AtanP1 q11EdgeS002G013082F04AtanP2 q11EdgeS002G013082F04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_b53278e71407c117 : q11EdgeS002G013082F04AtanP3 = N3.frac (18862863133031325826273755462497640651739198394742231361) (((1 * 2 ^ 216 : Nat) : Int)) := by simp only [q11EdgeS002G013082F04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G013082F04AtanP3_exact : (q11EdgeS002G013082F04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G013082F04AtanP3 := by
  have hBridge1 : q11EdgeS002G013082F04AtanP3 = N3.frac (18862863133031325826273755462497640651739198394742231361) (((1 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_b53278e71407c117
  have hBridge2 : q11EdgeS002G013082F04AtanP2 = N3.frac (7086064085267065440388117711603923841) (((1 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_939655e2443ab105
  have hBridge3 : q11EdgeS002G013082F04AtanDown = N3.frac (1631553311) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1631553311 : Int) * (1631553311 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (2661966206635062721 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS002G013082F04AtanDown * q11EdgeS002G013082F04AtanDown) = N3.frac (2661966206635062721) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G013082F04AtanDown ^ 2) = (q11EdgeS002G013082F04AtanDown * q11EdgeS002G013082F04AtanDown) := pow_two q11EdgeS002G013082F04AtanDown
  have hBridge10 : (q11EdgeS002G013082F04AtanDown ^ 2) = N3.frac (2661966206635062721) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7086064085267065440388117711603923841 : Int) * (2661966206635062721 : Int) * (((1 * 2 ^ 216 : Nat) : Int) : Int) = (18862863133031325826273755462497640651739198394742231361 : Int) * ((1 * 2 ^ 144 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G013082F04AtanP2 * (q11EdgeS002G013082F04AtanDown ^ 2)) = N3.frac (18862863133031325826273755462497640651739198394742231361) (((1 * 2 ^ 216 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (18862863133031325826273755462497640651739198394742231361 : Int) * ((1 * 2 ^ 216 : Nat) : Int) = (18862863133031325826273755462497640651739198394742231361 : Int) * ((1 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G013082F04AtanP2 * (q11EdgeS002G013082F04AtanDown ^ 2)) = q11EdgeS002G013082F04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G013082F04AtanDown ^ 2) 2 q11EdgeS002G013082F04AtanP2 q11EdgeS002G013082F04AtanP3 q11EdgeS002G013082F04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_a3544179a6c2d80d : q11EdgeS002G013082F04AtanP4 = N3.frac (50212304220511772876029222703347604204563926380706976678939219907728193281) (((1 * 2 ^ 288 : Nat) : Int)) := by simp only [q11EdgeS002G013082F04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G013082F04AtanP4_exact : (q11EdgeS002G013082F04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G013082F04AtanP4 := by
  have hBridge1 : q11EdgeS002G013082F04AtanP4 = N3.frac (50212304220511772876029222703347604204563926380706976678939219907728193281) (((1 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_a3544179a6c2d80d
  have hBridge2 : q11EdgeS002G013082F04AtanP3 = N3.frac (18862863133031325826273755462497640651739198394742231361) (((1 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_b53278e71407c117
  have hBridge3 : q11EdgeS002G013082F04AtanDown = N3.frac (1631553311) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1631553311 : Int) * (1631553311 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (2661966206635062721 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS002G013082F04AtanDown * q11EdgeS002G013082F04AtanDown) = N3.frac (2661966206635062721) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G013082F04AtanDown ^ 2) = (q11EdgeS002G013082F04AtanDown * q11EdgeS002G013082F04AtanDown) := pow_two q11EdgeS002G013082F04AtanDown
  have hBridge10 : (q11EdgeS002G013082F04AtanDown ^ 2) = N3.frac (2661966206635062721) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (18862863133031325826273755462497640651739198394742231361 : Int) * (2661966206635062721 : Int) * (((1 * 2 ^ 288 : Nat) : Int) : Int) = (50212304220511772876029222703347604204563926380706976678939219907728193281 : Int) * ((1 * 2 ^ 216 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G013082F04AtanP3 * (q11EdgeS002G013082F04AtanDown ^ 2)) = N3.frac (50212304220511772876029222703347604204563926380706976678939219907728193281) (((1 * 2 ^ 288 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (50212304220511772876029222703347604204563926380706976678939219907728193281 : Int) * ((1 * 2 ^ 288 : Nat) : Int) = (50212304220511772876029222703347604204563926380706976678939219907728193281 : Int) * ((1 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G013082F04AtanP3 * (q11EdgeS002G013082F04AtanDown ^ 2)) = q11EdgeS002G013082F04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G013082F04AtanDown ^ 2) 3 q11EdgeS002G013082F04AtanP3 q11EdgeS002G013082F04AtanP4 q11EdgeS002G013082F04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_98ba5eed63a644b2 : q11EdgeS002G013082F04AtanP5 = N3.frac (133663456992281473967095208799944399309115588327095270013541769835785573135677497239445777601) (((1 * 2 ^ 360 : Nat) : Int)) := by simp only [q11EdgeS002G013082F04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G013082F04AtanP5_exact : (q11EdgeS002G013082F04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G013082F04AtanP5 := by
  have hBridge1 : q11EdgeS002G013082F04AtanP5 = N3.frac (133663456992281473967095208799944399309115588327095270013541769835785573135677497239445777601) (((1 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_98ba5eed63a644b2
  have hBridge2 : q11EdgeS002G013082F04AtanP4 = N3.frac (50212304220511772876029222703347604204563926380706976678939219907728193281) (((1 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_a3544179a6c2d80d
  have hBridge3 : q11EdgeS002G013082F04AtanDown = N3.frac (1631553311) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1631553311 : Int) * (1631553311 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (2661966206635062721 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS002G013082F04AtanDown * q11EdgeS002G013082F04AtanDown) = N3.frac (2661966206635062721) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G013082F04AtanDown ^ 2) = (q11EdgeS002G013082F04AtanDown * q11EdgeS002G013082F04AtanDown) := pow_two q11EdgeS002G013082F04AtanDown
  have hBridge10 : (q11EdgeS002G013082F04AtanDown ^ 2) = N3.frac (2661966206635062721) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (50212304220511772876029222703347604204563926380706976678939219907728193281 : Int) * (2661966206635062721 : Int) * (((1 * 2 ^ 360 : Nat) : Int) : Int) = (133663456992281473967095208799944399309115588327095270013541769835785573135677497239445777601 : Int) * ((1 * 2 ^ 288 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G013082F04AtanP4 * (q11EdgeS002G013082F04AtanDown ^ 2)) = N3.frac (133663456992281473967095208799944399309115588327095270013541769835785573135677497239445777601) (((1 * 2 ^ 360 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (133663456992281473967095208799944399309115588327095270013541769835785573135677497239445777601 : Int) * ((1 * 2 ^ 360 : Nat) : Int) = (133663456992281473967095208799944399309115588327095270013541769835785573135677497239445777601 : Int) * ((1 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G013082F04AtanP4 * (q11EdgeS002G013082F04AtanDown ^ 2)) = q11EdgeS002G013082F04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G013082F04AtanDown ^ 2) 4 q11EdgeS002G013082F04AtanP4 q11EdgeS002G013082F04AtanP5 q11EdgeS002G013082F04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_6ad885bad01bcd20 : q11EdgeS002G013082F04AtanP6 = N3.frac (355807605575472365236060950665399953406391278748493148545014313873320908348584659814150803718606175861251912321) (((1 * 2 ^ 432 : Nat) : Int)) := by simp only [q11EdgeS002G013082F04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G013082F04AtanP6_exact : (q11EdgeS002G013082F04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G013082F04AtanP6 := by
  have hBridge1 : q11EdgeS002G013082F04AtanP6 = N3.frac (355807605575472365236060950665399953406391278748493148545014313873320908348584659814150803718606175861251912321) (((1 * 2 ^ 432 : Nat) : Int)) := root158SharedFracBridge_6ad885bad01bcd20
  have hBridge2 : q11EdgeS002G013082F04AtanP5 = N3.frac (133663456992281473967095208799944399309115588327095270013541769835785573135677497239445777601) (((1 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_98ba5eed63a644b2
  have hBridge3 : q11EdgeS002G013082F04AtanDown = N3.frac (1631553311) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1631553311 : Int) * (1631553311 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (2661966206635062721 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS002G013082F04AtanDown * q11EdgeS002G013082F04AtanDown) = N3.frac (2661966206635062721) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G013082F04AtanDown ^ 2) = (q11EdgeS002G013082F04AtanDown * q11EdgeS002G013082F04AtanDown) := pow_two q11EdgeS002G013082F04AtanDown
  have hBridge10 : (q11EdgeS002G013082F04AtanDown ^ 2) = N3.frac (2661966206635062721) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (133663456992281473967095208799944399309115588327095270013541769835785573135677497239445777601 : Int) * (2661966206635062721 : Int) * (((1 * 2 ^ 432 : Nat) : Int) : Int) = (355807605575472365236060950665399953406391278748493148545014313873320908348584659814150803718606175861251912321 : Int) * ((1 * 2 ^ 360 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G013082F04AtanP5 * (q11EdgeS002G013082F04AtanDown ^ 2)) = N3.frac (355807605575472365236060950665399953406391278748493148545014313873320908348584659814150803718606175861251912321) (((1 * 2 ^ 432 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (355807605575472365236060950665399953406391278748493148545014313873320908348584659814150803718606175861251912321 : Int) * ((1 * 2 ^ 432 : Nat) : Int) = (355807605575472365236060950665399953406391278748493148545014313873320908348584659814150803718606175861251912321 : Int) * ((1 * 2 ^ 432 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G013082F04AtanP5 * (q11EdgeS002G013082F04AtanDown ^ 2)) = q11EdgeS002G013082F04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G013082F04AtanDown ^ 2) 5 q11EdgeS002G013082F04AtanP5 q11EdgeS002G013082F04AtanP6 q11EdgeS002G013082F04AtanP5_exact hBridge19
def q11EdgeS002G013082F04AtanSeries : QI := ⟨((814937690117724494385864618713863063244736921029559902912190181543602000919954458901968532811572894252778970253293647608577706748845281455854569 : Rat) / (45045 * 2 ^ 468)), ((814937690148948220982805642254593092881295205411629150690803838847207705671243033353347535399722715681632465749173487301439926392780512757328919 : Rat) / (45045 * 2 ^ 468))⟩
def q11EdgeS002G013082F04AtanShifted : QI := ⟨((814937690117724494385864618713863063244736921029559902912190181543602000919954458901968532811572894252778970253293647608577706748845281455854569 : Rat) / (45045 * 2 ^ 468)), ((814937690148948220982805642254593092881295205411629150690803838847207705671243033353347535399722715681632465749173487301439926392780512757328919 : Rat) / (45045 * 2 ^ 468))⟩
def q11EdgeS002G013082F04AtanPositive : QI := ⟨((1013027879613381611364758128365642837607570546962575247101148456656210683957430136326774293033347538910619480708481490958627164187396380695781236040380852336517 : Rat) / (859165191650390625 * 2 ^ 468)), ((1013027879613977156690392040944183456845404496555047867037546824784773435621807566907258381285072114465404705595155919329345243211499746134084523218297318148219 : Rat) / (859165191650390625 * 2 ^ 468))⟩
def q11EdgeS002G013082F04AtanValue : QI := ⟨((850504438293 : Rat) / 549755813888), ((425252219147 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_f71239df8ffb21e8 : q11EdgeS002G013082F04AtanSeries.lo = N3.frac (814937690117724494385864618713863063244736921029559902912190181543602000919954458901968532811572894252778970253293647608577706748845281455854569) (((45045 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS002G013082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a3ea43956900616f : q11EdgeS002G013082F04AtanSeries.hi = N3.frac (814937690148948220982805642254593092881295205411629150690803838847207705671243033353347535399722715681632465749173487301439926392780512757328919) (((45045 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS002G013082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G013082F04AtanSeries_exact : atser q11EdgeS002G013082F04AtanRatio = q11EdgeS002G013082F04AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G013082F04AtanRatio q11EdgeS002G013082F04AtanDown q11EdgeS002G013082F04AtanUp q11EdgeS002G013082F04AtanH0 q11EdgeS002G013082F04AtanP6 q11EdgeS002G013082F04AtanSeries
    q11EdgeS002G013082F04AtanDown_exact q11EdgeS002G013082F04AtanUp_exact q11EdgeS002G013082F04AtanH0_exact q11EdgeS002G013082F04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G013082F04AtanDown = N3.frac (1631553311) (68719476736) := rfl
  have hBridge5 : q11EdgeS002G013082F04AtanUp = N3.frac (26104852977) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G013082F04AtanH0 = N3.frac (8136171510669497284828891060167193900466798843218751297864292381535636283164472432193126622918452942728835755653) (((3465 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_d3eba387ba852b78
  have hBridge7 : q11EdgeS002G013082F04AtanP6 = N3.frac (355807605575472365236060950665399953406391278748493148545014313873320908348584659814150803718606175861251912321) (((1 * 2 ^ 432 : Nat) : Int)) := root158SharedFracBridge_6ad885bad01bcd20
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (68719476736 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 68719476735 rfl
  have hInt10 : (0 : Int) * 68719476736 ≤ (1631553311 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1631553311 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G013082F04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (1631553311 : Int) * (8136171510669497284828891060167193900466798843218751297864292381535636283164472432193126622918452942728835755653 : Int) * (((3465 * 2 ^ 396 : Nat) : Int) : Int) = (13274597567096690121768087277674085421885610098224523577316033463766542642288728554312918733064850381706925352310839117083 : Int) * 68719476736 * ((3465 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G013082F04AtanDown * q11EdgeS002G013082F04AtanH0) = N3.frac (13274597567096690121768087277674085421885610098224523577316033463766542642288728554312918733064850381706925352310839117083) (((3465 * 2 ^ 396 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (1631553311 : Int) * (355807605575472365236060950665399953406391278748493148545014313873320908348584659814150803718606175861251912321 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (580519076955643997889896540655940947119443419403627932769432936342409962581660843883586388460403018531473834152409244831 : Int) * 68719476736 * ((1 * 2 ^ 432 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G013082F04AtanDown * q11EdgeS002G013082F04AtanP6) = N3.frac (580519076955643997889896540655940947119443419403627932769432936342409962581660843883586388460403018531473834152409244831) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (580519076955643997889896540655940947119443419403627932769432936342409962581660843883586388460403018531473834152409244831 : Int) * 1 * (((13 * 2 ^ 468 : Nat) : Int) : Int) = (580519076955643997889896540655940947119443419403627932769432936342409962581660843883586388460403018531473834152409244831 : Int) * ((1 * 2 ^ 468 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G013082F04AtanDown * q11EdgeS002G013082F04AtanP6) / (13 : Rat)) = N3.frac (580519076955643997889896540655940947119443419403627932769432936342409962581660843883586388460403018531473834152409244831) (((13 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((13274597567096690121768087277674085421885610098224523577316033463766542642288728554312918733064850381706925352310839117083 : Int) * ((13 * 2 ^ 468 : Nat) : Int) - (580519076955643997889896540655940947119443419403627932769432936342409962581660843883586388460403018531473834152409244831 : Int) * ((3465 * 2 ^ 396 : Nat) : Int)) * (((45045 * 2 ^ 468 : Nat) : Int) : Int) = (814937690117724494385864618713863063244736921029559902912190181543602000919954458901968532811572894252778970253293647608577706748845281455854569 : Int) * ((3465 * 2 ^ 396 : Nat) : Int) * ((13 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G013082F04AtanDown * q11EdgeS002G013082F04AtanH0) - ((q11EdgeS002G013082F04AtanDown * q11EdgeS002G013082F04AtanP6) / (13 : Rat))) = N3.frac (814937690117724494385864618713863063244736921029559902912190181543602000919954458901968532811572894252778970253293647608577706748845281455854569) (((45045 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((13274597567096690121768087277674085421885610098224523577316033463766542642288728554312918733064850381706925352310839117083 : Int) * ((13 * 2 ^ 468 : Nat) : Int) + (580519076955643997889896540655940947119443419403627932769432936342409962581660843883586388460403018531473834152409244831 : Int) * ((3465 * 2 ^ 396 : Nat) : Int)) * (((45045 * 2 ^ 468 : Nat) : Int) : Int) = (814937690117724494389887615917165676150113904056305573675727924440069142494046629150821433852263803900892223925324240527000820419521477522533399 : Int) * ((3465 * 2 ^ 396 : Nat) : Int) * ((13 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G013082F04AtanDown * q11EdgeS002G013082F04AtanH0) + ((q11EdgeS002G013082F04AtanDown * q11EdgeS002G013082F04AtanP6) / (13 : Rat))) = N3.frac (814937690117724494389887615917165676150113904056305573675727924440069142494046629150821433852263803900892223925324240527000820419521477522533399) (((45045 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((26104852977 : Int) * 68719476736 - (1631553311 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 68719476736 := rfl
  have hBridge43 : (q11EdgeS002G013082F04AtanUp - q11EdgeS002G013082F04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((814937690117724494389887615917165676150113904056305573675727924440069142494046629150821433852263803900892223925324240527000820419521477522533399 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 468 : Nat) : Int)) * (((45045 * 2 ^ 468 : Nat) : Int) : Int) = (814937690148948220982805642254593092881295205411629150690803838847207705671243033353347535399722715681632465749173487301439926392780512757328919 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G013082F04AtanDown * q11EdgeS002G013082F04AtanH0) + ((q11EdgeS002G013082F04AtanDown * q11EdgeS002G013082F04AtanP6) / (13 : Rat))) + (q11EdgeS002G013082F04AtanUp - q11EdgeS002G013082F04AtanDown)) = N3.frac (814937690148948220982805642254593092881295205411629150690803838847207705671243033353347535399722715681632465749173487301439926392780512757328919) (((45045 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G013082F04AtanSeries.lo = N3.frac (814937690117724494385864618713863063244736921029559902912190181543602000919954458901968532811572894252778970253293647608577706748845281455854569) (((45045 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_f71239df8ffb21e8
  have hBridge52 : q11EdgeS002G013082F04AtanSeries.hi = N3.frac (814937690148948220982805642254593092881295205411629150690803838847207705671243033353347535399722715681632465749173487301439926392780512757328919) (((45045 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_a3ea43956900616f
  have hInt53 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (814937690117724494385864618713863063244736921029559902912190181543602000919954458901968532811572894252778970253293647608577706748845281455854569 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) = (814937690117724494385864618713863063244736921029559902912190181543602000919954458901968532811572894252778970253293647608577706748845281455854569 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G013082F04AtanDown * q11EdgeS002G013082F04AtanH0) - ((q11EdgeS002G013082F04AtanDown * q11EdgeS002G013082F04AtanP6) / (13 : Rat))) = q11EdgeS002G013082F04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (814937690148948220982805642254593092881295205411629150690803838847207705671243033353347535399722715681632465749173487301439926392780512757328919 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) = (814937690148948220982805642254593092881295205411629150690803838847207705671243033353347535399722715681632465749173487301439926392780512757328919 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G013082F04AtanDown * q11EdgeS002G013082F04AtanH0) + ((q11EdgeS002G013082F04AtanDown * q11EdgeS002G013082F04AtanP6) / (13 : Rat))) + (q11EdgeS002G013082F04AtanUp - q11EdgeS002G013082F04AtanDown)) = q11EdgeS002G013082F04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_8f85c8a1f9025c42 : q11EdgeS002G013082F04AtanShifted.lo = N3.frac (814937690117724494385864618713863063244736921029559902912190181543602000919954458901968532811572894252778970253293647608577706748845281455854569) (((45045 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS002G013082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c2115fb8cb153563 : q11EdgeS002G013082F04AtanShifted.hi = N3.frac (814937690148948220982805642254593092881295205411629150690803838847207705671243033353347535399722715681632465749173487301439926392780512757328919) (((45045 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS002G013082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G013082F04AtanShifted_exact : atanS q11EdgeS002G013082F04AtanReduced = q11EdgeS002G013082F04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G013082F04AtanReduced q11EdgeS002G013082F04AtanRatio q11EdgeS002G013082F04AtanIndex q11EdgeS002G013082F04AtanSeries q11EdgeS002G013082F04AtanShifted
    q11EdgeS002G013082F04AtanIndex_exact q11EdgeS002G013082F04AtanRatio_exact q11EdgeS002G013082F04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G013082F04AtanSeries.lo = N3.frac (814937690117724494385864618713863063244736921029559902912190181543602000919954458901968532811572894252778970253293647608577706748845281455854569) (((45045 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_f71239df8ffb21e8
  have hBridge5 : q11EdgeS002G013082F04AtanSeries.hi = N3.frac (814937690148948220982805642254593092881295205411629150690803838847207705671243033353347535399722715681632465749173487301439926392780512757328919) (((45045 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_a3ea43956900616f
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) + (814937690117724494385864618713863063244736921029559902912190181543602000919954458901968532811572894252778970253293647608577706748845281455854569 : Int) * 1) * (((45045 * 2 ^ 468 : Nat) : Int) : Int) = (814937690117724494385864618713863063244736921029559902912190181543602000919954458901968532811572894252778970253293647608577706748845281455854569 : Int) * 1 * ((45045 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G013082F04AtanSeries.lo) = N3.frac (814937690117724494385864618713863063244736921029559902912190181543602000919954458901968532811572894252778970253293647608577706748845281455854569) (((45045 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) + (814937690148948220982805642254593092881295205411629150690803838847207705671243033353347535399722715681632465749173487301439926392780512757328919 : Int) * 1) * (((45045 * 2 ^ 468 : Nat) : Int) : Int) = (814937690148948220982805642254593092881295205411629150690803838847207705671243033353347535399722715681632465749173487301439926392780512757328919 : Int) * 1 * ((45045 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G013082F04AtanSeries.hi) = N3.frac (814937690148948220982805642254593092881295205411629150690803838847207705671243033353347535399722715681632465749173487301439926392780512757328919) (((45045 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G013082F04AtanShifted.lo = N3.frac (814937690117724494385864618713863063244736921029559902912190181543602000919954458901968532811572894252778970253293647608577706748845281455854569) (((45045 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_8f85c8a1f9025c42
  have hBridge17 : q11EdgeS002G013082F04AtanShifted.hi = N3.frac (814937690148948220982805642254593092881295205411629150690803838847207705671243033353347535399722715681632465749173487301439926392780512757328919) (((45045 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_c2115fb8cb153563
  have hInt18 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (814937690117724494385864618713863063244736921029559902912190181543602000919954458901968532811572894252778970253293647608577706748845281455854569 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) = (814937690117724494385864618713863063244736921029559902912190181543602000919954458901968532811572894252778970253293647608577706748845281455854569 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G013082F04AtanSeries.lo) = q11EdgeS002G013082F04AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (814937690148948220982805642254593092881295205411629150690803838847207705671243033353347535399722715681632465749173487301439926392780512757328919 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) = (814937690148948220982805642254593092881295205411629150690803838847207705671243033353347535399722715681632465749173487301439926392780512757328919 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G013082F04AtanSeries.hi) = q11EdgeS002G013082F04AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G013082F04AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_3c0d62bad3b3e6cc : q11EdgeS002G013082F04AtanPositive.lo = N3.frac (1013027879613381611364758128365642837607570546962575247101148456656210683957430136326774293033347538910619480708481490958627164187396380695781236040380852336517) (((859165191650390625 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS002G013082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f43174fd53ced1f8 : q11EdgeS002G013082F04AtanPositive.hi = N3.frac (1013027879613977156690392040944183456845404496555047867037546824784773435621807566907258381285072114465404705595155919329345243211499746134084523218297318148219) (((859165191650390625 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS002G013082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G013082F04AtanPositive_exact : atanP q11EdgeS002G013082F04AtanMagnitude = q11EdgeS002G013082F04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G013082F04AtanMagnitude q11EdgeS002G013082F04AtanReduced q11EdgeS002G013082F04AtanShifted q11EdgeS002G013082F04AtanPositive
    q11EdgeS002G013082F04AtanReduced_exact q11EdgeS002G013082F04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G013082F04AtanMagnitude = N3.frac (541316191427669220949) (12852051068750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (12852051068750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12852051068749999999 rfl
  have hInt7 : (1 : Int) * 12852051068750000000 < (541316191427669220949 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 528464140358919220948 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G013082F04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G013082F04AtanShifted.lo = N3.frac (814937690117724494385864618713863063244736921029559902912190181543602000919954458901968532811572894252778970253293647608577706748845281455854569) (((45045 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_8f85c8a1f9025c42
  have hBridge24 : q11EdgeS002G013082F04AtanShifted.hi = N3.frac (814937690148948220982805642254593092881295205411629150690803838847207705671243033353347535399722715681632465749173487301439926392780512757328919) (((45045 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_c2115fb8cb153563
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) - (814937690148948220982805642254593092881295205411629150690803838847207705671243033353347535399722715681632465749173487301439926392780512757328919 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 468 : Nat) : Int) : Int) = (1013027879613381611364758128365642837607570546962575247101148456656210683957430136326774293033347538910619480708481490958627164187396380695781236040380852336517 : Int) * 100000000000000000000 * ((45045 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G013082F04AtanShifted.hi) = N3.frac (1013027879613381611364758128365642837607570546962575247101148456656210683957430136326774293033347538910619480708481490958627164187396380695781236040380852336517) (((859165191650390625 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) - (814937690117724494385864618713863063244736921029559902912190181543602000919954458901968532811572894252778970253293647608577706748845281455854569 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 468 : Nat) : Int) : Int) = (1013027879613977156690392040944183456845404496555047867037546824784773435621807566907258381285072114465404705595155919329345243211499746134084523218297318148219 : Int) * 200000000000000000000 * ((45045 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G013082F04AtanShifted.lo) = N3.frac (1013027879613977156690392040944183456845404496555047867037546824784773435621807566907258381285072114465404705595155919329345243211499746134084523218297318148219) (((859165191650390625 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G013082F04AtanPositive.lo = N3.frac (1013027879613381611364758128365642837607570546962575247101148456656210683957430136326774293033347538910619480708481490958627164187396380695781236040380852336517) (((859165191650390625 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_3c0d62bad3b3e6cc
  have hBridge46 : q11EdgeS002G013082F04AtanPositive.hi = N3.frac (1013027879613977156690392040944183456845404496555047867037546824784773435621807566907258381285072114465404705595155919329345243211499746134084523218297318148219) (((859165191650390625 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_f43174fd53ced1f8
  have hInt47 : (((859165191650390625 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (1013027879613381611364758128365642837607570546962575247101148456656210683957430136326774293033347538910619480708481490958627164187396380695781236040380852336517 : Int) * ((859165191650390625 * 2 ^ 468 : Nat) : Int) = (1013027879613381611364758128365642837607570546962575247101148456656210683957430136326774293033347538910619480708481490958627164187396380695781236040380852336517 : Int) * ((859165191650390625 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G013082F04AtanShifted.hi) = q11EdgeS002G013082F04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (1013027879613977156690392040944183456845404496555047867037546824784773435621807566907258381285072114465404705595155919329345243211499746134084523218297318148219 : Int) * ((859165191650390625 * 2 ^ 468 : Nat) : Int) = (1013027879613977156690392040944183456845404496555047867037546824784773435621807566907258381285072114465404705595155919329345243211499746134084523218297318148219 : Int) * ((859165191650390625 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G013082F04AtanShifted.lo) = q11EdgeS002G013082F04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G013082F04AtanValue_exact : atanI q11EdgeS002G013082F04AtanArgument = q11EdgeS002G013082F04AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G013082F04AtanArgument q11EdgeS002G013082F04AtanMagnitude q11EdgeS002G013082F04AtanPositive q11EdgeS002G013082F04AtanValue
    q11EdgeS002G013082F04AtanMagnitude_exact q11EdgeS002G013082F04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G013082F04AtanArgument = N3.frac (541316191427669220949) (12852051068750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (12852051068750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12852051068749999999 rfl
  have hInt7 : (0 : Int) * 12852051068750000000 ≤ (541316191427669220949 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 541316191427669220949 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G013082F04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G013082F04AtanPositive.lo = N3.frac (1013027879613381611364758128365642837607570546962575247101148456656210683957430136326774293033347538910619480708481490958627164187396380695781236040380852336517) (((859165191650390625 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_3c0d62bad3b3e6cc
  have hBridge10 : q11EdgeS002G013082F04AtanPositive.hi = N3.frac (1013027879613977156690392040944183456845404496555047867037546824784773435621807566907258381285072114465404705595155919329345243211499746134084523218297318148219) (((859165191650390625 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_f43174fd53ced1f8
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 468) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1701008876586 : Int) * ((859165191650390625 * 2 ^ 468 : Nat) : Int) ≤ (1013027879613381611364758128365642837607570546962575247101148456656210683957430136326774293033347538910619480708481490958627164187396380695781236040380852336517 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 548541607022127454278897982532595087481404423368503679120233546637533036967506496679721341169071232812562017568543134647827071705400960382027819506099596296192 rfl
  have hInt13 : (1013027879613381611364758128365642837607570546962575247101148456656210683957430136326774293033347538910619480708481490958627164187396380695781236040380852336517 : Int) * 1099511627776 < ((1701008876586 : Int)+1) * ((859165191650390625 * 2 ^ 468 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 106267399695784793416987835993708197517791078474701161387360973804304897693853692444844176418958363401128938146542065052494250901817983208372180493900403703807 rfl
  have hBridge14 : (rdn q11EdgeS002G013082F04AtanPositive.lo) = N3.frac (1701008876586) 1099511627776 := root129_rdn_cert (1701008876586 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 468) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1701008876588 : Int)-1) * ((859165191650390625 * 2 ^ 468 : Nat) : Int) < (1013027879613977156690392040944183456845404496555047867037546824784773435621807566907258381285072114465404705595155919329345243211499746134084523218297318148219 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 548541610706346404881889868732118203296911104506058170438748948056977033490646759276081931045642517820496931096008576731198621046809001354150464283618725330943 rfl
  have hInt17 : (1013027879613977156690392040944183456845404496555047867037546824784773435621807566907258381285072114465404705595155919329345243211499746134084523218297318148219 : Int) * 1099511627776 ≤ (1701008876588 : Int) * ((859165191650390625 * 2 ^ 468 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 106267396011565842813995949794185081702284397337146670068845572384860901170713429848483586542387078393194024619076622969122701560409942236249535716381274669056 rfl
  have hBridge18 : (rup q11EdgeS002G013082F04AtanPositive.hi) = N3.frac (1701008876588) 1099511627776 := root129_rup_cert (1701008876588 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G013082F04AtanValue.lo = N3.frac (850504438293) (549755813888) := rfl
  have hBridge20 : q11EdgeS002G013082F04AtanValue.hi = N3.frac (425252219147) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1701008876586 : Int) * 549755813888 = (850504438293 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G013082F04AtanPositive.lo) = q11EdgeS002G013082F04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1701008876588 : Int) * 274877906944 = (425252219147 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G013082F04AtanPositive.hi) = q11EdgeS002G013082F04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G013082F04 : EV := ⟨⟨((7333354155353 : Rat) / 1099511627776), ((3666677077803 : Rat) / 549755813888)⟩, ⟨((2122967804047 : Rat) / 1099511627776), ((4245935608167 : Rat) / 2199023255552)⟩, ⟨((850504438293 : Rat) / 549755813888), ((425252219147 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS002G013082F04AtU_exact : edge q11EdgeS002G013082F04U q11EdgeS002G013082Y = q11EdgeS002G013082F04 := by
  refine q11Edge082_exact q11EdgeS002G013082F04U q11EdgeS002G013082Y q11EdgeS002G013082F04LogArgument q11EdgeS002G013082F04AtanArgument q11EdgeS002G013082F04LogValue q11EdgeS002G013082F04AtanValue q11EdgeS002G013082F04
    q11EdgeS002G013082F04LogArgument_exact q11EdgeS002G013082F04AtanArgument_exact q11EdgeS002G013082F04LogValue_exact q11EdgeS002G013082F04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G013082F04U = N3.frac (541316191427669220949) (78528165991004005000) := rfl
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
  have hInt18 : (0 : Int) * 78528165991004005000 ≤ (541316191427669220949 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 541316191427669220949 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G013082F04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (15705633198200801 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15705633198200800 rfl
  have hInt22 : (0 : Int) * 15705633198200801 ≤ (2570410213750000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2570410213750000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G013082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G013082F04LogValue.lo = N3.frac (2122967804047) (549755813888) := rfl
  have hBridge25 : q11EdgeS002G013082F04LogValue.hi = N3.frac (4245935608167) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (2122967804047 : Int) * (1099511627776 : Int) = (2122967804047 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G013082F04LogValue.lo) = N3.frac (2122967804047) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (4245935608167 : Int) * (2199023255552 : Int) = (4245935608167 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G013082F04LogValue.hi) = N3.frac (4245935608167) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G013082F04AtanValue.lo = N3.frac (850504438293) (549755813888) := rfl
  have hBridge37 : q11EdgeS002G013082F04AtanValue.hi = N3.frac (425252219147) (274877906944) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((2122967804047 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1023456176271 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G013082F04LogValue.lo) - (1 : Rat)) = N3.frac (1023456176271) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (78528165991004005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (86342631615032737710085242880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (541316191427669220949 : Int) * (1023456176271 : Int) * (86342631615032737710085242880000 : Int) = (554013399432143009342260989901179 : Int) * 78528165991004005000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS002G013082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G013082F04LogValue.lo) - (1 : Rat))) = N3.frac (554013399432143009342260989901179) (86342631615032737710085242880000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (15705633198200801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (539641447593954610688032768 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (2570410213750000 : Int) * (850504438293 : Int) * (539641447593954610688032768 : Int) = (136634080939252113445546875 : Int) * 15705633198200801 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS002G013082Y * q11EdgeS002G013082F04AtanValue.lo) = N3.frac (136634080939252113445546875) (539641447593954610688032768) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (86342631615032737710085242880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (539641447593954610688032768 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (86342631615032737710085242880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((554013399432143009342260989901179 : Int) * 539641447593954610688032768 + (136634080939252113445546875 : Int) * 86342631615032737710085242880000) * (86342631615032737710085242880000 : Int) = (575874852382423347493548489901179 : Int) * 86342631615032737710085242880000 * 539641447593954610688032768 := rfl
  have hBridge57 : ((q11EdgeS002G013082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G013082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS002G013082Y * q11EdgeS002G013082F04AtanValue.lo)) = N3.frac (575874852382423347493548489901179) (86342631615032737710085242880000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((4245935608167 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (2046912352615 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G013082F04LogValue.hi) - (1 : Rat)) = N3.frac (2046912352615) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (78528165991004005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (34537052646013095084034097152000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (541316191427669220949 : Int) * (2046912352615 : Int) * (34537052646013095084034097152000 : Int) = (221605359780760420131748366586327 : Int) * 78528165991004005000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS002G013082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G013082F04LogValue.hi) - (1 : Rat))) = N3.frac (221605359780760420131748366586327) (34537052646013095084034097152000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (15705633198200801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (269820723796977305344016384 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (2570410213750000 : Int) * (425252219147 : Int) * (269820723796977305344016384 : Int) = (68317040469706382041953125 : Int) * 15705633198200801 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS002G013082Y * q11EdgeS002G013082F04AtanValue.hi) = N3.frac (68317040469706382041953125) (269820723796977305344016384) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (34537052646013095084034097152000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (269820723796977305344016384 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (34537052646013095084034097152000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((221605359780760420131748366586327 : Int) * 269820723796977305344016384 + (68317040469706382041953125 : Int) * 34537052646013095084034097152000) * (34537052646013095084034097152000 : Int) = (230349940960882837033118366586327 : Int) * 34537052646013095084034097152000 * 269820723796977305344016384 := rfl
  have hBridge77 : ((q11EdgeS002G013082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G013082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS002G013082Y * q11EdgeS002G013082F04AtanValue.hi)) = N3.frac (230349940960882837033118366586327) (34537052646013095084034097152000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (86342631615032737710085242880000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (7333354155353 : Int) * 86342631615032737710085242880000 ≤ (575874852382423347493548489901179 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 48369946793032099739762534907904 rfl
  have hInt80 : (575874852382423347493548489901179 : Int) * 1099511627776 < ((7333354155353 : Int)+1) * 86342631615032737710085242880000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 37972684822000637970322707972095 rfl
  have hBridge81 : (rdn ((q11EdgeS002G013082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G013082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS002G013082Y * q11EdgeS002G013082F04AtanValue.lo))) = N3.frac (7333354155353) 1099511627776 := root129_rdn_cert (7333354155353 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (34537052646013095084034097152000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((7333354155606 : Int)-1) * 34537052646013095084034097152000 < (230349940960882837033118366586327 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16993818555466629481192858058751 rfl
  have hInt84 : (230349940960882837033118366586327 : Int) * 1099511627776 ≤ (7333354155606 : Int) * 34537052646013095084034097152000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 17543234090546465602841239093248 rfl
  have hBridge85 : (rup ((q11EdgeS002G013082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G013082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS002G013082Y * q11EdgeS002G013082F04AtanValue.hi))) = N3.frac (7333354155606) 1099511627776 := root129_rup_cert (7333354155606 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G013082F04.g.lo = N3.frac (7333354155353) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (7333354155353 : Int) * 1099511627776 = (7333354155353 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G013082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G013082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS002G013082Y * q11EdgeS002G013082F04AtanValue.lo))) = q11EdgeS002G013082F04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G013082F04.g.hi = N3.frac (3666677077803) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (7333354155606 : Int) * 549755813888 = (3666677077803 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G013082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G013082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS002G013082Y * q11EdgeS002G013082F04AtanValue.hi))) = q11EdgeS002G013082F04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G013082F04.l.lo = N3.frac (2122967804047) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (2122967804047 : Int) * 1099511627776 = (2122967804047 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G013082F04LogValue.lo) = q11EdgeS002G013082F04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G013082F04.l.hi = N3.frac (4245935608167) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (4245935608167 : Int) * 2199023255552 = (4245935608167 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G013082F04LogValue.hi) = q11EdgeS002G013082F04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G013082F04.a.lo = N3.frac (850504438293) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (850504438293 : Int) * 549755813888 = (850504438293 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS002G013082F04AtanValue.lo = q11EdgeS002G013082F04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G013082F04.a.hi = N3.frac (425252219147) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (425252219147 : Int) * 274877906944 = (425252219147 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS002G013082F04AtanValue.hi = q11EdgeS002G013082F04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G013082F04_exact : edge (q11EdgeS002G013082X + frequencyEdge 4) q11EdgeS002G013082Y = q11EdgeS002G013082F04 := by
  rw [q11EdgeS002G013082F04U_exact]
  exact q11EdgeS002G013082F04AtU_exact

end Li2Lean.P0.Q11Data
end
