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
def q11EdgeS002G013082F02U : Rat := ((384259859445661210949 : Rat) / 78528165991004005000)
def q11EdgeS002G013082F02LogArgument : Rat := ((147820814797873067377904469826529077480601 : Rat) / 6166672853910678022690587926040025000000)
def q11EdgeS002G013082F02AtanArgument : Rat := ((384259859445661210949 : Rat) / 12852051068750000000)
theorem q11EdgeS002G013082F02U_exact : q11EdgeS002G013082X + frequencyEdge 2 = q11EdgeS002G013082F02U := by
  have hBridge1 : q11EdgeS002G013082X = N3.frac (187939444468151198449) (78528165991004005000) := rfl
  have hBridge2 : frequencyEdge 2 = N3.frac (5) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (78528165991004005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (78528165991004005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((187939444468151198449 : Int) * 2 + (5 : Int) * 78528165991004005000) * (78528165991004005000 : Int) = (384259859445661210949 : Int) * 78528165991004005000 * 2 := rfl
  have hBridge7 : (q11EdgeS002G013082X + frequencyEdge 2) = N3.frac (384259859445661210949) (78528165991004005000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G013082F02U = N3.frac (384259859445661210949) (78528165991004005000) := rfl
  have hInt9 : (78528165991004005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (78528165991004005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (384259859445661210949 : Int) * 78528165991004005000 = (384259859445661210949 : Int) * 78528165991004005000 := rfl
  have hBridge12 : (q11EdgeS002G013082X + frequencyEdge 2) = q11EdgeS002G013082F02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G013082F02LogArgument_exact : q11EdgeS002G013082F02U ^ 2 + q11EdgeS002G013082Y ^ 2 = q11EdgeS002G013082F02LogArgument := by
  have hBridge1 : q11EdgeS002G013082F02U = N3.frac (384259859445661210949) (78528165991004005000) := rfl
  have hInt2 : (78528165991004005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (78528165991004005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6166672853910678022690587926040025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (384259859445661210949 : Int) * (384259859445661210949 : Int) * (6166672853910678022690587926040025000000 : Int) = (147655639581199309360677907326529077480601 : Int) * 78528165991004005000 * 78528165991004005000 := rfl
  have hBridge6 : (q11EdgeS002G013082F02U * q11EdgeS002G013082F02U) = N3.frac (147655639581199309360677907326529077480601) (6166672853910678022690587926040025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G013082F02U ^ 2) = (q11EdgeS002G013082F02U * q11EdgeS002G013082F02U) := pow_two q11EdgeS002G013082F02U
  have hBridge8 : (q11EdgeS002G013082F02U ^ 2) = N3.frac (147655639581199309360677907326529077480601) (6166672853910678022690587926040025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((147655639581199309360677907326529077480601 : Int) * 246666914156427120907623517041601 + (6607008666950320689062500000000 : Int) * 6166672853910678022690587926040025000000) * (6166672853910678022690587926040025000000 : Int) = (147820814797873067377904469826529077480601 : Int) * 6166672853910678022690587926040025000000 * 246666914156427120907623517041601 := rfl
  have hBridge21 : ((q11EdgeS002G013082F02U ^ 2) + (q11EdgeS002G013082Y ^ 2)) = N3.frac (147820814797873067377904469826529077480601) (6166672853910678022690587926040025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G013082F02LogArgument = N3.frac (147820814797873067377904469826529077480601) (6166672853910678022690587926040025000000) := rfl
  have hInt23 : (6166672853910678022690587926040025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6166672853910678022690587926040025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (147820814797873067377904469826529077480601 : Int) * 6166672853910678022690587926040025000000 = (147820814797873067377904469826529077480601 : Int) * 6166672853910678022690587926040025000000 := rfl
  have hBridge26 : ((q11EdgeS002G013082F02U ^ 2) + (q11EdgeS002G013082Y ^ 2)) = q11EdgeS002G013082F02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G013082F02AtanArgument_exact : q11EdgeS002G013082F02U / q11EdgeS002G013082Y = q11EdgeS002G013082F02AtanArgument := by
  have hBridge1 : q11EdgeS002G013082F02U = N3.frac (384259859445661210949) (78528165991004005000) := rfl
  have hBridge2 : q11EdgeS002G013082Y = N3.frac (2570410213750000) (15705633198200801) := rfl
  have hInt3 : (78528165991004005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (15705633198200801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (12852051068750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (2570410213750000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (384259859445661210949 : Int) * 15705633198200801 * (12852051068750000000 : Int) = (384259859445661210949 : Int) * 78528165991004005000 * (2570410213750000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G013082F02U / q11EdgeS002G013082Y) = N3.frac (384259859445661210949) (12852051068750000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G013082F02AtanArgument = N3.frac (384259859445661210949) (12852051068750000000) := rfl
  have hInt10 : (12852051068750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (12852051068750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (384259859445661210949 : Int) * 12852051068750000000 = (384259859445661210949 : Int) * 12852051068750000000 := rfl
  have hBridge13 : (q11EdgeS002G013082F02U / q11EdgeS002G013082Y) = q11EdgeS002G013082F02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G013082F02LogK : Int := 5
def q11EdgeS002G013082F02LogDown : Rat := ((205908625369 : Rat) / 274877906944)
def q11EdgeS002G013082F02LogUp : Rat := ((823634501477 : Rat) / 1099511627776)
def q11EdgeS002G013082F02LogY : Rat := ((-68969281575 : Rat) / 480786532313)
theorem q11EdgeS002G013082F02LogK_exact : logRed q11EdgeS002G013082F02LogArgument = q11EdgeS002G013082F02LogK := by
  have hBridge1 : q11EdgeS002G013082F02LogArgument = N3.frac (147820814797873067377904469826529077480601) (6166672853910678022690587926040025000000) := rfl
  have hInt2 : (6166672853910678022690587926040025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (332378505666927771122007243639507879401 : Int) * 147820814797873067377904469826529077480601 + (-7967418199885003888529837901529403928369 : Int) * 6166672853910678022690587926040025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G013082F02LogArgument.num = (147820814797873067377904469826529077480601 : Int) ∧ q11EdgeS002G013082F02LogArgument.den = (6166672853910678022690587926040025000000 : Nat) := N3.canonical hInt2 (332378505666927771122007243639507879401) (-7967418199885003888529837901529403928369) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 136 ≤ 147820814797873067377904469826529077480601 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (147820814797873067377904469826529077480601 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 147820814797873067377904469826529077480601 = 136 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 132 ≤ 6166672853910678022690587926040025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (6166672853910678022690587926040025000000 : Nat) < 2 ^ (132 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 6166672853910678022690587926040025000000 = 132 := N3.log2 hInt8 hInt9
  have hBridge11 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt12 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt13 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge14 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (4 : Int) = (16 : Rat) := hBridge14
  have hBridge16 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge15.trans hBridge11
  have hInt17 : (6166672853910678022690587926040025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (98666765662570848363049406816640400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (147820814797873067377904469826529077480601 : Int) * 1 * (98666765662570848363049406816640400000000 : Int) = (147820814797873067377904469826529077480601 : Int) * 6166672853910678022690587926040025000000 * (16 : Int) := rfl
  have hBridge22 : (q11EdgeS002G013082F02LogArgument / pow2z (4 : Int)) = N3.frac (147820814797873067377904469826529077480601) (98666765662570848363049406816640400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (98666765662570848363049406816640400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 98666765662570848363049406816640399999999 rfl
  have hInt41 : (4 : Int) * 98666765662570848363049406816640400000000 < (147820814797873067377904469826529077480601 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 48795381743335808681515782213025632441802 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS002G013082F02LogArgument / pow2z (4 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (136 : Int) - 132 = 4 := rfl
  have he : (Nat.log2 q11EdgeS002G013082F02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G013082F02LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 147820814797873067377904469826529077480601 : Int) - (Nat.log2 6166672853910678022690587926040025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS002G013082F02LogArgument (4) he hBridge42
theorem q11EdgeS002G013082F02LogDown_exact : rdn (q11EdgeS002G013082F02LogArgument / pow2z q11EdgeS002G013082F02LogK) = q11EdgeS002G013082F02LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G013082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS002G013082F02LogK]
  have hBridge8 : pow2z q11EdgeS002G013082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G013082F02LogArgument = N3.frac (147820814797873067377904469826529077480601) (6166672853910678022690587926040025000000) := rfl
  have hInt10 : (6166672853910678022690587926040025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (197333531325141696726098813633280800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (147820814797873067377904469826529077480601 : Int) * 1 * (197333531325141696726098813633280800000000 : Int) = (147820814797873067377904469826529077480601 : Int) * 6166672853910678022690587926040025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS002G013082F02LogArgument / pow2z q11EdgeS002G013082F02LogK) = N3.frac (147820814797873067377904469826529077480601) (197333531325141696726098813633280800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (197333531325141696726098813633280800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (823634501476 : Int) * 197333531325141696726098813633280800000000 ≤ (147820814797873067377904469826529077480601 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 102333687248690069630998338568769772773376 rfl
  have hInt18 : (147820814797873067377904469826529077480601 : Int) * 1099511627776 < ((823634501476 : Int)+1) * 197333531325141696726098813633280800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 94999844076451627095100475064511027226623 rfl
  have hBridge19 : (rdn (q11EdgeS002G013082F02LogArgument / pow2z q11EdgeS002G013082F02LogK)) = N3.frac (823634501476) 1099511627776 := root129_rdn_cert (823634501476 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G013082F02LogDown = N3.frac (205908625369) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (823634501476 : Int) * 274877906944 = (205908625369 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G013082F02LogArgument / pow2z q11EdgeS002G013082F02LogK)) = q11EdgeS002G013082F02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G013082F02LogUp_exact : rup (q11EdgeS002G013082F02LogArgument / pow2z q11EdgeS002G013082F02LogK) = q11EdgeS002G013082F02LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G013082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS002G013082F02LogK]
  have hBridge8 : pow2z q11EdgeS002G013082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G013082F02LogArgument = N3.frac (147820814797873067377904469826529077480601) (6166672853910678022690587926040025000000) := rfl
  have hInt10 : (6166672853910678022690587926040025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (197333531325141696726098813633280800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (147820814797873067377904469826529077480601 : Int) * 1 * (197333531325141696726098813633280800000000 : Int) = (147820814797873067377904469826529077480601 : Int) * 6166672853910678022690587926040025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS002G013082F02LogArgument / pow2z q11EdgeS002G013082F02LogK) = N3.frac (147820814797873067377904469826529077480601) (197333531325141696726098813633280800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (197333531325141696726098813633280800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((823634501477 : Int)-1) * 197333531325141696726098813633280800000000 < (147820814797873067377904469826529077480601 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 102333687248690069630998338568769772773375 rfl
  have hInt18 : (147820814797873067377904469826529077480601 : Int) * 1099511627776 ≤ (823634501477 : Int) * 197333531325141696726098813633280800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 94999844076451627095100475064511027226624 rfl
  have hBridge19 : (rup (q11EdgeS002G013082F02LogArgument / pow2z q11EdgeS002G013082F02LogK)) = N3.frac (823634501477) 1099511627776 := root129_rup_cert (823634501477 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G013082F02LogUp = N3.frac (823634501477) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (823634501477 : Int) * 1099511627776 = (823634501477 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G013082F02LogArgument / pow2z q11EdgeS002G013082F02LogK)) = q11EdgeS002G013082F02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G013082F02LogY_exact : logCoordinate q11EdgeS002G013082F02LogDown = q11EdgeS002G013082F02LogY := by
  have hBridge1 : q11EdgeS002G013082F02LogDown = N3.frac (205908625369) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((205908625369 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-68969281575 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS002G013082F02LogDown - (1 : Rat)) = N3.frac (-68969281575) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((205908625369 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (480786532313 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS002G013082F02LogDown + (1 : Rat)) = N3.frac (480786532313) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (480786532313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (480786532313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-68969281575 : Int) * 274877906944 * (480786532313 : Int) = (-68969281575 : Int) * 274877906944 * (480786532313 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G013082F02LogDown - (1 : Rat)) / (q11EdgeS002G013082F02LogDown + (1 : Rat))) = N3.frac (-68969281575) (480786532313) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G013082F02LogDown = ((q11EdgeS002G013082F02LogDown - (1 : Rat)) / (q11EdgeS002G013082F02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G013082F02LogDown = N3.frac (-68969281575) (480786532313) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G013082F02LogY = N3.frac (-68969281575) (480786532313) := rfl
  have hInt23 : (480786532313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (480786532313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-68969281575 : Int) * 480786532313 = (-68969281575 : Int) * 480786532313 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G013082F02LogDown = q11EdgeS002G013082F02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G013082F02LogH0 : Rat := ((51170488527267185263146689117035941923675106676058466145617117551252313283620803113789257888280019957599827139601974748 : Rat) / 50817542985918075800632584243647562156381204052799924403716554197231906349645785401038743968719369852130373696926605373)
def q11EdgeS002G013082F02LogH1 : Rat := ((222596099689298367185750709084056273063766906181646280944280850045604899456360903798946835443117 : Rat) / 659523584239868714332992984099603514298985402267329375741767784497635744668719409276367706413351)
def q11EdgeS002G013082F02LogH2 : Rat := ((965259230944580448674833945301150242167297658839570191530449937291407968 : Rat) / 4755262461333011256693734782110818938332136703242169552701556197097680465)
def q11EdgeS002G013082F02LogH3 : Rat := ((597328151898473208934875328780048687879585418071 : Rat) / 4114337370159375210382267801348543529618497453997)
def q11EdgeS002G013082F02LogH4 : Rat := ((2585523442397898034755284 : Rat) / 22884413275702379919866931)
def q11EdgeS002G013082F02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G013082F02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G013082F02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G013082F02LogP1 : Rat := ((4756761800971634480625 : Rat) / 231155689653559393129969)
def q11EdgeS002G013082F02LogP2 : Rat := ((22626782831182907562943753813939413500390625 : Rat) / 53432952859212665069899581835695370514525940961)
def q11EdgeS002G013082F02LogP3 : Rat := ((107630216250251665892733015135049548386157294999794158156494140625 : Rat) / 12351331068397431835568142291196932307356199229200440396627418693760209)
def q11EdgeS002G013082F02LogP4 : Rat := ((511971301289513593970785016408452202993058801826176609648649656391122416797027587890625 : Rat) / 2855080451254842919190445818613002226402534208949477817063929803020068158739045061802457603521)
def q11EdgeS002G013082F02LogP5 : Rat := ((2435325529167697973804282415700779467164786332795824896222670018749906043963952124929642254528903961181640625 : Rat) / 659968090726208776631592003164254053978976676010388628619695509054959822722672537675827843749602205871823035025020849)
def q11EdgeS002G013082F02LogP6 : Rat := ((11584263450075937771415270780721376800014057135991588475596130766404595331535672015688613003137345425063756640701353549957275390625 : Rat) / 152555379161159644980288078688533808720268884933655320882451707784989801104635977362215988127950344756899630032621574259285294923951591723681)
theorem q11EdgeS002G013082F02LogH6_exact : hsum (q11EdgeS002G013082F02LogY ^ 2) 6 0 = q11EdgeS002G013082F02LogH6 := by
  have hBridge1 : q11EdgeS002G013082F02LogY = N3.frac (-68969281575) (480786532313) := rfl
  have hInt2 : (480786532313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (480786532313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (231155689653559393129969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-68969281575 : Int) * (-68969281575 : Int) * (231155689653559393129969 : Int) = (4756761800971634480625 : Int) * 480786532313 * 480786532313 := rfl
  have hBridge6 : (q11EdgeS002G013082F02LogY * q11EdgeS002G013082F02LogY) = N3.frac (4756761800971634480625) (231155689653559393129969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G013082F02LogY ^ 2) = (q11EdgeS002G013082F02LogY * q11EdgeS002G013082F02LogY) := pow_two q11EdgeS002G013082F02LogY
  have hBridge8 : (q11EdgeS002G013082F02LogY ^ 2) = N3.frac (4756761800971634480625) (231155689653559393129969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G013082F02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G013082F02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G013082F02LogH5_exact : hsum (q11EdgeS002G013082F02LogY ^ 2) 5 1 = q11EdgeS002G013082F02LogH5 := by
  have hBridge1 : q11EdgeS002G013082F02LogY = N3.frac (-68969281575) (480786532313) := rfl
  have hInt2 : (480786532313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (480786532313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (231155689653559393129969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-68969281575 : Int) * (-68969281575 : Int) * (231155689653559393129969 : Int) = (4756761800971634480625 : Int) * 480786532313 * 480786532313 := rfl
  have hBridge6 : (q11EdgeS002G013082F02LogY * q11EdgeS002G013082F02LogY) = N3.frac (4756761800971634480625) (231155689653559393129969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G013082F02LogY ^ 2) = (q11EdgeS002G013082F02LogY * q11EdgeS002G013082F02LogY) := pow_two q11EdgeS002G013082F02LogY
  have hBridge8 : (q11EdgeS002G013082F02LogY ^ 2) = N3.frac (4756761800971634480625) (231155689653559393129969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G013082F02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G013082F02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (231155689653559393129969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4756761800971634480625 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 231155689653559393129969 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G013082F02LogY ^ 2) * q11EdgeS002G013082F02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G013082F02LogY ^ 2) * q11EdgeS002G013082F02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G013082F02LogY ^ 2) * q11EdgeS002G013082F02LogH6)) = q11EdgeS002G013082F02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G013082F02LogY ^ 2) 5 0 q11EdgeS002G013082F02LogH6 q11EdgeS002G013082F02LogH5 q11EdgeS002G013082F02LogH6_exact hBridge32
theorem q11EdgeS002G013082F02LogH4_exact : hsum (q11EdgeS002G013082F02LogY ^ 2) 4 2 = q11EdgeS002G013082F02LogH4 := by
  have hBridge1 : q11EdgeS002G013082F02LogY = N3.frac (-68969281575) (480786532313) := rfl
  have hInt2 : (480786532313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (480786532313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (231155689653559393129969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-68969281575 : Int) * (-68969281575 : Int) * (231155689653559393129969 : Int) = (4756761800971634480625 : Int) * 480786532313 * 480786532313 := rfl
  have hBridge6 : (q11EdgeS002G013082F02LogY * q11EdgeS002G013082F02LogY) = N3.frac (4756761800971634480625) (231155689653559393129969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G013082F02LogY ^ 2) = (q11EdgeS002G013082F02LogY * q11EdgeS002G013082F02LogY) := pow_two q11EdgeS002G013082F02LogY
  have hBridge8 : (q11EdgeS002G013082F02LogY ^ 2) = N3.frac (4756761800971634480625) (231155689653559393129969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G013082F02LogH4 = N3.frac (2585523442397898034755284) (22884413275702379919866931) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G013082F02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (231155689653559393129969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2542712586189153324429659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4756761800971634480625 : Int) * (1 : Int) * (2542712586189153324429659 : Int) = (4756761800971634480625 : Int) * 231155689653559393129969 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G013082F02LogY ^ 2) * q11EdgeS002G013082F02LogH5) = N3.frac (4756761800971634480625) (2542712586189153324429659) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2542712586189153324429659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (22884413275702379919866931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2542712586189153324429659 + (4756761800971634480625 : Int) * 9) * (22884413275702379919866931 : Int) = (2585523442397898034755284 : Int) * 9 * 2542712586189153324429659 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G013082F02LogY ^ 2) * q11EdgeS002G013082F02LogH5)) = N3.frac (2585523442397898034755284) (22884413275702379919866931) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (22884413275702379919866931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (22884413275702379919866931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2585523442397898034755284 : Int) * 22884413275702379919866931 = (2585523442397898034755284 : Int) * 22884413275702379919866931 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G013082F02LogY ^ 2) * q11EdgeS002G013082F02LogH5)) = q11EdgeS002G013082F02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G013082F02LogY ^ 2) 4 1 q11EdgeS002G013082F02LogH5 q11EdgeS002G013082F02LogH4 q11EdgeS002G013082F02LogH5_exact hBridge32
theorem q11EdgeS002G013082F02LogH3_exact : hsum (q11EdgeS002G013082F02LogY ^ 2) 3 3 = q11EdgeS002G013082F02LogH3 := by
  have hBridge1 : q11EdgeS002G013082F02LogY = N3.frac (-68969281575) (480786532313) := rfl
  have hInt2 : (480786532313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (480786532313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (231155689653559393129969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-68969281575 : Int) * (-68969281575 : Int) * (231155689653559393129969 : Int) = (4756761800971634480625 : Int) * 480786532313 * 480786532313 := rfl
  have hBridge6 : (q11EdgeS002G013082F02LogY * q11EdgeS002G013082F02LogY) = N3.frac (4756761800971634480625) (231155689653559393129969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G013082F02LogY ^ 2) = (q11EdgeS002G013082F02LogY * q11EdgeS002G013082F02LogY) := pow_two q11EdgeS002G013082F02LogY
  have hBridge8 : (q11EdgeS002G013082F02LogY ^ 2) = N3.frac (4756761800971634480625) (231155689653559393129969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G013082F02LogH3 = N3.frac (597328151898473208934875328780048687879585418071) (4114337370159375210382267801348543529618497453997) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G013082F02LogH4 = N3.frac (2585523442397898034755284) (22884413275702379919866931) := rfl
  have hInt19 : (231155689653559393129969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (22884413275702379919866931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (587762481451339315768895400192649075659785350571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4756761800971634480625 : Int) * (2585523442397898034755284 : Int) * (587762481451339315768895400192649075659785350571 : Int) = (1366524349590556166568561226771373174257152500 : Int) * 231155689653559393129969 * 22884413275702379919866931 := rfl
  have hBridge23 : ((q11EdgeS002G013082F02LogY ^ 2) * q11EdgeS002G013082F02LogH4) = N3.frac (1366524349590556166568561226771373174257152500) (587762481451339315768895400192649075659785350571) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (587762481451339315768895400192649075659785350571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4114337370159375210382267801348543529618497453997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 587762481451339315768895400192649075659785350571 + (1366524349590556166568561226771373174257152500 : Int) * 7) * (4114337370159375210382267801348543529618497453997 : Int) = (597328151898473208934875328780048687879585418071 : Int) * 7 * 587762481451339315768895400192649075659785350571 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G013082F02LogY ^ 2) * q11EdgeS002G013082F02LogH4)) = N3.frac (597328151898473208934875328780048687879585418071) (4114337370159375210382267801348543529618497453997) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4114337370159375210382267801348543529618497453997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4114337370159375210382267801348543529618497453997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (597328151898473208934875328780048687879585418071 : Int) * 4114337370159375210382267801348543529618497453997 = (597328151898473208934875328780048687879585418071 : Int) * 4114337370159375210382267801348543529618497453997 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G013082F02LogY ^ 2) * q11EdgeS002G013082F02LogH4)) = q11EdgeS002G013082F02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G013082F02LogY ^ 2) 3 2 q11EdgeS002G013082F02LogH4 q11EdgeS002G013082F02LogH3 q11EdgeS002G013082F02LogH4_exact hBridge32
theorem q11EdgeS002G013082F02LogH2_exact : hsum (q11EdgeS002G013082F02LogY ^ 2) 2 4 = q11EdgeS002G013082F02LogH2 := by
  have hBridge1 : q11EdgeS002G013082F02LogY = N3.frac (-68969281575) (480786532313) := rfl
  have hInt2 : (480786532313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (480786532313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (231155689653559393129969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-68969281575 : Int) * (-68969281575 : Int) * (231155689653559393129969 : Int) = (4756761800971634480625 : Int) * 480786532313 * 480786532313 := rfl
  have hBridge6 : (q11EdgeS002G013082F02LogY * q11EdgeS002G013082F02LogY) = N3.frac (4756761800971634480625) (231155689653559393129969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G013082F02LogY ^ 2) = (q11EdgeS002G013082F02LogY * q11EdgeS002G013082F02LogY) := pow_two q11EdgeS002G013082F02LogY
  have hBridge8 : (q11EdgeS002G013082F02LogY ^ 2) = N3.frac (4756761800971634480625) (231155689653559393129969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G013082F02LogH2 = N3.frac (965259230944580448674833945301150242167297658839570191530449937291407968) (4755262461333011256693734782110818938332136703242169552701556197097680465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G013082F02LogH3 = N3.frac (597328151898473208934875328780048687879585418071) (4114337370159375210382267801348543529618497453997) := rfl
  have hInt19 : (231155689653559393129969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4114337370159375210382267801348543529618497453997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (951052492266602251338746956422163787666427340648433910540311239419536093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4756761800971634480625 : Int) * (597328151898473208934875328780048687879585418071 : Int) * (951052492266602251338746956422163787666427340648433910540311239419536093 : Int) = (2841347735595639467217397775797290900174063638227256198027739574374375 : Int) * 231155689653559393129969 * 4114337370159375210382267801348543529618497453997 := rfl
  have hBridge23 : ((q11EdgeS002G013082F02LogY ^ 2) * q11EdgeS002G013082F02LogH3) = N3.frac (2841347735595639467217397775797290900174063638227256198027739574374375) (951052492266602251338746956422163787666427340648433910540311239419536093) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (951052492266602251338746956422163787666427340648433910540311239419536093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4755262461333011256693734782110818938332136703242169552701556197097680465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 951052492266602251338746956422163787666427340648433910540311239419536093 + (2841347735595639467217397775797290900174063638227256198027739574374375 : Int) * 5) * (4755262461333011256693734782110818938332136703242169552701556197097680465 : Int) = (965259230944580448674833945301150242167297658839570191530449937291407968 : Int) * 5 * 951052492266602251338746956422163787666427340648433910540311239419536093 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G013082F02LogY ^ 2) * q11EdgeS002G013082F02LogH3)) = N3.frac (965259230944580448674833945301150242167297658839570191530449937291407968) (4755262461333011256693734782110818938332136703242169552701556197097680465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4755262461333011256693734782110818938332136703242169552701556197097680465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4755262461333011256693734782110818938332136703242169552701556197097680465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (965259230944580448674833945301150242167297658839570191530449937291407968 : Int) * 4755262461333011256693734782110818938332136703242169552701556197097680465 = (965259230944580448674833945301150242167297658839570191530449937291407968 : Int) * 4755262461333011256693734782110818938332136703242169552701556197097680465 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G013082F02LogY ^ 2) * q11EdgeS002G013082F02LogH3)) = q11EdgeS002G013082F02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G013082F02LogY ^ 2) 2 3 q11EdgeS002G013082F02LogH3 q11EdgeS002G013082F02LogH2 q11EdgeS002G013082F02LogH3_exact hBridge32
theorem q11EdgeS002G013082F02LogH1_exact : hsum (q11EdgeS002G013082F02LogY ^ 2) 1 5 = q11EdgeS002G013082F02LogH1 := by
  have hBridge1 : q11EdgeS002G013082F02LogY = N3.frac (-68969281575) (480786532313) := rfl
  have hInt2 : (480786532313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (480786532313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (231155689653559393129969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-68969281575 : Int) * (-68969281575 : Int) * (231155689653559393129969 : Int) = (4756761800971634480625 : Int) * 480786532313 * 480786532313 := rfl
  have hBridge6 : (q11EdgeS002G013082F02LogY * q11EdgeS002G013082F02LogY) = N3.frac (4756761800971634480625) (231155689653559393129969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G013082F02LogY ^ 2) = (q11EdgeS002G013082F02LogY * q11EdgeS002G013082F02LogY) := pow_two q11EdgeS002G013082F02LogY
  have hBridge8 : (q11EdgeS002G013082F02LogY ^ 2) = N3.frac (4756761800971634480625) (231155689653559393129969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G013082F02LogH1 = N3.frac (222596099689298367185750709084056273063766906181646280944280850045604899456360903798946835443117) (659523584239868714332992984099603514298985402267329375741767784497635744668719409276367706413351) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G013082F02LogH2 = N3.frac (965259230944580448674833945301150242167297658839570191530449937291407968) (4755262461333011256693734782110818938332136703242169552701556197097680465) := rfl
  have hInt19 : (231155689653559393129969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4755262461333011256693734782110818938332136703242169552701556197097680465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (219841194746622904777664328033201171432995134089109791913922594832545248222906469758789235471117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4756761800971634480625 : Int) * (965259230944580448674833945301150242167297658839570191530449937291407968 : Int) * (219841194746622904777664328033201171432995134089109791913922594832545248222906469758789235471117 : Int) = (918301647558487469362127016951700543590590697512163010119418404353217077818144680052533324000 : Int) * 231155689653559393129969 * 4755262461333011256693734782110818938332136703242169552701556197097680465 := rfl
  have hBridge23 : ((q11EdgeS002G013082F02LogY ^ 2) * q11EdgeS002G013082F02LogH2) = N3.frac (918301647558487469362127016951700543590590697512163010119418404353217077818144680052533324000) (219841194746622904777664328033201171432995134089109791913922594832545248222906469758789235471117) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (219841194746622904777664328033201171432995134089109791913922594832545248222906469758789235471117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (659523584239868714332992984099603514298985402267329375741767784497635744668719409276367706413351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 219841194746622904777664328033201171432995134089109791913922594832545248222906469758789235471117 + (918301647558487469362127016951700543590590697512163010119418404353217077818144680052533324000 : Int) * 3) * (659523584239868714332992984099603514298985402267329375741767784497635744668719409276367706413351 : Int) = (222596099689298367185750709084056273063766906181646280944280850045604899456360903798946835443117 : Int) * 3 * 219841194746622904777664328033201171432995134089109791913922594832545248222906469758789235471117 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G013082F02LogY ^ 2) * q11EdgeS002G013082F02LogH2)) = N3.frac (222596099689298367185750709084056273063766906181646280944280850045604899456360903798946835443117) (659523584239868714332992984099603514298985402267329375741767784497635744668719409276367706413351) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (659523584239868714332992984099603514298985402267329375741767784497635744668719409276367706413351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (659523584239868714332992984099603514298985402267329375741767784497635744668719409276367706413351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (222596099689298367185750709084056273063766906181646280944280850045604899456360903798946835443117 : Int) * 659523584239868714332992984099603514298985402267329375741767784497635744668719409276367706413351 = (222596099689298367185750709084056273063766906181646280944280850045604899456360903798946835443117 : Int) * 659523584239868714332992984099603514298985402267329375741767784497635744668719409276367706413351 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G013082F02LogY ^ 2) * q11EdgeS002G013082F02LogH2)) = q11EdgeS002G013082F02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G013082F02LogY ^ 2) 1 4 q11EdgeS002G013082F02LogH2 q11EdgeS002G013082F02LogH1 q11EdgeS002G013082F02LogH2_exact hBridge32
theorem q11EdgeS002G013082F02LogH0_exact : hsum (q11EdgeS002G013082F02LogY ^ 2) 0 6 = q11EdgeS002G013082F02LogH0 := by
  have hBridge1 : q11EdgeS002G013082F02LogY = N3.frac (-68969281575) (480786532313) := rfl
  have hInt2 : (480786532313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (480786532313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (231155689653559393129969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-68969281575 : Int) * (-68969281575 : Int) * (231155689653559393129969 : Int) = (4756761800971634480625 : Int) * 480786532313 * 480786532313 := rfl
  have hBridge6 : (q11EdgeS002G013082F02LogY * q11EdgeS002G013082F02LogY) = N3.frac (4756761800971634480625) (231155689653559393129969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G013082F02LogY ^ 2) = (q11EdgeS002G013082F02LogY * q11EdgeS002G013082F02LogY) := pow_two q11EdgeS002G013082F02LogY
  have hBridge8 : (q11EdgeS002G013082F02LogY ^ 2) = N3.frac (4756761800971634480625) (231155689653559393129969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G013082F02LogH0 = N3.frac (51170488527267185263146689117035941923675106676058466145617117551252313283620803113789257888280019957599827139601974748) (50817542985918075800632584243647562156381204052799924403716554197231906349645785401038743968719369852130373696926605373) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G013082F02LogH1 = N3.frac (222596099689298367185750709084056273063766906181646280944280850045604899456360903798946835443117) (659523584239868714332992984099603514298985402267329375741767784497635744668719409276367706413351) := rfl
  have hInt19 : (231155689653559393129969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (659523584239868714332992984099603514298985402267329375741767784497635744668719409276367706413351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (50817542985918075800632584243647562156381204052799924403716554197231906349645785401038743968719369852130373696926605373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4756761800971634480625 : Int) * (222596099689298367185750709084056273063766906181646280944280850045604899456360903798946835443117 : Int) * (50817542985918075800632584243647562156381204052799924403716554197231906349645785401038743968719369852130373696926605373 : Int) = (352945541349109462514104873388379767293902623258541741900563354020406933975017712750513919560650105469453442675369375 : Int) * 231155689653559393129969 * 659523584239868714332992984099603514298985402267329375741767784497635744668719409276367706413351 := rfl
  have hBridge23 : ((q11EdgeS002G013082F02LogY ^ 2) * q11EdgeS002G013082F02LogH1) = N3.frac (352945541349109462514104873388379767293902623258541741900563354020406933975017712750513919560650105469453442675369375) (50817542985918075800632584243647562156381204052799924403716554197231906349645785401038743968719369852130373696926605373) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (50817542985918075800632584243647562156381204052799924403716554197231906349645785401038743968719369852130373696926605373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (50817542985918075800632584243647562156381204052799924403716554197231906349645785401038743968719369852130373696926605373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 50817542985918075800632584243647562156381204052799924403716554197231906349645785401038743968719369852130373696926605373 + (352945541349109462514104873388379767293902623258541741900563354020406933975017712750513919560650105469453442675369375 : Int) * 1) * (50817542985918075800632584243647562156381204052799924403716554197231906349645785401038743968719369852130373696926605373 : Int) = (51170488527267185263146689117035941923675106676058466145617117551252313283620803113789257888280019957599827139601974748 : Int) * 1 * 50817542985918075800632584243647562156381204052799924403716554197231906349645785401038743968719369852130373696926605373 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G013082F02LogY ^ 2) * q11EdgeS002G013082F02LogH1)) = N3.frac (51170488527267185263146689117035941923675106676058466145617117551252313283620803113789257888280019957599827139601974748) (50817542985918075800632584243647562156381204052799924403716554197231906349645785401038743968719369852130373696926605373) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (50817542985918075800632584243647562156381204052799924403716554197231906349645785401038743968719369852130373696926605373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (50817542985918075800632584243647562156381204052799924403716554197231906349645785401038743968719369852130373696926605373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (51170488527267185263146689117035941923675106676058466145617117551252313283620803113789257888280019957599827139601974748 : Int) * 50817542985918075800632584243647562156381204052799924403716554197231906349645785401038743968719369852130373696926605373 = (51170488527267185263146689117035941923675106676058466145617117551252313283620803113789257888280019957599827139601974748 : Int) * 50817542985918075800632584243647562156381204052799924403716554197231906349645785401038743968719369852130373696926605373 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G013082F02LogY ^ 2) * q11EdgeS002G013082F02LogH1)) = q11EdgeS002G013082F02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G013082F02LogY ^ 2) 0 5 q11EdgeS002G013082F02LogH1 q11EdgeS002G013082F02LogH0 q11EdgeS002G013082F02LogH1_exact hBridge32
theorem q11EdgeS002G013082F02LogP0_exact : (q11EdgeS002G013082F02LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G013082F02LogP0 := by
  have hBridge1 : q11EdgeS002G013082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G013082F02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G013082F02LogP1_exact : (q11EdgeS002G013082F02LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G013082F02LogP1 := by
  have hBridge1 : q11EdgeS002G013082F02LogP1 = N3.frac (4756761800971634480625) (231155689653559393129969) := rfl
  have hBridge2 : q11EdgeS002G013082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G013082F02LogY = N3.frac (-68969281575) (480786532313) := rfl
  have hInt4 : (480786532313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (480786532313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (231155689653559393129969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-68969281575 : Int) * (-68969281575 : Int) * (231155689653559393129969 : Int) = (4756761800971634480625 : Int) * 480786532313 * 480786532313 := rfl
  have hBridge8 : (q11EdgeS002G013082F02LogY * q11EdgeS002G013082F02LogY) = N3.frac (4756761800971634480625) (231155689653559393129969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G013082F02LogY ^ 2) = (q11EdgeS002G013082F02LogY * q11EdgeS002G013082F02LogY) := pow_two q11EdgeS002G013082F02LogY
  have hBridge10 : (q11EdgeS002G013082F02LogY ^ 2) = N3.frac (4756761800971634480625) (231155689653559393129969) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (231155689653559393129969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (231155689653559393129969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (4756761800971634480625 : Int) * (231155689653559393129969 : Int) = (4756761800971634480625 : Int) * 1 * 231155689653559393129969 := rfl
  have hBridge15 : (q11EdgeS002G013082F02LogP0 * (q11EdgeS002G013082F02LogY ^ 2)) = N3.frac (4756761800971634480625) (231155689653559393129969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (231155689653559393129969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (231155689653559393129969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4756761800971634480625 : Int) * 231155689653559393129969 = (4756761800971634480625 : Int) * 231155689653559393129969 := rfl
  have hBridge19 : (q11EdgeS002G013082F02LogP0 * (q11EdgeS002G013082F02LogY ^ 2)) = q11EdgeS002G013082F02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G013082F02LogY ^ 2) 0 q11EdgeS002G013082F02LogP0 q11EdgeS002G013082F02LogP1 q11EdgeS002G013082F02LogP0_exact hBridge19
theorem q11EdgeS002G013082F02LogP2_exact : (q11EdgeS002G013082F02LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G013082F02LogP2 := by
  have hBridge1 : q11EdgeS002G013082F02LogP2 = N3.frac (22626782831182907562943753813939413500390625) (53432952859212665069899581835695370514525940961) := rfl
  have hBridge2 : q11EdgeS002G013082F02LogP1 = N3.frac (4756761800971634480625) (231155689653559393129969) := rfl
  have hBridge3 : q11EdgeS002G013082F02LogY = N3.frac (-68969281575) (480786532313) := rfl
  have hInt4 : (480786532313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (480786532313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (231155689653559393129969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-68969281575 : Int) * (-68969281575 : Int) * (231155689653559393129969 : Int) = (4756761800971634480625 : Int) * 480786532313 * 480786532313 := rfl
  have hBridge8 : (q11EdgeS002G013082F02LogY * q11EdgeS002G013082F02LogY) = N3.frac (4756761800971634480625) (231155689653559393129969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G013082F02LogY ^ 2) = (q11EdgeS002G013082F02LogY * q11EdgeS002G013082F02LogY) := pow_two q11EdgeS002G013082F02LogY
  have hBridge10 : (q11EdgeS002G013082F02LogY ^ 2) = N3.frac (4756761800971634480625) (231155689653559393129969) := hBridge9.trans hBridge8
  have hInt11 : (231155689653559393129969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (231155689653559393129969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (53432952859212665069899581835695370514525940961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4756761800971634480625 : Int) * (4756761800971634480625 : Int) * (53432952859212665069899581835695370514525940961 : Int) = (22626782831182907562943753813939413500390625 : Int) * 231155689653559393129969 * 231155689653559393129969 := rfl
  have hBridge15 : (q11EdgeS002G013082F02LogP1 * (q11EdgeS002G013082F02LogY ^ 2)) = N3.frac (22626782831182907562943753813939413500390625) (53432952859212665069899581835695370514525940961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (53432952859212665069899581835695370514525940961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (53432952859212665069899581835695370514525940961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (22626782831182907562943753813939413500390625 : Int) * 53432952859212665069899581835695370514525940961 = (22626782831182907562943753813939413500390625 : Int) * 53432952859212665069899581835695370514525940961 := rfl
  have hBridge19 : (q11EdgeS002G013082F02LogP1 * (q11EdgeS002G013082F02LogY ^ 2)) = q11EdgeS002G013082F02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G013082F02LogY ^ 2) 1 q11EdgeS002G013082F02LogP1 q11EdgeS002G013082F02LogP2 q11EdgeS002G013082F02LogP1_exact hBridge19
theorem q11EdgeS002G013082F02LogP3_exact : (q11EdgeS002G013082F02LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G013082F02LogP3 := by
  have hBridge1 : q11EdgeS002G013082F02LogP3 = N3.frac (107630216250251665892733015135049548386157294999794158156494140625) (12351331068397431835568142291196932307356199229200440396627418693760209) := rfl
  have hBridge2 : q11EdgeS002G013082F02LogP2 = N3.frac (22626782831182907562943753813939413500390625) (53432952859212665069899581835695370514525940961) := rfl
  have hBridge3 : q11EdgeS002G013082F02LogY = N3.frac (-68969281575) (480786532313) := rfl
  have hInt4 : (480786532313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (480786532313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (231155689653559393129969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-68969281575 : Int) * (-68969281575 : Int) * (231155689653559393129969 : Int) = (4756761800971634480625 : Int) * 480786532313 * 480786532313 := rfl
  have hBridge8 : (q11EdgeS002G013082F02LogY * q11EdgeS002G013082F02LogY) = N3.frac (4756761800971634480625) (231155689653559393129969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G013082F02LogY ^ 2) = (q11EdgeS002G013082F02LogY * q11EdgeS002G013082F02LogY) := pow_two q11EdgeS002G013082F02LogY
  have hBridge10 : (q11EdgeS002G013082F02LogY ^ 2) = N3.frac (4756761800971634480625) (231155689653559393129969) := hBridge9.trans hBridge8
  have hInt11 : (53432952859212665069899581835695370514525940961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (231155689653559393129969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (12351331068397431835568142291196932307356199229200440396627418693760209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (22626782831182907562943753813939413500390625 : Int) * (4756761800971634480625 : Int) * (12351331068397431835568142291196932307356199229200440396627418693760209 : Int) = (107630216250251665892733015135049548386157294999794158156494140625 : Int) * 53432952859212665069899581835695370514525940961 * 231155689653559393129969 := rfl
  have hBridge15 : (q11EdgeS002G013082F02LogP2 * (q11EdgeS002G013082F02LogY ^ 2)) = N3.frac (107630216250251665892733015135049548386157294999794158156494140625) (12351331068397431835568142291196932307356199229200440396627418693760209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (12351331068397431835568142291196932307356199229200440396627418693760209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (12351331068397431835568142291196932307356199229200440396627418693760209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (107630216250251665892733015135049548386157294999794158156494140625 : Int) * 12351331068397431835568142291196932307356199229200440396627418693760209 = (107630216250251665892733015135049548386157294999794158156494140625 : Int) * 12351331068397431835568142291196932307356199229200440396627418693760209 := rfl
  have hBridge19 : (q11EdgeS002G013082F02LogP2 * (q11EdgeS002G013082F02LogY ^ 2)) = q11EdgeS002G013082F02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G013082F02LogY ^ 2) 2 q11EdgeS002G013082F02LogP2 q11EdgeS002G013082F02LogP3 q11EdgeS002G013082F02LogP2_exact hBridge19
theorem q11EdgeS002G013082F02LogP4_exact : (q11EdgeS002G013082F02LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G013082F02LogP4 := by
  have hBridge1 : q11EdgeS002G013082F02LogP4 = N3.frac (511971301289513593970785016408452202993058801826176609648649656391122416797027587890625) (2855080451254842919190445818613002226402534208949477817063929803020068158739045061802457603521) := rfl
  have hBridge2 : q11EdgeS002G013082F02LogP3 = N3.frac (107630216250251665892733015135049548386157294999794158156494140625) (12351331068397431835568142291196932307356199229200440396627418693760209) := rfl
  have hBridge3 : q11EdgeS002G013082F02LogY = N3.frac (-68969281575) (480786532313) := rfl
  have hInt4 : (480786532313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (480786532313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (231155689653559393129969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-68969281575 : Int) * (-68969281575 : Int) * (231155689653559393129969 : Int) = (4756761800971634480625 : Int) * 480786532313 * 480786532313 := rfl
  have hBridge8 : (q11EdgeS002G013082F02LogY * q11EdgeS002G013082F02LogY) = N3.frac (4756761800971634480625) (231155689653559393129969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G013082F02LogY ^ 2) = (q11EdgeS002G013082F02LogY * q11EdgeS002G013082F02LogY) := pow_two q11EdgeS002G013082F02LogY
  have hBridge10 : (q11EdgeS002G013082F02LogY ^ 2) = N3.frac (4756761800971634480625) (231155689653559393129969) := hBridge9.trans hBridge8
  have hInt11 : (12351331068397431835568142291196932307356199229200440396627418693760209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (231155689653559393129969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2855080451254842919190445818613002226402534208949477817063929803020068158739045061802457603521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (107630216250251665892733015135049548386157294999794158156494140625 : Int) * (4756761800971634480625 : Int) * (2855080451254842919190445818613002226402534208949477817063929803020068158739045061802457603521 : Int) = (511971301289513593970785016408452202993058801826176609648649656391122416797027587890625 : Int) * 12351331068397431835568142291196932307356199229200440396627418693760209 * 231155689653559393129969 := rfl
  have hBridge15 : (q11EdgeS002G013082F02LogP3 * (q11EdgeS002G013082F02LogY ^ 2)) = N3.frac (511971301289513593970785016408452202993058801826176609648649656391122416797027587890625) (2855080451254842919190445818613002226402534208949477817063929803020068158739045061802457603521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2855080451254842919190445818613002226402534208949477817063929803020068158739045061802457603521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2855080451254842919190445818613002226402534208949477817063929803020068158739045061802457603521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (511971301289513593970785016408452202993058801826176609648649656391122416797027587890625 : Int) * 2855080451254842919190445818613002226402534208949477817063929803020068158739045061802457603521 = (511971301289513593970785016408452202993058801826176609648649656391122416797027587890625 : Int) * 2855080451254842919190445818613002226402534208949477817063929803020068158739045061802457603521 := rfl
  have hBridge19 : (q11EdgeS002G013082F02LogP3 * (q11EdgeS002G013082F02LogY ^ 2)) = q11EdgeS002G013082F02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G013082F02LogY ^ 2) 3 q11EdgeS002G013082F02LogP3 q11EdgeS002G013082F02LogP4 q11EdgeS002G013082F02LogP3_exact hBridge19
theorem q11EdgeS002G013082F02LogP5_exact : (q11EdgeS002G013082F02LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G013082F02LogP5 := by
  have hBridge1 : q11EdgeS002G013082F02LogP5 = N3.frac (2435325529167697973804282415700779467164786332795824896222670018749906043963952124929642254528903961181640625) (659968090726208776631592003164254053978976676010388628619695509054959822722672537675827843749602205871823035025020849) := rfl
  have hBridge2 : q11EdgeS002G013082F02LogP4 = N3.frac (511971301289513593970785016408452202993058801826176609648649656391122416797027587890625) (2855080451254842919190445818613002226402534208949477817063929803020068158739045061802457603521) := rfl
  have hBridge3 : q11EdgeS002G013082F02LogY = N3.frac (-68969281575) (480786532313) := rfl
  have hInt4 : (480786532313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (480786532313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (231155689653559393129969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-68969281575 : Int) * (-68969281575 : Int) * (231155689653559393129969 : Int) = (4756761800971634480625 : Int) * 480786532313 * 480786532313 := rfl
  have hBridge8 : (q11EdgeS002G013082F02LogY * q11EdgeS002G013082F02LogY) = N3.frac (4756761800971634480625) (231155689653559393129969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G013082F02LogY ^ 2) = (q11EdgeS002G013082F02LogY * q11EdgeS002G013082F02LogY) := pow_two q11EdgeS002G013082F02LogY
  have hBridge10 : (q11EdgeS002G013082F02LogY ^ 2) = N3.frac (4756761800971634480625) (231155689653559393129969) := hBridge9.trans hBridge8
  have hInt11 : (2855080451254842919190445818613002226402534208949477817063929803020068158739045061802457603521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (231155689653559393129969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (659968090726208776631592003164254053978976676010388628619695509054959822722672537675827843749602205871823035025020849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (511971301289513593970785016408452202993058801826176609648649656391122416797027587890625 : Int) * (4756761800971634480625 : Int) * (659968090726208776631592003164254053978976676010388628619695509054959822722672537675827843749602205871823035025020849 : Int) = (2435325529167697973804282415700779467164786332795824896222670018749906043963952124929642254528903961181640625 : Int) * 2855080451254842919190445818613002226402534208949477817063929803020068158739045061802457603521 * 231155689653559393129969 := rfl
  have hBridge15 : (q11EdgeS002G013082F02LogP4 * (q11EdgeS002G013082F02LogY ^ 2)) = N3.frac (2435325529167697973804282415700779467164786332795824896222670018749906043963952124929642254528903961181640625) (659968090726208776631592003164254053978976676010388628619695509054959822722672537675827843749602205871823035025020849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (659968090726208776631592003164254053978976676010388628619695509054959822722672537675827843749602205871823035025020849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (659968090726208776631592003164254053978976676010388628619695509054959822722672537675827843749602205871823035025020849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2435325529167697973804282415700779467164786332795824896222670018749906043963952124929642254528903961181640625 : Int) * 659968090726208776631592003164254053978976676010388628619695509054959822722672537675827843749602205871823035025020849 = (2435325529167697973804282415700779467164786332795824896222670018749906043963952124929642254528903961181640625 : Int) * 659968090726208776631592003164254053978976676010388628619695509054959822722672537675827843749602205871823035025020849 := rfl
  have hBridge19 : (q11EdgeS002G013082F02LogP4 * (q11EdgeS002G013082F02LogY ^ 2)) = q11EdgeS002G013082F02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G013082F02LogY ^ 2) 4 q11EdgeS002G013082F02LogP4 q11EdgeS002G013082F02LogP5 q11EdgeS002G013082F02LogP4_exact hBridge19
theorem q11EdgeS002G013082F02LogP6_exact : (q11EdgeS002G013082F02LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G013082F02LogP6 := by
  have hBridge1 : q11EdgeS002G013082F02LogP6 = N3.frac (11584263450075937771415270780721376800014057135991588475596130766404595331535672015688613003137345425063756640701353549957275390625) (152555379161159644980288078688533808720268884933655320882451707784989801104635977362215988127950344756899630032621574259285294923951591723681) := rfl
  have hBridge2 : q11EdgeS002G013082F02LogP5 = N3.frac (2435325529167697973804282415700779467164786332795824896222670018749906043963952124929642254528903961181640625) (659968090726208776631592003164254053978976676010388628619695509054959822722672537675827843749602205871823035025020849) := rfl
  have hBridge3 : q11EdgeS002G013082F02LogY = N3.frac (-68969281575) (480786532313) := rfl
  have hInt4 : (480786532313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (480786532313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (231155689653559393129969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-68969281575 : Int) * (-68969281575 : Int) * (231155689653559393129969 : Int) = (4756761800971634480625 : Int) * 480786532313 * 480786532313 := rfl
  have hBridge8 : (q11EdgeS002G013082F02LogY * q11EdgeS002G013082F02LogY) = N3.frac (4756761800971634480625) (231155689653559393129969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G013082F02LogY ^ 2) = (q11EdgeS002G013082F02LogY * q11EdgeS002G013082F02LogY) := pow_two q11EdgeS002G013082F02LogY
  have hBridge10 : (q11EdgeS002G013082F02LogY ^ 2) = N3.frac (4756761800971634480625) (231155689653559393129969) := hBridge9.trans hBridge8
  have hInt11 : (659968090726208776631592003164254053978976676010388628619695509054959822722672537675827843749602205871823035025020849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (231155689653559393129969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (152555379161159644980288078688533808720268884933655320882451707784989801104635977362215988127950344756899630032621574259285294923951591723681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2435325529167697973804282415700779467164786332795824896222670018749906043963952124929642254528903961181640625 : Int) * (4756761800971634480625 : Int) * (152555379161159644980288078688533808720268884933655320882451707784989801104635977362215988127950344756899630032621574259285294923951591723681 : Int) = (11584263450075937771415270780721376800014057135991588475596130766404595331535672015688613003137345425063756640701353549957275390625 : Int) * 659968090726208776631592003164254053978976676010388628619695509054959822722672537675827843749602205871823035025020849 * 231155689653559393129969 := rfl
  have hBridge15 : (q11EdgeS002G013082F02LogP5 * (q11EdgeS002G013082F02LogY ^ 2)) = N3.frac (11584263450075937771415270780721376800014057135991588475596130766404595331535672015688613003137345425063756640701353549957275390625) (152555379161159644980288078688533808720268884933655320882451707784989801104635977362215988127950344756899630032621574259285294923951591723681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (152555379161159644980288078688533808720268884933655320882451707784989801104635977362215988127950344756899630032621574259285294923951591723681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (152555379161159644980288078688533808720268884933655320882451707784989801104635977362215988127950344756899630032621574259285294923951591723681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (11584263450075937771415270780721376800014057135991588475596130766404595331535672015688613003137345425063756640701353549957275390625 : Int) * 152555379161159644980288078688533808720268884933655320882451707784989801104635977362215988127950344756899630032621574259285294923951591723681 = (11584263450075937771415270780721376800014057135991588475596130766404595331535672015688613003137345425063756640701353549957275390625 : Int) * 152555379161159644980288078688533808720268884933655320882451707784989801104635977362215988127950344756899630032621574259285294923951591723681 := rfl
  have hBridge19 : (q11EdgeS002G013082F02LogP5 * (q11EdgeS002G013082F02LogY ^ 2)) = q11EdgeS002G013082F02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G013082F02LogY ^ 2) 5 q11EdgeS002G013082F02LogP5 q11EdgeS002G013082F02LogP6 q11EdgeS002G013082F02LogP5_exact hBridge19
def q11EdgeS002G013082F02LogPositive : QI := ⟨((3492974039837 : Rat) / 1099511627776), ((218310877493 : Rat) / 68719476736)⟩
theorem q11EdgeS002G013082F02LogPositive_exact : logPos q11EdgeS002G013082F02LogArgument q11EdgeS002G013082F02LogK = q11EdgeS002G013082F02LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G013082F02LogArgument q11EdgeS002G013082F02LogK q11EdgeS002G013082F02LogDown q11EdgeS002G013082F02LogUp q11EdgeS002G013082F02LogY q11EdgeS002G013082F02LogH0 q11EdgeS002G013082F02LogP6 q11EdgeS002G013082F02LogPositive
    q11EdgeS002G013082F02LogDown_exact q11EdgeS002G013082F02LogUp_exact q11EdgeS002G013082F02LogY_exact q11EdgeS002G013082F02LogH0_exact q11EdgeS002G013082F02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G013082F02LogDown = N3.frac (205908625369) (274877906944) := rfl
  have hBridge5 : q11EdgeS002G013082F02LogUp = N3.frac (823634501477) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G013082F02LogY = N3.frac (-68969281575) (480786532313) := rfl
  have hBridge7 : q11EdgeS002G013082F02LogH0 = N3.frac (51170488527267185263146689117035941923675106676058466145617117551252313283620803113789257888280019957599827139601974748) (50817542985918075800632584243647562156381204052799924403716554197231906349645785401038743968719369852130373696926605373) := rfl
  have hBridge8 : q11EdgeS002G013082F02LogP6 = N3.frac (11584263450075937771415270780721376800014057135991588475596130766404595331535672015688613003137345425063756640701353549957275390625) (152555379161159644980288078688533808720268884933655320882451707784989801104635977362215988127950344756899630032621574259285294923951591723681) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (205908625369 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 205908625368 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G013082F02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (480786532313 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 480786532312 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-68969281575 : Int) * 1 < (0 : Int) * 480786532313 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 68969281574 rfl
  have hBridge16 : q11EdgeS002G013082F02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G013082F02LogY) = N3.frac (68969281575) (480786532313) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-68969281575) (480786532313))
  have hInt18 : (480786532313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (50817542985918075800632584243647562156381204052799924403716554197231906349645785401038743968719369852130373696926605373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (24432390272866367454891621310299153307682647721477337412451426341840453717328563278820777740881629174640277945326168622955263917749 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-68969281575 : Int) * (51170488527267185263146689117035941923675106676058466145617117551252313283620803113789257888280019957599827139601974748 : Int) * (24432390272866367454891621310299153307682647721477337412451426341840453717328563278820777740881629174640277945326168622955263917749 : Int) = (-3529191831567397565671654472241840007929295591159238662759671932532195288728156005482568092507074588902322039162535429820851668100 : Int) * 480786532313 * 50817542985918075800632584243647562156381204052799924403716554197231906349645785401038743968719369852130373696926605373 := rfl
  have hBridge22 : (q11EdgeS002G013082F02LogY * q11EdgeS002G013082F02LogH0) = N3.frac (-3529191831567397565671654472241840007929295591159238662759671932532195288728156005482568092507074588902322039162535429820851668100) (24432390272866367454891621310299153307682647721477337412451426341840453717328563278820777740881629174640277945326168622955263917749) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (24432390272866367454891621310299153307682647721477337412451426341840453717328563278820777740881629174640277945326168622955263917749 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (24432390272866367454891621310299153307682647721477337412451426341840453717328563278820777740881629174640277945326168622955263917749 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-3529191831567397565671654472241840007929295591159238662759671932532195288728156005482568092507074588902322039162535429820851668100 : Int) * (24432390272866367454891621310299153307682647721477337412451426341840453717328563278820777740881629174640277945326168622955263917749 : Int) = (-7058383663134795131343308944483680015858591182318477325519343865064390577456312010965136185014149177804644078325070859641703336200 : Int) * 1 * 24432390272866367454891621310299153307682647721477337412451426341840453717328563278820777740881629174640277945326168622955263917749 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G013082F02LogY * q11EdgeS002G013082F02LogH0)) = N3.frac (-7058383663134795131343308944483680015858591182318477325519343865064390577456312010965136185014149177804644078325070859641703336200) (24432390272866367454891621310299153307682647721477337412451426341840453717328563278820777740881629174640277945326168622955263917749) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (480786532313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (152555379161159644980288078688533808720268884933655320882451707784989801104635977362215988127950344756899630032621574259285294923951591723681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (73346571732588848485866882592433446688880517424203352794655251679630032665169508424161393681364022807922614104376757756712798488240186831905338473804153 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (68969281575 : Int) * (11584263450075937771415270780721376800014057135991588475596130766404595331535672015688613003137345425063756640701353549957275390625 : Int) * (73346571732588848485866882592433446688880517424203352794655251679630032665169508424161393681364022807922614104376757756712798488240186831905338473804153 : Int) = (798958327727268307288917796730442718141841970570341932404914558808679085794614240406875767734585935019260294079807758470629155635833740234375 : Int) * 480786532313 * 152555379161159644980288078688533808720268884933655320882451707784989801104635977362215988127950344756899630032621574259285294923951591723681 := rfl
  have hBridge32 : ((-q11EdgeS002G013082F02LogY) * q11EdgeS002G013082F02LogP6) = N3.frac (798958327727268307288917796730442718141841970570341932404914558808679085794614240406875767734585935019260294079807758470629155635833740234375) (73346571732588848485866882592433446688880517424203352794655251679630032665169508424161393681364022807922614104376757756712798488240186831905338473804153) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (480786532313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (480786532313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (231155689653559393129969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-68969281575 : Int) * (-68969281575 : Int) * (231155689653559393129969 : Int) = (4756761800971634480625 : Int) * 480786532313 * 480786532313 := rfl
  have hBridge37 : (q11EdgeS002G013082F02LogY * q11EdgeS002G013082F02LogY) = N3.frac (4756761800971634480625) (231155689653559393129969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G013082F02LogY ^ 2) = (q11EdgeS002G013082F02LogY * q11EdgeS002G013082F02LogY) := pow_two q11EdgeS002G013082F02LogY
  have hBridge39 : (q11EdgeS002G013082F02LogY ^ 2) = N3.frac (4756761800971634480625) (231155689653559393129969) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (231155689653559393129969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (231155689653559393129969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 231155689653559393129969 - (4756761800971634480625 : Int) * 1) * (231155689653559393129969 : Int) = (226398927852587758649344 : Int) * 1 * 231155689653559393129969 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G013082F02LogY ^ 2)) = N3.frac (226398927852587758649344) (231155689653559393129969) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (73346571732588848485866882592433446688880517424203352794655251679630032665169508424161393681364022807922614104376757756712798488240186831905338473804153 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (231155689653559393129969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (71837233281207008667069538405927459901687982813919353854259897633229571171936377244838948048272977282956192215228505012184943468642094695573755975958528 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (226398927852587758649344 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (798958327727268307288917796730442718141841970570341932404914558808679085794614240406875767734585935019260294079807758470629155635833740234375 : Int) * 231155689653559393129969 * (71837233281207008667069538405927459901687982813919353854259897633229571171936377244838948048272977282956192215228505012184943468642094695573755975958528 : Int) = (798958327727268307288917796730442718141841970570341932404914558808679085794614240406875767734585935019260294079807758470629155635833740234375 : Int) * 73346571732588848485866882592433446688880517424203352794655251679630032665169508424161393681364022807922614104376757756712798488240186831905338473804153 * (226398927852587758649344 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G013082F02LogY) * q11EdgeS002G013082F02LogP6) / ((1 : Rat) - (q11EdgeS002G013082F02LogY ^ 2))) = N3.frac (798958327727268307288917796730442718141841970570341932404914558808679085794614240406875767734585935019260294079807758470629155635833740234375) (71837233281207008667069538405927459901687982813919353854259897633229571171936377244838948048272977282956192215228505012184943468642094695573755975958528) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (71837233281207008667069538405927459901687982813919353854259897633229571171936377244838948048272977282956192215228505012184943468642094695573755975958528 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (35918616640603504333534769202963729950843991406959676927129948816614785585968188622419474024136488641478096107614252506092471734321047347786877987979264 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (798958327727268307288917796730442718141841970570341932404914558808679085794614240406875767734585935019260294079807758470629155635833740234375 : Int) * (35918616640603504333534769202963729950843991406959676927129948816614785585968188622419474024136488641478096107614252506092471734321047347786877987979264 : Int) = (798958327727268307288917796730442718141841970570341932404914558808679085794614240406875767734585935019260294079807758470629155635833740234375 : Int) * 1 * 71837233281207008667069538405927459901687982813919353854259897633229571171936377244838948048272977282956192215228505012184943468642094695573755975958528 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G013082F02LogY) * q11EdgeS002G013082F02LogP6) / ((1 : Rat) - (q11EdgeS002G013082F02LogY ^ 2)))) = N3.frac (798958327727268307288917796730442718141841970570341932404914558808679085794614240406875767734585935019260294079807758470629155635833740234375) (35918616640603504333534769202963729950843991406959676927129948816614785585968188622419474024136488641478096107614252506092471734321047347786877987979264) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge61 : (q11EdgeS002G013082F02LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS002G013082F02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS002G013082F02LogK : Rat) = N3.frac (5) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G013082F02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((823634501477 : Int) * 274877906944 - (205908625369 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge71 : (q11EdgeS002G013082F02LogUp - q11EdgeS002G013082F02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (823634501476 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (205908625369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 274877906944 * (823634501476 : Int) = (1 : Int) * 1099511627776 * (205908625369 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G013082F02LogUp - q11EdgeS002G013082F02LogDown) / q11EdgeS002G013082F02LogDown) = N3.frac (1) (823634501476) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (24432390272866367454891621310299153307682647721477337412451426341840453717328563278820777740881629174640277945326168622955263917749 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (35918616640603504333534769202963729950843991406959676927129948816614785585968188622419474024136488641478096107614252506092471734321047347786877987979264 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (2765733481326469833682177228628207206214987338335895123389006058879338490119550523926299499858509625393813400286297442969120323542720645779589605074403328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-7058383663134795131343308944483680015858591182318477325519343865064390577456312010965136185014149177804644078325070859641703336200 : Int) * 35918616640603504333534769202963729950843991406959676927129948816614785585968188622419474024136488641478096107614252506092471734321047347786877987979264 - (798958327727268307288917796730442718141841970570341932404914558808679085794614240406875767734585935019260294079807758470629155635833740234375 : Int) * 24432390272866367454891621310299153307682647721477337412451426341840453717328563278820777740881629174640277945326168622955263917749) * (2765733481326469833682177228628207206214987338335895123389006058879338490119550523926299499858509625393813400286297442969120323542720645779589605074403328 : Int) = (-799005246914489081805094923579504388171946510779749859814201342007375283354946059329131847611882032249030952823249312774833499190722245181489423368773275 : Int) * 24432390272866367454891621310299153307682647721477337412451426341840453717328563278820777740881629174640277945326168622955263917749 * 35918616640603504333534769202963729950843991406959676927129948816614785585968188622419474024136488641478096107614252506092471734321047347786877987979264 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G013082F02LogY * q11EdgeS002G013082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS002G013082F02LogY) * q11EdgeS002G013082F02LogP6) / ((1 : Rat) - (q11EdgeS002G013082F02LogY ^ 2))))) = N3.frac (-799005246914489081805094923579504388171946510779749859814201342007375283354946059329131847611882032249030952823249312774833499190722245181489423368773275) (2765733481326469833682177228628207206214987338335895123389006058879338490119550523926299499858509625393813400286297442969120323542720645779589605074403328) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G013082F02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (2765733481326469833682177228628207206214987338335895123389006058879338490119550523926299499858509625393813400286297442969120323542720645779589605074403328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (263760898716589911812036249983616562482355817636098396624470334899839257251696636574392271028376543559438076046590561196243316988250794008215866572800000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-799005246914489081805094923579504388171946510779749859814201342007375283354946059329131847611882032249030952823249312774833499190722245181489423368773275 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 2765733481326469833682177228628207206214987338335895123389006058879338490119550523926299499858509625393813400286297442969120323542720645779589605074403328) * (263760898716589911812036249983616562482355817636098396624470334899839257251696636574392271028376543559438076046590561196243316988250794008215866572800000000000000000000 : Int) = (837926538171189736450747451868743644967871036379490774239173595932660469682747844590892778435152137063435305214700702467518605039033873966233927373851804057349512483413 : Int) * 2765733481326469833682177228628207206214987338335895123389006058879338490119550523926299499858509625393813400286297442969120323542720645779589605074403328 * 200000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G013082F02LogY * q11EdgeS002G013082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS002G013082F02LogY) * q11EdgeS002G013082F02LogP6) / ((1 : Rat) - (q11EdgeS002G013082F02LogY ^ 2))))) + ((q11EdgeS002G013082F02LogK : Rat) * L2.lo)) = N3.frac (837926538171189736450747451868743644967871036379490774239173595932660469682747844590892778435152137063435305214700702467518605039033873966233927373851804057349512483413) (263760898716589911812036249983616562482355817636098396624470334899839257251696636574392271028376543559438076046590561196243316988250794008215866572800000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (24432390272866367454891621310299153307682647721477337412451426341840453717328563278820777740881629174640277945326168622955263917749 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (35918616640603504333534769202963729950843991406959676927129948816614785585968188622419474024136488641478096107614252506092471734321047347786877987979264 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (2765733481326469833682177228628207206214987338335895123389006058879338490119550523926299499858509625393813400286297442969120323542720645779589605074403328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-7058383663134795131343308944483680015858591182318477325519343865064390577456312010965136185014149177804644078325070859641703336200 : Int) * 35918616640603504333534769202963729950843991406959676927129948816614785585968188622419474024136488641478096107614252506092471734321047347786877987979264 + (798958327727268307288917796730442718141841970570341932404914558808679085794614240406875767734585935019260294079807758470629155635833740234375 : Int) * 24432390272866367454891621310299153307682647721477337412451426341840453717328563278820777740881629174640277945326168622955263917749) * (2765733481326469833682177228628207206214987338335895123389006058879338490119550523926299499858509625393813400286297442969120323542720645779589605074403328 : Int) = (-799005246791449499335095604257011047475458332185906196346368684417018441298409480116761254589223164017904718830283227486543104386245355213571027372679525 : Int) * 24432390272866367454891621310299153307682647721477337412451426341840453717328563278820777740881629174640277945326168622955263917749 * 35918616640603504333534769202963729950843991406959676927129948816614785585968188622419474024136488641478096107614252506092471734321047347786877987979264 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G013082F02LogY * q11EdgeS002G013082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G013082F02LogY) * q11EdgeS002G013082F02LogP6) / ((1 : Rat) - (q11EdgeS002G013082F02LogY ^ 2))))) = N3.frac (-799005246791449499335095604257011047475458332185906196346368684417018441298409480116761254589223164017904718830283227486543104386245355213571027372679525) (2765733481326469833682177228628207206214987338335895123389006058879338490119550523926299499858509625393813400286297442969120323542720645779589605074403328) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (2765733481326469833682177228628207206214987338335895123389006058879338490119550523926299499858509625393813400286297442969120323542720645779589605074403328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (823634501476 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (2765733481326469833682177228628207206214987338335895123389006058879338490119550523926299499858509625393813400286297442969120323542720645779589605074403328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-799005246791449499335095604257011047475458332185906196346368684417018441298409480116761254589223164017904718830283227486543104386245355213571027372679525 : Int) * 823634501476 + (1 : Int) * 2765733481326469833682177228628207206214987338335895123389006058879338490119550523926299499858509625393813400286297442969120323542720645779589605074403328) * (2765733481326469833682177228628207206214987338335895123389006058879338490119550523926299499858509625393813400286297442969120323542720645779589605074403328 : Int) = (-799005246788091537185173378196304542875389483180050606026034793825286084839953234831457964740608707382948835325890284563678273337010980384842042126704997 : Int) * 2765733481326469833682177228628207206214987338335895123389006058879338490119550523926299499858509625393813400286297442969120323542720645779589605074403328 * 823634501476 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G013082F02LogY * q11EdgeS002G013082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G013082F02LogY) * q11EdgeS002G013082F02LogP6) / ((1 : Rat) - (q11EdgeS002G013082F02LogY ^ 2))))) + ((q11EdgeS002G013082F02LogUp - q11EdgeS002G013082F02LogDown) / q11EdgeS002G013082F02LogDown)) = N3.frac (-799005246788091537185173378196304542875389483180050606026034793825286084839953234831457964740608707382948835325890284563678273337010980384842042126704997) (2765733481326469833682177228628207206214987338335895123389006058879338490119550523926299499858509625393813400286297442969120323542720645779589605074403328) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G013082F02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (2765733481326469833682177228628207206214987338335895123389006058879338490119550523926299499858509625393813400286297442969120323542720645779589605074403328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (263760898716589911812036249983616562482355817636098396624470334899839257251696636574392271028376543559438076046590561196243316988250794008215866572800000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-799005246788091537185173378196304542875389483180050606026034793825286084839953234831457964740608707382948835325890284563678273337010980384842042126704997 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 2765733481326469833682177228628207206214987338335895123389006058879338490119550523926299499858509625393813400286297442969120323542720645779589605074403328) * (263760898716589911812036249983616562482355817636098396624470334899839257251696636574392271028376543559438076046590561196243316988250794008215866572800000000000000000000 : Int) = (837926538183243945648149472589209514343573695389695117064037171379148723670244969719836276600461192152023410892939721512215822298931368474165921131078927435044400410027 : Int) * 2765733481326469833682177228628207206214987338335895123389006058879338490119550523926299499858509625393813400286297442969120323542720645779589605074403328 * 100000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G013082F02LogY * q11EdgeS002G013082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G013082F02LogY) * q11EdgeS002G013082F02LogP6) / ((1 : Rat) - (q11EdgeS002G013082F02LogY ^ 2))))) + ((q11EdgeS002G013082F02LogUp - q11EdgeS002G013082F02LogDown) / q11EdgeS002G013082F02LogDown)) + ((q11EdgeS002G013082F02LogK : Rat) * L2.hi)) = N3.frac (837926538183243945648149472589209514343573695389695117064037171379148723670244969719836276600461192152023410892939721512215822298931368474165921131078927435044400410027) (263760898716589911812036249983616562482355817636098396624470334899839257251696636574392271028376543559438076046590561196243316988250794008215866572800000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (263760898716589911812036249983616562482355817636098396624470334899839257251696636574392271028376543559438076046590561196243316988250794008215866572800000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (3492974039837 : Int) * 263760898716589911812036249983616562482355817636098396624470334899839257251696636574392271028376543559438076046590561196243316988250794008215866572800000000000000000000 ≤ (837926538171189736450747451868743644967871036379490774239173595932660469682747844590892778435152137063435305214700702467518605039033873966233927373851804057349512483413 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 188572476977946549725368857101985069616146825473818503502944738822482333047815885180006460401792988984696162797050905569622972016405515666178117456963726797459830079488 rfl
  have hInt115 : (837926538171189736450747451868743644967871036379490774239173595932660469682747844590892778435152137063435305214700702467518605039033873966233927373851804057349512483413 : Int) * 1099511627776 < ((3492974039837 : Int)+1) * 263760898716589911812036249983616562482355817636098396624470334899839257251696636574392271028376543559438076046590561196243316988250794008215866572800000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 75188421738643362086667392881631492866208992162279893121525596077356924203880751394385810626583554574741913249539655626620344971845278342037749115836273202540169920511 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G013082F02LogY * q11EdgeS002G013082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS002G013082F02LogY) * q11EdgeS002G013082F02LogP6) / ((1 : Rat) - (q11EdgeS002G013082F02LogY ^ 2))))) + ((q11EdgeS002G013082F02LogK : Rat) * L2.lo))) = N3.frac (3492974039837) 1099511627776 := root129_rdn_cert (3492974039837 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (263760898716589911812036249983616562482355817636098396624470334899839257251696636574392271028376543559438076046590561196243316988250794008215866572800000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((3492974039888 : Int)-1) * 263760898716589911812036249983616562482355817636098396624470334899839257251696636574392271028376543559438076046590561196243316988250794008215866572800000000000000000000 < (837926538183243945648149472589209514343573695389695117064037171379148723670244969719836276600461192152023410892939721512215822298931368474165921131078927435044400410027 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 254270717336377271754664672250976457579605917418994596579114118487606273108003615331021603548929766885684691500024696244873755924192414773249377964253201662708602109951 rfl
  have hInt119 : (837926538183243945648149472589209514343573695389695117064037171379148723670244969719836276600461192152023410892939721512215822298931368474165921131078927435044400410027 : Int) * 1099511627776 ≤ (3492974039888 : Int) * 263760898716589911812036249983616562482355817636098396624470334899839257251696636574392271028376543559438076046590561196243316988250794008215866572800000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9490181380212640057371577732640104902749900217103800045356216412232984143693021243370667479446776673753384546565864951369561064058379234966488608546798337291397890048 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G013082F02LogY * q11EdgeS002G013082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G013082F02LogY) * q11EdgeS002G013082F02LogP6) / ((1 : Rat) - (q11EdgeS002G013082F02LogY ^ 2))))) + ((q11EdgeS002G013082F02LogUp - q11EdgeS002G013082F02LogDown) / q11EdgeS002G013082F02LogDown)) + ((q11EdgeS002G013082F02LogK : Rat) * L2.hi))) = N3.frac (3492974039888) 1099511627776 := root129_rup_cert (3492974039888 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G013082F02LogPositive.lo = N3.frac (3492974039837) (1099511627776) := rfl
  have hBridge122 : q11EdgeS002G013082F02LogPositive.hi = N3.frac (218310877493) (68719476736) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (3492974039837 : Int) * 1099511627776 = (3492974039837 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G013082F02LogY * q11EdgeS002G013082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS002G013082F02LogY) * q11EdgeS002G013082F02LogP6) / ((1 : Rat) - (q11EdgeS002G013082F02LogY ^ 2))))) + ((q11EdgeS002G013082F02LogK : Rat) * L2.lo))) = q11EdgeS002G013082F02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (3492974039888 : Int) * 68719476736 = (218310877493 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G013082F02LogY * q11EdgeS002G013082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G013082F02LogY) * q11EdgeS002G013082F02LogP6) / ((1 : Rat) - (q11EdgeS002G013082F02LogY ^ 2))))) + ((q11EdgeS002G013082F02LogUp - q11EdgeS002G013082F02LogDown) / q11EdgeS002G013082F02LogDown)) + ((q11EdgeS002G013082F02LogK : Rat) * L2.hi))) = q11EdgeS002G013082F02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G013082F02LogValue : QI := ⟨((3492974039837 : Rat) / 1099511627776), ((218310877493 : Rat) / 68719476736)⟩
theorem q11EdgeS002G013082F02LogValue_exact : logI q11EdgeS002G013082F02LogArgument = q11EdgeS002G013082F02LogValue := by
  refine q11LogI082_exact q11EdgeS002G013082F02LogArgument q11EdgeS002G013082F02LogK q11EdgeS002G013082F02LogPositive q11EdgeS002G013082F02LogValue q11EdgeS002G013082F02LogK_exact q11EdgeS002G013082F02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G013082F02LogArgument = N3.frac (147820814797873067377904469826529077480601) (6166672853910678022690587926040025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6166672853910678022690587926040025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6166672853910678022690587926040024999999 rfl
  have hInt7 : (0 : Int) * 6166672853910678022690587926040025000000 < (147820814797873067377904469826529077480601 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 147820814797873067377904469826529077480600 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G013082F02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G013082F02LogPositive.lo = N3.frac (3492974039837) (1099511627776) := rfl
  have hBridge10 : q11EdgeS002G013082F02LogPositive.hi = N3.frac (218310877493) (68719476736) := rfl
  have hBridge11 : q11EdgeS002G013082F02LogValue.lo = N3.frac (3492974039837) (1099511627776) := rfl
  have hBridge12 : q11EdgeS002G013082F02LogValue.hi = N3.frac (218310877493) (68719476736) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3492974039837 : Int) * 1099511627776 = (3492974039837 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS002G013082F02LogPositive.lo = q11EdgeS002G013082F02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (218310877493 : Int) * 68719476736 = (218310877493 : Int) * 68719476736 := rfl
  have hBridge20 : q11EdgeS002G013082F02LogPositive.hi = q11EdgeS002G013082F02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G013082F02AtanMagnitude : Rat := ((384259859445661210949 : Rat) / 12852051068750000000)
def q11EdgeS002G013082F02AtanReduced : Rat := ((12852051068750000000 : Rat) / 384259859445661210949)
def q11EdgeS002G013082F02AtanRatio : Rat := ((12852051068750000000 : Rat) / 384259859445661210949)
def q11EdgeS002G013082F02AtanDown : Rat := ((18387270025 : Rat) / 549755813888)
def q11EdgeS002G013082F02AtanUp : Rat := ((36774540051 : Rat) / 1099511627776)
def q11EdgeS002G013082F02AtanIndex : Nat := 0
theorem q11EdgeS002G013082F02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G013082F02AtanArgument = q11EdgeS002G013082F02AtanMagnitude := by
  have hBridge1 : q11EdgeS002G013082F02AtanArgument = N3.frac (384259859445661210949) (12852051068750000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (12852051068750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12852051068749999999 rfl
  have hInt5 : (0 : Int) * 12852051068750000000 ≤ (384259859445661210949 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 384259859445661210949 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G013082F02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G013082F02AtanMagnitude = N3.frac (384259859445661210949) (12852051068750000000) := rfl
  have hInt8 : (12852051068750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (12852051068750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (384259859445661210949 : Int) * 12852051068750000000 = (384259859445661210949 : Int) * 12852051068750000000 := rfl
  have hBridge11 : q11EdgeS002G013082F02AtanArgument = q11EdgeS002G013082F02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G013082F02AtanReduced_exact : q11AtanPArg082 q11EdgeS002G013082F02AtanMagnitude = q11EdgeS002G013082F02AtanReduced := by
  have hBridge1 : q11EdgeS002G013082F02AtanMagnitude = N3.frac (384259859445661210949) (12852051068750000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (12852051068750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12852051068749999999 rfl
  have hInt5 : (1 : Int) * 12852051068750000000 < (384259859445661210949 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 371407808376911210948 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G013082F02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (12852051068750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (384259859445661210949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (384259859445661210949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 12852051068750000000 * (384259859445661210949 : Int) = (12852051068750000000 : Int) * 1 * (384259859445661210949 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G013082F02AtanMagnitude) = N3.frac (12852051068750000000) (384259859445661210949) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G013082F02AtanReduced = N3.frac (12852051068750000000) (384259859445661210949) := rfl
  have hInt14 : (384259859445661210949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (384259859445661210949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (12852051068750000000 : Int) * 384259859445661210949 = (12852051068750000000 : Int) * 384259859445661210949 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G013082F02AtanMagnitude) = q11EdgeS002G013082F02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G013082F02AtanIndex_exact : atIdx q11EdgeS002G013082F02AtanReduced = q11EdgeS002G013082F02AtanIndex := by
  have hBridge1 : q11EdgeS002G013082F02AtanReduced = N3.frac (12852051068750000000) (384259859445661210949) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (384259859445661210949 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 384259859445661210948 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (12852051068750000000 : Int) * 8 < (1 : Int) * 384259859445661210949 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 281443450895661210948 rfl
  have hBridge13 : q11EdgeS002G013082F02AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G013082F02AtanIndex]
theorem q11EdgeS002G013082F02AtanRatio_exact : (q11EdgeS002G013082F02AtanReduced - (q11EdgeS002G013082F02AtanIndex : Rat) / 4) / (1 + q11EdgeS002G013082F02AtanReduced * ((q11EdgeS002G013082F02AtanIndex : Rat) / 4)) = q11EdgeS002G013082F02AtanRatio := by
  have hBridge1 : q11EdgeS002G013082F02AtanReduced = N3.frac (12852051068750000000) (384259859445661210949) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G013082F02AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G013082F02AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G013082F02AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G013082F02AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (384259859445661210949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (384259859445661210949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((12852051068750000000 : Int) * 1 - (0 : Int) * 384259859445661210949) * (384259859445661210949 : Int) = (12852051068750000000 : Int) * 384259859445661210949 * 1 := rfl
  have hBridge16 : (q11EdgeS002G013082F02AtanReduced - ((q11EdgeS002G013082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (12852051068750000000) (384259859445661210949) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (384259859445661210949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (12852051068750000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 384259859445661210949 * 1 := rfl
  have hBridge22 : (q11EdgeS002G013082F02AtanReduced * ((q11EdgeS002G013082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G013082F02AtanReduced * ((q11EdgeS002G013082F02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (384259859445661210949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (384259859445661210949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (12852051068750000000 : Int) * 1 * (384259859445661210949 : Int) = (12852051068750000000 : Int) * 384259859445661210949 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G013082F02AtanReduced - ((q11EdgeS002G013082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G013082F02AtanReduced * ((q11EdgeS002G013082F02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (12852051068750000000) (384259859445661210949) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G013082F02AtanRatio = N3.frac (12852051068750000000) (384259859445661210949) := rfl
  have hInt35 : (384259859445661210949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (384259859445661210949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (12852051068750000000 : Int) * 384259859445661210949 = (12852051068750000000 : Int) * 384259859445661210949 := rfl
  have hBridge38 : ((q11EdgeS002G013082F02AtanReduced - ((q11EdgeS002G013082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G013082F02AtanReduced * ((q11EdgeS002G013082F02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G013082F02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G013082F02AtanDown_exact : rdn q11EdgeS002G013082F02AtanRatio = q11EdgeS002G013082F02AtanDown := by
  have hBridge1 : q11EdgeS002G013082F02AtanRatio = N3.frac (12852051068750000000) (384259859445661210949) := rfl
  have hInt2 : 0 < (384259859445661210949 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (36774540050 : Int) * 384259859445661210949 ≤ (12852051068750000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 69753984824500992550 rfl
  have hInt4 : (12852051068750000000 : Int) * 1099511627776 < ((36774540050 : Int)+1) * 384259859445661210949 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 314505874621160218398 rfl
  have hBridge5 : (rdn q11EdgeS002G013082F02AtanRatio) = N3.frac (36774540050) 1099511627776 := root129_rdn_cert (36774540050 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G013082F02AtanDown = N3.frac (18387270025) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (36774540050 : Int) * 549755813888 = (18387270025 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G013082F02AtanRatio) = q11EdgeS002G013082F02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G013082F02AtanUp_exact : rup q11EdgeS002G013082F02AtanRatio = q11EdgeS002G013082F02AtanUp := by
  have hBridge1 : q11EdgeS002G013082F02AtanRatio = N3.frac (12852051068750000000) (384259859445661210949) := rfl
  have hInt2 : 0 < (384259859445661210949 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((36774540051 : Int)-1) * 384259859445661210949 < (12852051068750000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 69753984824500992549 rfl
  have hInt4 : (12852051068750000000 : Int) * 1099511627776 ≤ (36774540051 : Int) * 384259859445661210949 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 314505874621160218399 rfl
  have hBridge5 : (rup q11EdgeS002G013082F02AtanRatio) = N3.frac (36774540051) 1099511627776 := root129_rup_cert (36774540051 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G013082F02AtanUp = N3.frac (36774540051) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (36774540051 : Int) * 1099511627776 = (36774540051 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G013082F02AtanRatio) = q11EdgeS002G013082F02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G013082F02AtanH0 : Rat := ((1746906579746914984068308711414506934895615217216547262659647908054656360037512059112008246305315905840232640989724683857 : Rat) / (693 * 2 ^ 390))
def q11EdgeS002G013082F02AtanH1 : Rat := ((1926101934926184862662190130190060906119811891891590196686164925652415714778407130834295044279551 : Rat) / (693 * 2 ^ 312))
def q11EdgeS002G013082F02AtanH2 : Rat := ((19116367275552197463754682156771119905271441129420090745176829735304651637 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS002G013082F02AtanH3 : Rat := ((9035180572415282172284352087481873840988060539039 : Rat) / (693 * 2 ^ 156))
def q11EdgeS002G013082F02AtanH4 : Rat := ((3321503178649479858936359 : Rat) / (99 * 2 ^ 78))
def q11EdgeS002G013082F02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G013082F02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G013082F02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G013082F02AtanP1 : Rat := ((338091698972263500625 : Rat) / (1 * 2 ^ 78))
def q11EdgeS002G013082F02AtanP2 : Rat := ((114305996913951640604756937147579375390625 : Rat) / (1 * 2 ^ 156))
def q11EdgeS002G013082F02AtanP3 : Rat := ((38645908699356218763937088753847259353954445293590039306640625 : Rat) / (1 * 2 ^ 234))
def q11EdgeS002G013082F02AtanP4 : Rat := ((13065860930492321985629169441253708366711696739995989822994779071937011871337890625 : Rat) / (1 * 2 ^ 312))
def q11EdgeS002G013082F02AtanP5 : Rat := ((4417459120525468803043982273155644734562970012668274205008925815332826514206752834673690891265869140625 : Rat) / (1 * 2 ^ 390))
def q11EdgeS002G013082F02AtanP6 : Rat := ((1493506259198976668257093623329862607331905934611140490714824709501276873914008395119615235409195652731037199497222900390625 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS002G013082F02AtanH6_exact : hsum (-q11EdgeS002G013082F02AtanDown ^ 2) 6 0 = q11EdgeS002G013082F02AtanH6 := by
  have hBridge1 : q11EdgeS002G013082F02AtanDown = N3.frac (18387270025) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (18387270025 : Int) * (18387270025 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (338091698972263500625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G013082F02AtanDown * q11EdgeS002G013082F02AtanDown) = N3.frac (338091698972263500625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G013082F02AtanDown ^ 2) = (q11EdgeS002G013082F02AtanDown * q11EdgeS002G013082F02AtanDown) := pow_two q11EdgeS002G013082F02AtanDown
  have hBridge8 : (q11EdgeS002G013082F02AtanDown ^ 2) = N3.frac (338091698972263500625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G013082F02AtanDown ^ 2)) = N3.frac (-338091698972263500625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (338091698972263500625) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G013082F02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G013082F02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G013082F02AtanH5_exact : hsum (-q11EdgeS002G013082F02AtanDown ^ 2) 5 1 = q11EdgeS002G013082F02AtanH5 := by
  have hBridge1 : q11EdgeS002G013082F02AtanDown = N3.frac (18387270025) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (18387270025 : Int) * (18387270025 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (338091698972263500625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G013082F02AtanDown * q11EdgeS002G013082F02AtanDown) = N3.frac (338091698972263500625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G013082F02AtanDown ^ 2) = (q11EdgeS002G013082F02AtanDown * q11EdgeS002G013082F02AtanDown) := pow_two q11EdgeS002G013082F02AtanDown
  have hBridge8 : (q11EdgeS002G013082F02AtanDown ^ 2) = N3.frac (338091698972263500625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G013082F02AtanDown ^ 2)) = N3.frac (-338091698972263500625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (338091698972263500625) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G013082F02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G013082F02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-338091698972263500625 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G013082F02AtanDown ^ 2)) * q11EdgeS002G013082F02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G013082F02AtanDown ^ 2)) * q11EdgeS002G013082F02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G013082F02AtanDown ^ 2)) * q11EdgeS002G013082F02AtanH6)) = q11EdgeS002G013082F02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G013082F02AtanDown ^ 2) 5 0 q11EdgeS002G013082F02AtanH6 q11EdgeS002G013082F02AtanH5 q11EdgeS002G013082F02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_6fd21682328aa49e : q11EdgeS002G013082F02AtanH4 = N3.frac (3321503178649479858936359) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS002G013082F02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G013082F02AtanH4_exact : hsum (-q11EdgeS002G013082F02AtanDown ^ 2) 4 2 = q11EdgeS002G013082F02AtanH4 := by
  have hBridge1 : q11EdgeS002G013082F02AtanDown = N3.frac (18387270025) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (18387270025 : Int) * (18387270025 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (338091698972263500625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G013082F02AtanDown * q11EdgeS002G013082F02AtanDown) = N3.frac (338091698972263500625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G013082F02AtanDown ^ 2) = (q11EdgeS002G013082F02AtanDown * q11EdgeS002G013082F02AtanDown) := pow_two q11EdgeS002G013082F02AtanDown
  have hBridge8 : (q11EdgeS002G013082F02AtanDown ^ 2) = N3.frac (338091698972263500625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G013082F02AtanDown ^ 2)) = N3.frac (-338091698972263500625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (338091698972263500625) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G013082F02AtanH4 = N3.frac (3321503178649479858936359) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_6fd21682328aa49e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G013082F02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-338091698972263500625 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-338091698972263500625 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G013082F02AtanDown ^ 2)) * q11EdgeS002G013082F02AtanH5) = N3.frac (-338091698972263500625) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-338091698972263500625 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3321503178649479858936359 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G013082F02AtanDown ^ 2)) * q11EdgeS002G013082F02AtanH5)) = N3.frac (3321503178649479858936359) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3321503178649479858936359 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3321503178649479858936359 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G013082F02AtanDown ^ 2)) * q11EdgeS002G013082F02AtanH5)) = q11EdgeS002G013082F02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G013082F02AtanDown ^ 2) 4 1 q11EdgeS002G013082F02AtanH5 q11EdgeS002G013082F02AtanH4 q11EdgeS002G013082F02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_942563e9fa3b1f76 : q11EdgeS002G013082F02AtanH3 = N3.frac (9035180572415282172284352087481873840988060539039) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS002G013082F02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G013082F02AtanH3_exact : hsum (-q11EdgeS002G013082F02AtanDown ^ 2) 3 3 = q11EdgeS002G013082F02AtanH3 := by
  have hBridge1 : q11EdgeS002G013082F02AtanDown = N3.frac (18387270025) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (18387270025 : Int) * (18387270025 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (338091698972263500625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G013082F02AtanDown * q11EdgeS002G013082F02AtanDown) = N3.frac (338091698972263500625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G013082F02AtanDown ^ 2) = (q11EdgeS002G013082F02AtanDown * q11EdgeS002G013082F02AtanDown) := pow_two q11EdgeS002G013082F02AtanDown
  have hBridge8 : (q11EdgeS002G013082F02AtanDown ^ 2) = N3.frac (338091698972263500625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G013082F02AtanDown ^ 2)) = N3.frac (-338091698972263500625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (338091698972263500625) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G013082F02AtanH3 = N3.frac (9035180572415282172284352087481873840988060539039) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_942563e9fa3b1f76
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G013082F02AtanH4 = N3.frac (3321503178649479858936359) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_6fd21682328aa49e
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-338091698972263500625 : Int) * (3321503178649479858936359 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-1122972652811376300135402135732477590431724375 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G013082F02AtanDown ^ 2)) * q11EdgeS002G013082F02AtanH4) = N3.frac (-1122972652811376300135402135732477590431724375) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-1122972652811376300135402135732477590431724375 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9035180572415282172284352087481873840988060539039 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G013082F02AtanDown ^ 2)) * q11EdgeS002G013082F02AtanH4)) = N3.frac (9035180572415282172284352087481873840988060539039) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9035180572415282172284352087481873840988060539039 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9035180572415282172284352087481873840988060539039 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G013082F02AtanDown ^ 2)) * q11EdgeS002G013082F02AtanH4)) = q11EdgeS002G013082F02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G013082F02AtanDown ^ 2) 3 2 q11EdgeS002G013082F02AtanH4 q11EdgeS002G013082F02AtanH3 q11EdgeS002G013082F02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_d4d3bef6a16cc1dc : q11EdgeS002G013082F02AtanH2 = N3.frac (19116367275552197463754682156771119905271441129420090745176829735304651637) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS002G013082F02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G013082F02AtanH2_exact : hsum (-q11EdgeS002G013082F02AtanDown ^ 2) 2 4 = q11EdgeS002G013082F02AtanH2 := by
  have hBridge1 : q11EdgeS002G013082F02AtanDown = N3.frac (18387270025) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (18387270025 : Int) * (18387270025 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (338091698972263500625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G013082F02AtanDown * q11EdgeS002G013082F02AtanDown) = N3.frac (338091698972263500625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G013082F02AtanDown ^ 2) = (q11EdgeS002G013082F02AtanDown * q11EdgeS002G013082F02AtanDown) := pow_two q11EdgeS002G013082F02AtanDown
  have hBridge8 : (q11EdgeS002G013082F02AtanDown ^ 2) = N3.frac (338091698972263500625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G013082F02AtanDown ^ 2)) = N3.frac (-338091698972263500625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (338091698972263500625) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G013082F02AtanH2 = N3.frac (19116367275552197463754682156771119905271441129420090745176829735304651637) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_d4d3bef6a16cc1dc
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G013082F02AtanH3 = N3.frac (9035180572415282172284352087481873840988060539039) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_942563e9fa3b1f76
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-338091698972263500625 : Int) * (9035180572415282172284352087481873840988060539039 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-3054719550249071002892218692158929784606588287244157146737482613399375 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G013082F02AtanDown ^ 2)) * q11EdgeS002G013082F02AtanH3) = N3.frac (-3054719550249071002892218692158929784606588287244157146737482613399375) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-3054719550249071002892218692158929784606588287244157146737482613399375 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19116367275552197463754682156771119905271441129420090745176829735304651637 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G013082F02AtanDown ^ 2)) * q11EdgeS002G013082F02AtanH3)) = N3.frac (19116367275552197463754682156771119905271441129420090745176829735304651637) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19116367275552197463754682156771119905271441129420090745176829735304651637 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19116367275552197463754682156771119905271441129420090745176829735304651637 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G013082F02AtanDown ^ 2)) * q11EdgeS002G013082F02AtanH3)) = q11EdgeS002G013082F02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G013082F02AtanDown ^ 2) 2 3 q11EdgeS002G013082F02AtanH3 q11EdgeS002G013082F02AtanH2 q11EdgeS002G013082F02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_d08ac4acf2656467 : q11EdgeS002G013082F02AtanH1 = N3.frac (1926101934926184862662190130190060906119811891891590196686164925652415714778407130834295044279551) (((693 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS002G013082F02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G013082F02AtanH1_exact : hsum (-q11EdgeS002G013082F02AtanDown ^ 2) 1 5 = q11EdgeS002G013082F02AtanH1 := by
  have hBridge1 : q11EdgeS002G013082F02AtanDown = N3.frac (18387270025) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (18387270025 : Int) * (18387270025 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (338091698972263500625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G013082F02AtanDown * q11EdgeS002G013082F02AtanDown) = N3.frac (338091698972263500625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G013082F02AtanDown ^ 2) = (q11EdgeS002G013082F02AtanDown * q11EdgeS002G013082F02AtanDown) := pow_two q11EdgeS002G013082F02AtanDown
  have hBridge8 : (q11EdgeS002G013082F02AtanDown ^ 2) = N3.frac (338091698972263500625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G013082F02AtanDown ^ 2)) = N3.frac (-338091698972263500625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (338091698972263500625) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G013082F02AtanH1 = N3.frac (1926101934926184862662190130190060906119811891891590196686164925652415714778407130834295044279551) (((693 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_d08ac4acf2656467
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G013082F02AtanH2 = N3.frac (19116367275552197463754682156771119905271441129420090745176829735304651637) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_d4d3bef6a16cc1dc
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-338091698972263500625 : Int) * (19116367275552197463754682156771119905271441129420090745176829735304651637 : Int) * (((693 * 2 ^ 312 : Nat) : Int) : Int) = (-1292617018073844498942737486370884791222266953670701195735900155915365906467740475487151354625 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G013082F02AtanDown ^ 2)) * q11EdgeS002G013082F02AtanH2) = N3.frac (-1292617018073844498942737486370884791222266953670701195735900155915365906467740475487151354625) (((693 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 312 : Nat) : Int) + (-1292617018073844498942737486370884791222266953670701195735900155915365906467740475487151354625 : Int) * 3) * (((693 * 2 ^ 312 : Nat) : Int) : Int) = (1926101934926184862662190130190060906119811891891590196686164925652415714778407130834295044279551 : Int) * 3 * ((693 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G013082F02AtanDown ^ 2)) * q11EdgeS002G013082F02AtanH2)) = N3.frac (1926101934926184862662190130190060906119811891891590196686164925652415714778407130834295044279551) (((693 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1926101934926184862662190130190060906119811891891590196686164925652415714778407130834295044279551 : Int) * ((693 * 2 ^ 312 : Nat) : Int) = (1926101934926184862662190130190060906119811891891590196686164925652415714778407130834295044279551 : Int) * ((693 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G013082F02AtanDown ^ 2)) * q11EdgeS002G013082F02AtanH2)) = q11EdgeS002G013082F02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G013082F02AtanDown ^ 2) 1 4 q11EdgeS002G013082F02AtanH2 q11EdgeS002G013082F02AtanH1 q11EdgeS002G013082F02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_741905d44e72b48b : q11EdgeS002G013082F02AtanH0 = N3.frac (1746906579746914984068308711414506934895615217216547262659647908054656360037512059112008246305315905840232640989724683857) (((693 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS002G013082F02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G013082F02AtanH0_exact : hsum (-q11EdgeS002G013082F02AtanDown ^ 2) 0 6 = q11EdgeS002G013082F02AtanH0 := by
  have hBridge1 : q11EdgeS002G013082F02AtanDown = N3.frac (18387270025) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (18387270025 : Int) * (18387270025 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (338091698972263500625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G013082F02AtanDown * q11EdgeS002G013082F02AtanDown) = N3.frac (338091698972263500625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G013082F02AtanDown ^ 2) = (q11EdgeS002G013082F02AtanDown * q11EdgeS002G013082F02AtanDown) := pow_two q11EdgeS002G013082F02AtanDown
  have hBridge8 : (q11EdgeS002G013082F02AtanDown ^ 2) = N3.frac (338091698972263500625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G013082F02AtanDown ^ 2)) = N3.frac (-338091698972263500625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (338091698972263500625) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G013082F02AtanH0 = N3.frac (1746906579746914984068308711414506934895615217216547262659647908054656360037512059112008246305315905840232640989724683857) (((693 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_741905d44e72b48b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G013082F02AtanH1 = N3.frac (1926101934926184862662190130190060906119811891891590196686164925652415714778407130834295044279551) (((693 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_d08ac4acf2656467
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-338091698972263500625 : Int) * (1926101934926184862662190130190060906119811891891590196686164925652415714778407130834295044279551 : Int) * (((693 * 2 ^ 390 : Nat) : Int) : Int) = (-651199075572957954691275107062624587281378907136227957194801010449891971932225925437290631339872660822923636363219375 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G013082F02AtanDown ^ 2)) * q11EdgeS002G013082F02AtanH1) = N3.frac (-651199075572957954691275107062624587281378907136227957194801010449891971932225925437290631339872660822923636363219375) (((693 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 390 : Nat) : Int) + (-651199075572957954691275107062624587281378907136227957194801010449891971932225925437290631339872660822923636363219375 : Int) * 1) * (((693 * 2 ^ 390 : Nat) : Int) : Int) = (1746906579746914984068308711414506934895615217216547262659647908054656360037512059112008246305315905840232640989724683857 : Int) * 1 * ((693 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G013082F02AtanDown ^ 2)) * q11EdgeS002G013082F02AtanH1)) = N3.frac (1746906579746914984068308711414506934895615217216547262659647908054656360037512059112008246305315905840232640989724683857) (((693 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1746906579746914984068308711414506934895615217216547262659647908054656360037512059112008246305315905840232640989724683857 : Int) * ((693 * 2 ^ 390 : Nat) : Int) = (1746906579746914984068308711414506934895615217216547262659647908054656360037512059112008246305315905840232640989724683857 : Int) * ((693 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G013082F02AtanDown ^ 2)) * q11EdgeS002G013082F02AtanH1)) = q11EdgeS002G013082F02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G013082F02AtanDown ^ 2) 0 5 q11EdgeS002G013082F02AtanH1 q11EdgeS002G013082F02AtanH0 q11EdgeS002G013082F02AtanH1_exact hBridge33
theorem q11EdgeS002G013082F02AtanP0_exact : (q11EdgeS002G013082F02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G013082F02AtanP0 := by
  have hBridge1 : q11EdgeS002G013082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G013082F02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_5547bd6ec4b724cc : q11EdgeS002G013082F02AtanP1 = N3.frac (338091698972263500625) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS002G013082F02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G013082F02AtanP1_exact : (q11EdgeS002G013082F02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G013082F02AtanP1 := by
  have hBridge1 : q11EdgeS002G013082F02AtanP1 = N3.frac (338091698972263500625) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_5547bd6ec4b724cc
  have hBridge2 : q11EdgeS002G013082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G013082F02AtanDown = N3.frac (18387270025) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (18387270025 : Int) * (18387270025 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (338091698972263500625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G013082F02AtanDown * q11EdgeS002G013082F02AtanDown) = N3.frac (338091698972263500625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G013082F02AtanDown ^ 2) = (q11EdgeS002G013082F02AtanDown * q11EdgeS002G013082F02AtanDown) := pow_two q11EdgeS002G013082F02AtanDown
  have hBridge10 : (q11EdgeS002G013082F02AtanDown ^ 2) = N3.frac (338091698972263500625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (338091698972263500625 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (338091698972263500625 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G013082F02AtanP0 * (q11EdgeS002G013082F02AtanDown ^ 2)) = N3.frac (338091698972263500625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (338091698972263500625 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (338091698972263500625 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G013082F02AtanP0 * (q11EdgeS002G013082F02AtanDown ^ 2)) = q11EdgeS002G013082F02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G013082F02AtanDown ^ 2) 0 q11EdgeS002G013082F02AtanP0 q11EdgeS002G013082F02AtanP1 q11EdgeS002G013082F02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_7520f690b470137a : q11EdgeS002G013082F02AtanP2 = N3.frac (114305996913951640604756937147579375390625) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS002G013082F02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G013082F02AtanP2_exact : (q11EdgeS002G013082F02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G013082F02AtanP2 := by
  have hBridge1 : q11EdgeS002G013082F02AtanP2 = N3.frac (114305996913951640604756937147579375390625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_7520f690b470137a
  have hBridge2 : q11EdgeS002G013082F02AtanP1 = N3.frac (338091698972263500625) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_5547bd6ec4b724cc
  have hBridge3 : q11EdgeS002G013082F02AtanDown = N3.frac (18387270025) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (18387270025 : Int) * (18387270025 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (338091698972263500625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G013082F02AtanDown * q11EdgeS002G013082F02AtanDown) = N3.frac (338091698972263500625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G013082F02AtanDown ^ 2) = (q11EdgeS002G013082F02AtanDown * q11EdgeS002G013082F02AtanDown) := pow_two q11EdgeS002G013082F02AtanDown
  have hBridge10 : (q11EdgeS002G013082F02AtanDown ^ 2) = N3.frac (338091698972263500625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (338091698972263500625 : Int) * (338091698972263500625 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (114305996913951640604756937147579375390625 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G013082F02AtanP1 * (q11EdgeS002G013082F02AtanDown ^ 2)) = N3.frac (114305996913951640604756937147579375390625) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (114305996913951640604756937147579375390625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (114305996913951640604756937147579375390625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G013082F02AtanP1 * (q11EdgeS002G013082F02AtanDown ^ 2)) = q11EdgeS002G013082F02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G013082F02AtanDown ^ 2) 1 q11EdgeS002G013082F02AtanP1 q11EdgeS002G013082F02AtanP2 q11EdgeS002G013082F02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_70af4590dde7c627 : q11EdgeS002G013082F02AtanP3 = N3.frac (38645908699356218763937088753847259353954445293590039306640625) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS002G013082F02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G013082F02AtanP3_exact : (q11EdgeS002G013082F02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G013082F02AtanP3 := by
  have hBridge1 : q11EdgeS002G013082F02AtanP3 = N3.frac (38645908699356218763937088753847259353954445293590039306640625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_70af4590dde7c627
  have hBridge2 : q11EdgeS002G013082F02AtanP2 = N3.frac (114305996913951640604756937147579375390625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_7520f690b470137a
  have hBridge3 : q11EdgeS002G013082F02AtanDown = N3.frac (18387270025) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (18387270025 : Int) * (18387270025 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (338091698972263500625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G013082F02AtanDown * q11EdgeS002G013082F02AtanDown) = N3.frac (338091698972263500625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G013082F02AtanDown ^ 2) = (q11EdgeS002G013082F02AtanDown * q11EdgeS002G013082F02AtanDown) := pow_two q11EdgeS002G013082F02AtanDown
  have hBridge10 : (q11EdgeS002G013082F02AtanDown ^ 2) = N3.frac (338091698972263500625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (114305996913951640604756937147579375390625 : Int) * (338091698972263500625 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (38645908699356218763937088753847259353954445293590039306640625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G013082F02AtanP2 * (q11EdgeS002G013082F02AtanDown ^ 2)) = N3.frac (38645908699356218763937088753847259353954445293590039306640625) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (38645908699356218763937088753847259353954445293590039306640625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (38645908699356218763937088753847259353954445293590039306640625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G013082F02AtanP2 * (q11EdgeS002G013082F02AtanDown ^ 2)) = q11EdgeS002G013082F02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G013082F02AtanDown ^ 2) 2 q11EdgeS002G013082F02AtanP2 q11EdgeS002G013082F02AtanP3 q11EdgeS002G013082F02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_763c0b65c51e5a0d : q11EdgeS002G013082F02AtanP4 = N3.frac (13065860930492321985629169441253708366711696739995989822994779071937011871337890625) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS002G013082F02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G013082F02AtanP4_exact : (q11EdgeS002G013082F02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G013082F02AtanP4 := by
  have hBridge1 : q11EdgeS002G013082F02AtanP4 = N3.frac (13065860930492321985629169441253708366711696739995989822994779071937011871337890625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_763c0b65c51e5a0d
  have hBridge2 : q11EdgeS002G013082F02AtanP3 = N3.frac (38645908699356218763937088753847259353954445293590039306640625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_70af4590dde7c627
  have hBridge3 : q11EdgeS002G013082F02AtanDown = N3.frac (18387270025) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (18387270025 : Int) * (18387270025 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (338091698972263500625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G013082F02AtanDown * q11EdgeS002G013082F02AtanDown) = N3.frac (338091698972263500625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G013082F02AtanDown ^ 2) = (q11EdgeS002G013082F02AtanDown * q11EdgeS002G013082F02AtanDown) := pow_two q11EdgeS002G013082F02AtanDown
  have hBridge10 : (q11EdgeS002G013082F02AtanDown ^ 2) = N3.frac (338091698972263500625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (38645908699356218763937088753847259353954445293590039306640625 : Int) * (338091698972263500625 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (13065860930492321985629169441253708366711696739995989822994779071937011871337890625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G013082F02AtanP3 * (q11EdgeS002G013082F02AtanDown ^ 2)) = N3.frac (13065860930492321985629169441253708366711696739995989822994779071937011871337890625) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (13065860930492321985629169441253708366711696739995989822994779071937011871337890625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (13065860930492321985629169441253708366711696739995989822994779071937011871337890625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G013082F02AtanP3 * (q11EdgeS002G013082F02AtanDown ^ 2)) = q11EdgeS002G013082F02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G013082F02AtanDown ^ 2) 3 q11EdgeS002G013082F02AtanP3 q11EdgeS002G013082F02AtanP4 q11EdgeS002G013082F02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_869ea9eab362f36e : q11EdgeS002G013082F02AtanP5 = N3.frac (4417459120525468803043982273155644734562970012668274205008925815332826514206752834673690891265869140625) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS002G013082F02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G013082F02AtanP5_exact : (q11EdgeS002G013082F02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G013082F02AtanP5 := by
  have hBridge1 : q11EdgeS002G013082F02AtanP5 = N3.frac (4417459120525468803043982273155644734562970012668274205008925815332826514206752834673690891265869140625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_869ea9eab362f36e
  have hBridge2 : q11EdgeS002G013082F02AtanP4 = N3.frac (13065860930492321985629169441253708366711696739995989822994779071937011871337890625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_763c0b65c51e5a0d
  have hBridge3 : q11EdgeS002G013082F02AtanDown = N3.frac (18387270025) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (18387270025 : Int) * (18387270025 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (338091698972263500625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G013082F02AtanDown * q11EdgeS002G013082F02AtanDown) = N3.frac (338091698972263500625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G013082F02AtanDown ^ 2) = (q11EdgeS002G013082F02AtanDown * q11EdgeS002G013082F02AtanDown) := pow_two q11EdgeS002G013082F02AtanDown
  have hBridge10 : (q11EdgeS002G013082F02AtanDown ^ 2) = N3.frac (338091698972263500625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (13065860930492321985629169441253708366711696739995989822994779071937011871337890625 : Int) * (338091698972263500625 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (4417459120525468803043982273155644734562970012668274205008925815332826514206752834673690891265869140625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G013082F02AtanP4 * (q11EdgeS002G013082F02AtanDown ^ 2)) = N3.frac (4417459120525468803043982273155644734562970012668274205008925815332826514206752834673690891265869140625) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4417459120525468803043982273155644734562970012668274205008925815332826514206752834673690891265869140625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (4417459120525468803043982273155644734562970012668274205008925815332826514206752834673690891265869140625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G013082F02AtanP4 * (q11EdgeS002G013082F02AtanDown ^ 2)) = q11EdgeS002G013082F02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G013082F02AtanDown ^ 2) 4 q11EdgeS002G013082F02AtanP4 q11EdgeS002G013082F02AtanP5 q11EdgeS002G013082F02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_c13a47f36136dd49 : q11EdgeS002G013082F02AtanP6 = N3.frac (1493506259198976668257093623329862607331905934611140490714824709501276873914008395119615235409195652731037199497222900390625) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS002G013082F02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G013082F02AtanP6_exact : (q11EdgeS002G013082F02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G013082F02AtanP6 := by
  have hBridge1 : q11EdgeS002G013082F02AtanP6 = N3.frac (1493506259198976668257093623329862607331905934611140490714824709501276873914008395119615235409195652731037199497222900390625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_c13a47f36136dd49
  have hBridge2 : q11EdgeS002G013082F02AtanP5 = N3.frac (4417459120525468803043982273155644734562970012668274205008925815332826514206752834673690891265869140625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_869ea9eab362f36e
  have hBridge3 : q11EdgeS002G013082F02AtanDown = N3.frac (18387270025) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (18387270025 : Int) * (18387270025 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (338091698972263500625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G013082F02AtanDown * q11EdgeS002G013082F02AtanDown) = N3.frac (338091698972263500625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G013082F02AtanDown ^ 2) = (q11EdgeS002G013082F02AtanDown * q11EdgeS002G013082F02AtanDown) := pow_two q11EdgeS002G013082F02AtanDown
  have hBridge10 : (q11EdgeS002G013082F02AtanDown ^ 2) = N3.frac (338091698972263500625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4417459120525468803043982273155644734562970012668274205008925815332826514206752834673690891265869140625 : Int) * (338091698972263500625 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (1493506259198976668257093623329862607331905934611140490714824709501276873914008395119615235409195652731037199497222900390625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G013082F02AtanP5 * (q11EdgeS002G013082F02AtanDown ^ 2)) = N3.frac (1493506259198976668257093623329862607331905934611140490714824709501276873914008395119615235409195652731037199497222900390625) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1493506259198976668257093623329862607331905934611140490714824709501276873914008395119615235409195652731037199497222900390625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (1493506259198976668257093623329862607331905934611140490714824709501276873914008395119615235409195652731037199497222900390625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G013082F02AtanP5 * (q11EdgeS002G013082F02AtanDown ^ 2)) = q11EdgeS002G013082F02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G013082F02AtanDown ^ 2) 5 q11EdgeS002G013082F02AtanP5 q11EdgeS002G013082F02AtanP6 q11EdgeS002G013082F02AtanP5_exact hBridge19
def q11EdgeS002G013082F02AtanSeries : QI := ⟨((126203078425800073481856650413562743135076807617024410742797949145247634071413273054257392422485564550095354269875042948632772181129411843282180334505569475 : Rat) / (9009 * 2 ^ 507)), ((126203078429233158565059501159242593720556377415267340097828597655034807767061875590075779625484391484724505784767810049595167697002903645188310786449462077 : Rat) / (9009 * 2 ^ 507))⟩
def q11EdgeS002G013082F02AtanShifted : QI := ⟨((126203078425800073481856650413562743135076807617024410742797949145247634071413273054257392422485564550095354269875042948632772181129411843282180334505569475 : Rat) / (9009 * 2 ^ 507)), ((126203078429233158565059501159242593720556377415267340097828597655034807767061875590075779625484391484724505784767810049595167697002903645188310786449462077 : Rat) / (9009 * 2 ^ 507))⟩
def q11EdgeS002G013082F02AtanPositive : QI := ⟨((553427544027009397078325316197805348515832750601893030044693343922915953035757231471798643396919896173082805792873628818456984659260607984450364574439617502568448968069971 : Rat) / (859165191650390625 * 2 ^ 507)), ((553427544027336801587114038748871090010386013162224720589099784138330041755722192006307572802223569277959602027235446393348713243907673390956734636413751639326410192743597 : Rat) / (859165191650390625 * 2 ^ 507))⟩
def q11EdgeS002G013082F02AtanValue : QI := ⟨((1690347989563 : Rat) / 1099511627776), ((1690347989565 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_191b6ef9dda5cb96 : q11EdgeS002G013082F02AtanSeries.lo = N3.frac (126203078425800073481856650413562743135076807617024410742797949145247634071413273054257392422485564550095354269875042948632772181129411843282180334505569475) (((9009 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G013082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_05a88a6ea6b05d7b : q11EdgeS002G013082F02AtanSeries.hi = N3.frac (126203078429233158565059501159242593720556377415267340097828597655034807767061875590075779625484391484724505784767810049595167697002903645188310786449462077) (((9009 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G013082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G013082F02AtanSeries_exact : atser q11EdgeS002G013082F02AtanRatio = q11EdgeS002G013082F02AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G013082F02AtanRatio q11EdgeS002G013082F02AtanDown q11EdgeS002G013082F02AtanUp q11EdgeS002G013082F02AtanH0 q11EdgeS002G013082F02AtanP6 q11EdgeS002G013082F02AtanSeries
    q11EdgeS002G013082F02AtanDown_exact q11EdgeS002G013082F02AtanUp_exact q11EdgeS002G013082F02AtanH0_exact q11EdgeS002G013082F02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G013082F02AtanDown = N3.frac (18387270025) (549755813888) := rfl
  have hBridge5 : q11EdgeS002G013082F02AtanUp = N3.frac (36774540051) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G013082F02AtanH0 = N3.frac (1746906579746914984068308711414506934895615217216547262659647908054656360037512059112008246305315905840232640989724683857) (((693 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_741905d44e72b48b
  have hBridge7 : q11EdgeS002G013082F02AtanP6 = N3.frac (1493506259198976668257093623329862607331905934611140490714824709501276873914008395119615235409195652731037199497222900390625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_c13a47f36136dd49
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (18387270025 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 18387270025 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G013082F02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (18387270025 : Int) * (1746906579746914984068308711414506934895615217216547262659647908054656360037512059112008246305315905840232640989724683857 : Int) * (((693 * 2 ^ 429 : Nat) : Int) : Int) = (32120842990255721972782565321838338714160772187459683416697545756827338950593353360086257344842552153611832078696951012486417486425 : Int) * 549755813888 * ((693 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G013082F02AtanDown * q11EdgeS002G013082F02AtanH0) = N3.frac (32120842990255721972782565321838338714160772187459683416697545756827338950593353360086257344842552153611832078696951012486417486425) (((693 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (18387270025 : Int) * (1493506259198976668257093623329862607331905934611140490714824709501276873914008395119615235409195652731037199497222900390625 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (27461502871919224202918026573871823407162299217595033575984487204142160962944750991181257507572821834821709685475231707096099853515625 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G013082F02AtanDown * q11EdgeS002G013082F02AtanP6) = N3.frac (27461502871919224202918026573871823407162299217595033575984487204142160962944750991181257507572821834821709685475231707096099853515625) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (27461502871919224202918026573871823407162299217595033575984487204142160962944750991181257507572821834821709685475231707096099853515625 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (27461502871919224202918026573871823407162299217595033575984487204142160962944750991181257507572821834821709685475231707096099853515625 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G013082F02AtanDown * q11EdgeS002G013082F02AtanP6) / (13 : Rat)) = N3.frac (27461502871919224202918026573871823407162299217595033575984487204142160962944750991181257507572821834821709685475231707096099853515625) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((693 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : ((32120842990255721972782565321838338714160772187459683416697545756827338950593353360086257344842552153611832078696951012486417486425 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (27461502871919224202918026573871823407162299217595033575984487204142160962944750991181257507572821834821709685475231707096099853515625 : Int) * ((693 * 2 ^ 429 : Nat) : Int)) * (((9009 * 2 ^ 507 : Nat) : Int) : Int) = (126203078425800073481856650413562743135076807617024410742797949145247634071413273054257392422485564550095354269875042948632772181129411843282180334505569475 : Int) * ((693 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G013082F02AtanDown * q11EdgeS002G013082F02AtanH0) - ((q11EdgeS002G013082F02AtanDown * q11EdgeS002G013082F02AtanP6) / (13 : Rat))) = N3.frac (126203078425800073481856650413562743135076807617024410742797949145247634071413273054257392422485564550095354269875042948632772181129411843282180334505569475) (((9009 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((693 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt37 : ((32120842990255721972782565321838338714160772187459683416697545756827338950593353360086257344842552153611832078696951012486417486425 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (27461502871919224202918026573871823407162299217595033575984487204142160962944750991181257507572821834821709685475231707096099853515625 : Int) * ((693 * 2 ^ 429 : Nat) : Int)) * (((9009 * 2 ^ 507 : Nat) : Int) : Int) = (126203078425800073519918293394042787880321192448410757985124895860834350607727772319198427517126989423872577175370974011695661805198082989317374731478225725 : Int) * ((693 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G013082F02AtanDown * q11EdgeS002G013082F02AtanH0) + ((q11EdgeS002G013082F02AtanDown * q11EdgeS002G013082F02AtanP6) / (13 : Rat))) = N3.frac (126203078425800073519918293394042787880321192448410757985124895860834350607727772319198427517126989423872577175370974011695661805198082989317374731478225725) (((9009 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((36774540051 : Int) * 549755813888 - (18387270025 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS002G013082F02AtanUp - q11EdgeS002G013082F02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt47 : ((126203078425800073519918293394042787880321192448410757985124895860834350607727772319198427517126989423872577175370974011695661805198082989317374731478225725 : Int) * 1099511627776 + (1 : Int) * ((9009 * 2 ^ 507 : Nat) : Int)) * (((9009 * 2 ^ 507 : Nat) : Int) : Int) = (126203078429233158565059501159242593720556377415267340097828597655034807767061875590075779625484391484724505784767810049595167697002903645188310786449462077 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G013082F02AtanDown * q11EdgeS002G013082F02AtanH0) + ((q11EdgeS002G013082F02AtanDown * q11EdgeS002G013082F02AtanP6) / (13 : Rat))) + (q11EdgeS002G013082F02AtanUp - q11EdgeS002G013082F02AtanDown)) = N3.frac (126203078429233158565059501159242593720556377415267340097828597655034807767061875590075779625484391484724505784767810049595167697002903645188310786449462077) (((9009 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G013082F02AtanSeries.lo = N3.frac (126203078425800073481856650413562743135076807617024410742797949145247634071413273054257392422485564550095354269875042948632772181129411843282180334505569475) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_191b6ef9dda5cb96
  have hBridge52 : q11EdgeS002G013082F02AtanSeries.hi = N3.frac (126203078429233158565059501159242593720556377415267340097828597655034807767061875590075779625484391484724505784767810049595167697002903645188310786449462077) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_05a88a6ea6b05d7b
  have hInt53 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt54 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt55 : (126203078425800073481856650413562743135076807617024410742797949145247634071413273054257392422485564550095354269875042948632772181129411843282180334505569475 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) = (126203078425800073481856650413562743135076807617024410742797949145247634071413273054257392422485564550095354269875042948632772181129411843282180334505569475 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G013082F02AtanDown * q11EdgeS002G013082F02AtanH0) - ((q11EdgeS002G013082F02AtanDown * q11EdgeS002G013082F02AtanP6) / (13 : Rat))) = q11EdgeS002G013082F02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt58 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt59 : (126203078429233158565059501159242593720556377415267340097828597655034807767061875590075779625484391484724505784767810049595167697002903645188310786449462077 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) = (126203078429233158565059501159242593720556377415267340097828597655034807767061875590075779625484391484724505784767810049595167697002903645188310786449462077 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G013082F02AtanDown * q11EdgeS002G013082F02AtanH0) + ((q11EdgeS002G013082F02AtanDown * q11EdgeS002G013082F02AtanP6) / (13 : Rat))) + (q11EdgeS002G013082F02AtanUp - q11EdgeS002G013082F02AtanDown)) = q11EdgeS002G013082F02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_7331a7ae94e86f62 : q11EdgeS002G013082F02AtanShifted.lo = N3.frac (126203078425800073481856650413562743135076807617024410742797949145247634071413273054257392422485564550095354269875042948632772181129411843282180334505569475) (((9009 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G013082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_93941353fa5b449c : q11EdgeS002G013082F02AtanShifted.hi = N3.frac (126203078429233158565059501159242593720556377415267340097828597655034807767061875590075779625484391484724505784767810049595167697002903645188310786449462077) (((9009 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G013082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G013082F02AtanShifted_exact : atanS q11EdgeS002G013082F02AtanReduced = q11EdgeS002G013082F02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G013082F02AtanReduced q11EdgeS002G013082F02AtanRatio q11EdgeS002G013082F02AtanIndex q11EdgeS002G013082F02AtanSeries q11EdgeS002G013082F02AtanShifted
    q11EdgeS002G013082F02AtanIndex_exact q11EdgeS002G013082F02AtanRatio_exact q11EdgeS002G013082F02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G013082F02AtanSeries.lo = N3.frac (126203078425800073481856650413562743135076807617024410742797949145247634071413273054257392422485564550095354269875042948632772181129411843282180334505569475) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_191b6ef9dda5cb96
  have hBridge5 : q11EdgeS002G013082F02AtanSeries.hi = N3.frac (126203078429233158565059501159242593720556377415267340097828597655034807767061875590075779625484391484724505784767810049595167697002903645188310786449462077) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_05a88a6ea6b05d7b
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt8 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt9 : ((0 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) + (126203078425800073481856650413562743135076807617024410742797949145247634071413273054257392422485564550095354269875042948632772181129411843282180334505569475 : Int) * 1) * (((9009 * 2 ^ 507 : Nat) : Int) : Int) = (126203078425800073481856650413562743135076807617024410742797949145247634071413273054257392422485564550095354269875042948632772181129411843282180334505569475 : Int) * 1 * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G013082F02AtanSeries.lo) = N3.frac (126203078425800073481856650413562743135076807617024410742797949145247634071413273054257392422485564550095354269875042948632772181129411843282180334505569475) (((9009 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt13 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt14 : ((0 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) + (126203078429233158565059501159242593720556377415267340097828597655034807767061875590075779625484391484724505784767810049595167697002903645188310786449462077 : Int) * 1) * (((9009 * 2 ^ 507 : Nat) : Int) : Int) = (126203078429233158565059501159242593720556377415267340097828597655034807767061875590075779625484391484724505784767810049595167697002903645188310786449462077 : Int) * 1 * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G013082F02AtanSeries.hi) = N3.frac (126203078429233158565059501159242593720556377415267340097828597655034807767061875590075779625484391484724505784767810049595167697002903645188310786449462077) (((9009 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G013082F02AtanShifted.lo = N3.frac (126203078425800073481856650413562743135076807617024410742797949145247634071413273054257392422485564550095354269875042948632772181129411843282180334505569475) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_7331a7ae94e86f62
  have hBridge17 : q11EdgeS002G013082F02AtanShifted.hi = N3.frac (126203078429233158565059501159242593720556377415267340097828597655034807767061875590075779625484391484724505784767810049595167697002903645188310786449462077) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_93941353fa5b449c
  have hInt18 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt19 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt20 : (126203078425800073481856650413562743135076807617024410742797949145247634071413273054257392422485564550095354269875042948632772181129411843282180334505569475 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) = (126203078425800073481856650413562743135076807617024410742797949145247634071413273054257392422485564550095354269875042948632772181129411843282180334505569475 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G013082F02AtanSeries.lo) = q11EdgeS002G013082F02AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt23 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt24 : (126203078429233158565059501159242593720556377415267340097828597655034807767061875590075779625484391484724505784767810049595167697002903645188310786449462077 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) = (126203078429233158565059501159242593720556377415267340097828597655034807767061875590075779625484391484724505784767810049595167697002903645188310786449462077 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G013082F02AtanSeries.hi) = q11EdgeS002G013082F02AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G013082F02AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_14d7acf2c9aeee41 : q11EdgeS002G013082F02AtanPositive.lo = N3.frac (553427544027009397078325316197805348515832750601893030044693343922915953035757231471798643396919896173082805792873628818456984659260607984450364574439617502568448968069971) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G013082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_87cfba1b2758d09d : q11EdgeS002G013082F02AtanPositive.hi = N3.frac (553427544027336801587114038748871090010386013162224720589099784138330041755722192006307572802223569277959602027235446393348713243907673390956734636413751639326410192743597) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G013082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G013082F02AtanPositive_exact : atanP q11EdgeS002G013082F02AtanMagnitude = q11EdgeS002G013082F02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G013082F02AtanMagnitude q11EdgeS002G013082F02AtanReduced q11EdgeS002G013082F02AtanShifted q11EdgeS002G013082F02AtanPositive
    q11EdgeS002G013082F02AtanReduced_exact q11EdgeS002G013082F02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G013082F02AtanMagnitude = N3.frac (384259859445661210949) (12852051068750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (12852051068750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12852051068749999999 rfl
  have hInt7 : (1 : Int) * 12852051068750000000 < (384259859445661210949 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 371407808376911210948 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G013082F02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G013082F02AtanShifted.lo = N3.frac (126203078425800073481856650413562743135076807617024410742797949145247634071413273054257392422485564550095354269875042948632772181129411843282180334505569475) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_7331a7ae94e86f62
  have hBridge24 : q11EdgeS002G013082F02AtanShifted.hi = N3.frac (126203078429233158565059501159242593720556377415267340097828597655034807767061875590075779625484391484724505784767810049595167697002903645188310786449462077) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_93941353fa5b449c
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) - (126203078429233158565059501159242593720556377415267340097828597655034807767061875590075779625484391484724505784767810049595167697002903645188310786449462077 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (553427544027009397078325316197805348515832750601893030044693343922915953035757231471798643396919896173082805792873628818456984659260607984450364574439617502568448968069971 : Int) * 100000000000000000000 * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G013082F02AtanShifted.hi) = N3.frac (553427544027009397078325316197805348515832750601893030044693343922915953035757231471798643396919896173082805792873628818456984659260607984450364574439617502568448968069971) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt42 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) - (126203078425800073481856650413562743135076807617024410742797949145247634071413273054257392422485564550095354269875042948632772181129411843282180334505569475 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (553427544027336801587114038748871090010386013162224720589099784138330041755722192006307572802223569277959602027235446393348713243907673390956734636413751639326410192743597 : Int) * 200000000000000000000 * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G013082F02AtanShifted.lo) = N3.frac (553427544027336801587114038748871090010386013162224720589099784138330041755722192006307572802223569277959602027235446393348713243907673390956734636413751639326410192743597) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G013082F02AtanPositive.lo = N3.frac (553427544027009397078325316197805348515832750601893030044693343922915953035757231471798643396919896173082805792873628818456984659260607984450364574439617502568448968069971) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_14d7acf2c9aeee41
  have hBridge46 : q11EdgeS002G013082F02AtanPositive.hi = N3.frac (553427544027336801587114038748871090010386013162224720589099784138330041755722192006307572802223569277959602027235446393348713243907673390956734636413751639326410192743597) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_87cfba1b2758d09d
  have hInt47 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (553427544027009397078325316197805348515832750601893030044693343922915953035757231471798643396919896173082805792873628818456984659260607984450364574439617502568448968069971 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (553427544027009397078325316197805348515832750601893030044693343922915953035757231471798643396919896173082805792873628818456984659260607984450364574439617502568448968069971 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G013082F02AtanShifted.hi) = q11EdgeS002G013082F02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (553427544027336801587114038748871090010386013162224720589099784138330041755722192006307572802223569277959602027235446393348713243907673390956734636413751639326410192743597 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (553427544027336801587114038748871090010386013162224720589099784138330041755722192006307572802223569277959602027235446393348713243907673390956734636413751639326410192743597 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G013082F02AtanShifted.lo) = q11EdgeS002G013082F02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G013082F02AtanValue_exact : atanI q11EdgeS002G013082F02AtanArgument = q11EdgeS002G013082F02AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G013082F02AtanArgument q11EdgeS002G013082F02AtanMagnitude q11EdgeS002G013082F02AtanPositive q11EdgeS002G013082F02AtanValue
    q11EdgeS002G013082F02AtanMagnitude_exact q11EdgeS002G013082F02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G013082F02AtanArgument = N3.frac (384259859445661210949) (12852051068750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (12852051068750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12852051068749999999 rfl
  have hInt7 : (0 : Int) * 12852051068750000000 ≤ (384259859445661210949 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 384259859445661210949 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G013082F02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G013082F02AtanPositive.lo = N3.frac (553427544027009397078325316197805348515832750601893030044693343922915953035757231471798643396919896173082805792873628818456984659260607984450364574439617502568448968069971) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_14d7acf2c9aeee41
  have hBridge10 : q11EdgeS002G013082F02AtanPositive.hi = N3.frac (553427544027336801587114038748871090010386013162224720589099784138330041755722192006307572802223569277959602027235446393348713243907673390956734636413751639326410192743597) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_87cfba1b2758d09d
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1690347989563 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) ≤ (553427544027009397078325316197805348515832750601893030044693343922915953035757231471798643396919896173082805792873628818456984659260607984450364574439617502568448968069971 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 357816929547138947854738646044671841557696855337855423846155283675711166683119789534741378705198148915699329382116828640882663669936731651966967242517585742201263275114496 rfl
  have hInt13 : (553427544027009397078325316197805348515832750601893030044693343922915953035757231471798643396919896173082805792873628818456984659260607984450364574439617502568448968069971 : Int) * 1099511627776 < ((1690347989563 : Int)+1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2168128882259759505476514828373089622963889203184257409398572954880500453229246902555743630789040436990345145534400359630498735115532825784945660957614257798736724885503 rfl
  have hBridge14 : (rdn q11EdgeS002G013082F02AtanPositive.lo) = N3.frac (1690347989563) 1099511627776 := root129_rdn_cert (1690347989563 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1690347989565 : Int)-1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) < (553427544027336801587114038748871090010386013162224720589099784138330041755722192006307572802223569277959602027235446393348713243907673390956734636413751639326410192743597 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 357816935517230270688456199436311666018850587755048435578174201417473486528282744329957519504089151138038881165634882704052988834242555328429279053956927210190240871350271 rfl
  have hInt17 : (553427544027336801587114038748871090010386013162224720589099784138330041755722192006307572802223569277959602027235446393348713243907673390956734636413751639326410192743597 : Int) * 1099511627776 ≤ (1690347989565 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2168122912168436671758961436733265161810156785991245677379655213118180608066292107339602831898038214650793362016346296460173570809709149322633849518272789809759128649728 rfl
  have hBridge18 : (rup q11EdgeS002G013082F02AtanPositive.hi) = N3.frac (1690347989565) 1099511627776 := root129_rup_cert (1690347989565 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G013082F02AtanValue.lo = N3.frac (1690347989563) (1099511627776) := rfl
  have hBridge20 : q11EdgeS002G013082F02AtanValue.hi = N3.frac (1690347989565) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1690347989563 : Int) * 1099511627776 = (1690347989563 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G013082F02AtanPositive.lo) = q11EdgeS002G013082F02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1690347989565 : Int) * 1099511627776 = (1690347989565 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G013082F02AtanPositive.hi) = q11EdgeS002G013082F02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G013082F02 : EV := ⟨⟨((3442473264513 : Rat) / 1099511627776), ((3442473264639 : Rat) / 1099511627776)⟩, ⟨((3492974039837 : Rat) / 2199023255552), ((218310877493 : Rat) / 137438953472)⟩, ⟨((1690347989563 : Rat) / 1099511627776), ((1690347989565 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS002G013082F02AtU_exact : edge q11EdgeS002G013082F02U q11EdgeS002G013082Y = q11EdgeS002G013082F02 := by
  refine q11Edge082_exact q11EdgeS002G013082F02U q11EdgeS002G013082Y q11EdgeS002G013082F02LogArgument q11EdgeS002G013082F02AtanArgument q11EdgeS002G013082F02LogValue q11EdgeS002G013082F02AtanValue q11EdgeS002G013082F02
    q11EdgeS002G013082F02LogArgument_exact q11EdgeS002G013082F02AtanArgument_exact q11EdgeS002G013082F02LogValue_exact q11EdgeS002G013082F02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G013082F02U = N3.frac (384259859445661210949) (78528165991004005000) := rfl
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
  have hInt18 : (0 : Int) * 78528165991004005000 ≤ (384259859445661210949 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 384259859445661210949 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G013082F02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (15705633198200801 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15705633198200800 rfl
  have hInt22 : (0 : Int) * 15705633198200801 ≤ (2570410213750000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2570410213750000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G013082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G013082F02LogValue.lo = N3.frac (3492974039837) (1099511627776) := rfl
  have hBridge25 : q11EdgeS002G013082F02LogValue.hi = N3.frac (218310877493) (68719476736) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (3492974039837 : Int) * (2199023255552 : Int) = (3492974039837 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G013082F02LogValue.lo) = N3.frac (3492974039837) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (218310877493 : Int) * (137438953472 : Int) = (218310877493 : Int) * 2 * 68719476736 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G013082F02LogValue.hi) = N3.frac (218310877493) (137438953472) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G013082F02AtanValue.lo = N3.frac (1690347989563) (1099511627776) := rfl
  have hBridge37 : q11EdgeS002G013082F02AtanValue.hi = N3.frac (1690347989565) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((3492974039837 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1293950784285 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G013082F02LogValue.lo) - (1 : Rat)) = N3.frac (1293950784285) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (78528165991004005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (34537052646013095084034097152000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (384259859445661210949 : Int) * (1293950784285 : Int) * (34537052646013095084034097152000 : Int) = (99442669299791437849572275827293 : Int) * 78528165991004005000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS002G013082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G013082F02LogValue.lo) - (1 : Rat))) = N3.frac (99442669299791437849572275827293) (34537052646013095084034097152000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (15705633198200801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1079282895187909221376065536 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (2570410213750000 : Int) * (1690347989563 : Int) * (1079282895187909221376065536 : Int) = (271555483572782099943203125 : Int) * 15705633198200801 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS002G013082Y * q11EdgeS002G013082F02AtanValue.lo) = N3.frac (271555483572782099943203125) (1079282895187909221376065536) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (34537052646013095084034097152000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1079282895187909221376065536 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (34537052646013095084034097152000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((99442669299791437849572275827293 : Int) * 1079282895187909221376065536 + (271555483572782099943203125 : Int) * 34537052646013095084034097152000) * (34537052646013095084034097152000 : Int) = (108132444774120465047754775827293 : Int) * 34537052646013095084034097152000 * 1079282895187909221376065536 := rfl
  have hBridge57 : ((q11EdgeS002G013082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G013082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS002G013082Y * q11EdgeS002G013082F02AtanValue.lo)) = N3.frac (108132444774120465047754775827293) (34537052646013095084034097152000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((218310877493 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (80871924021 : Int) * 137438953472 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G013082F02LogValue.hi) - (1 : Rat)) = N3.frac (80871924021) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (78528165991004005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (10792828951879092213760655360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (384259859445661210949 : Int) * (80871924021 : Int) * (10792828951879092213760655360000 : Int) = (31075834157409652629974381305929 : Int) * 78528165991004005000 * 137438953472 := rfl
  have hBridge67 : (q11EdgeS002G013082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G013082F02LogValue.hi) - (1 : Rat))) = N3.frac (31075834157409652629974381305929) (10792828951879092213760655360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (15705633198200801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1079282895187909221376065536 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (2570410213750000 : Int) * (1690347989565 : Int) * (1079282895187909221376065536 : Int) = (271555483573103401219921875 : Int) * 15705633198200801 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS002G013082Y * q11EdgeS002G013082F02AtanValue.hi) = N3.frac (271555483573103401219921875) (1079282895187909221376065536) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (10792828951879092213760655360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1079282895187909221376065536 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (10792828951879092213760655360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((31075834157409652629974381305929 : Int) * 1079282895187909221376065536 + (271555483573103401219921875 : Int) * 10792828951879092213760655360000) * (10792828951879092213760655360000 : Int) = (33791388993140686642173600055929 : Int) * 10792828951879092213760655360000 * 1079282895187909221376065536 := rfl
  have hBridge77 : ((q11EdgeS002G013082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G013082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS002G013082Y * q11EdgeS002G013082F02AtanValue.hi)) = N3.frac (33791388993140686642173600055929) (10792828951879092213760655360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (34537052646013095084034097152000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (3442473264513 : Int) * 34537052646013095084034097152000 ≤ (108132444774120465047754775827293 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13573135289036655696867510714368 rfl
  have hInt80 : (108132444774120465047754775827293 : Int) * 1099511627776 < ((3442473264513 : Int)+1) * 34537052646013095084034097152000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 20963917356976439387166586437631 rfl
  have hBridge81 : (rdn ((q11EdgeS002G013082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G013082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS002G013082Y * q11EdgeS002G013082F02AtanValue.lo))) = N3.frac (3442473264513) 1099511627776 := root129_rdn_cert (3442473264513 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (10792828951879092213760655360000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((3442473264639 : Int)-1) * 10792828951879092213760655360000 < (33791388993140686642173600055929 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5383690750144843970906270203903 rfl
  have hInt84 : (33791388993140686642173600055929 : Int) * 1099511627776 ≤ (3442473264639 : Int) * 10792828951879092213760655360000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5409138201734248242854385156096 rfl
  have hBridge85 : (rup ((q11EdgeS002G013082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G013082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS002G013082Y * q11EdgeS002G013082F02AtanValue.hi))) = N3.frac (3442473264639) 1099511627776 := root129_rup_cert (3442473264639 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G013082F02.g.lo = N3.frac (3442473264513) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (3442473264513 : Int) * 1099511627776 = (3442473264513 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G013082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G013082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS002G013082Y * q11EdgeS002G013082F02AtanValue.lo))) = q11EdgeS002G013082F02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G013082F02.g.hi = N3.frac (3442473264639) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3442473264639 : Int) * 1099511627776 = (3442473264639 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G013082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G013082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS002G013082Y * q11EdgeS002G013082F02AtanValue.hi))) = q11EdgeS002G013082F02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G013082F02.l.lo = N3.frac (3492974039837) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (3492974039837 : Int) * 2199023255552 = (3492974039837 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G013082F02LogValue.lo) = q11EdgeS002G013082F02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G013082F02.l.hi = N3.frac (218310877493) (137438953472) := rfl
  have hInt102 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (218310877493 : Int) * 137438953472 = (218310877493 : Int) * 137438953472 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G013082F02LogValue.hi) = q11EdgeS002G013082F02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G013082F02.a.lo = N3.frac (1690347989563) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1690347989563 : Int) * 1099511627776 = (1690347989563 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS002G013082F02AtanValue.lo = q11EdgeS002G013082F02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G013082F02.a.hi = N3.frac (1690347989565) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1690347989565 : Int) * 1099511627776 = (1690347989565 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS002G013082F02AtanValue.hi = q11EdgeS002G013082F02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G013082F02_exact : edge (q11EdgeS002G013082X + frequencyEdge 2) q11EdgeS002G013082Y = q11EdgeS002G013082F02 := by
  rw [q11EdgeS002G013082F02U_exact]
  exact q11EdgeS002G013082F02AtU_exact

end Li2Lean.P0.Q11Data
end
