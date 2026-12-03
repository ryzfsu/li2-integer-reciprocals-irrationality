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
def q11EdgeS002G013082P01U : Rat := ((79245691110762348287 : Rat) / 39264082995502002500)
def q11EdgeS002G013082P01LogArgument : Rat := ((6321173363790798170146901057050691834369 : Rat) / 1541668213477669505672646981510006250000)
def q11EdgeS002G013082P01AtanArgument : Rat := ((79245691110762348287 : Rat) / 6426025534375000000)
theorem q11EdgeS002G013082P01U_exact : q11EdgeS002G013082X - pinnedEdge 1 = q11EdgeS002G013082P01U := by
  have hBridge1 : q11EdgeS002G013082X = N3.frac (187939444468151198449) (78528165991004005000) := rfl
  have hBridge2 : pinnedEdge 1 = N3.frac (12) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (78528165991004005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (39264082995502002500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((187939444468151198449 : Int) * 32 - (12 : Int) * 78528165991004005000) * (39264082995502002500 : Int) = (79245691110762348287 : Int) * 78528165991004005000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G013082X - pinnedEdge 1) = N3.frac (79245691110762348287) (39264082995502002500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G013082P01U = N3.frac (79245691110762348287) (39264082995502002500) := rfl
  have hInt9 : (39264082995502002500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (39264082995502002500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (79245691110762348287 : Int) * 39264082995502002500 = (79245691110762348287 : Int) * 39264082995502002500 := rfl
  have hBridge12 : (q11EdgeS002G013082X - pinnedEdge 1) = q11EdgeS002G013082P01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G013082P01LogArgument_exact : q11EdgeS002G013082P01U ^ 2 + q11EdgeS002G013082Y ^ 2 = q11EdgeS002G013082P01LogArgument := by
  have hBridge1 : q11EdgeS002G013082P01U = N3.frac (79245691110762348287) (39264082995502002500) := rfl
  have hInt2 : (39264082995502002500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (39264082995502002500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1541668213477669505672646981510006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (79245691110762348287 : Int) * (79245691110762348287 : Int) * (1541668213477669505672646981510006250000 : Int) = (6279879559622358665840260432050691834369 : Int) * 39264082995502002500 * 39264082995502002500 := rfl
  have hBridge6 : (q11EdgeS002G013082P01U * q11EdgeS002G013082P01U) = N3.frac (6279879559622358665840260432050691834369) (1541668213477669505672646981510006250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G013082P01U ^ 2) = (q11EdgeS002G013082P01U * q11EdgeS002G013082P01U) := pow_two q11EdgeS002G013082P01U
  have hBridge8 : (q11EdgeS002G013082P01U ^ 2) = N3.frac (6279879559622358665840260432050691834369) (1541668213477669505672646981510006250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G013082Y = N3.frac (2570410213750000) (15705633198200801) := rfl
  have hInt10 : (15705633198200801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (15705633198200801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (246666914156427120907623517041601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2570410213750000 : Int) * (2570410213750000 : Int) * (246666914156427120907623517041601 : Int) = (6607008666950320689062500000000 : Int) * 15705633198200801 * 15705633198200801 := rfl
  have hBridge14 : (q11EdgeS002G013082Y * q11EdgeS002G013082Y) = N3.frac (6607008666950320689062500000000) (246666914156427120907623517041601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G013082Y ^ 2) = (q11EdgeS002G013082Y * q11EdgeS002G013082Y) := pow_two q11EdgeS002G013082Y
  have hBridge16 : (q11EdgeS002G013082Y ^ 2) = N3.frac (6607008666950320689062500000000) (246666914156427120907623517041601) := hBridge15.trans hBridge14
  have hInt17 : (1541668213477669505672646981510006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (246666914156427120907623517041601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1541668213477669505672646981510006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((6279879559622358665840260432050691834369 : Int) * 246666914156427120907623517041601 + (6607008666950320689062500000000 : Int) * 1541668213477669505672646981510006250000) * (1541668213477669505672646981510006250000 : Int) = (6321173363790798170146901057050691834369 : Int) * 1541668213477669505672646981510006250000 * 246666914156427120907623517041601 := rfl
  have hBridge21 : ((q11EdgeS002G013082P01U ^ 2) + (q11EdgeS002G013082Y ^ 2)) = N3.frac (6321173363790798170146901057050691834369) (1541668213477669505672646981510006250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G013082P01LogArgument = N3.frac (6321173363790798170146901057050691834369) (1541668213477669505672646981510006250000) := rfl
  have hInt23 : (1541668213477669505672646981510006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1541668213477669505672646981510006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6321173363790798170146901057050691834369 : Int) * 1541668213477669505672646981510006250000 = (6321173363790798170146901057050691834369 : Int) * 1541668213477669505672646981510006250000 := rfl
  have hBridge26 : ((q11EdgeS002G013082P01U ^ 2) + (q11EdgeS002G013082Y ^ 2)) = q11EdgeS002G013082P01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G013082P01AtanArgument_exact : q11EdgeS002G013082P01U / q11EdgeS002G013082Y = q11EdgeS002G013082P01AtanArgument := by
  have hBridge1 : q11EdgeS002G013082P01U = N3.frac (79245691110762348287) (39264082995502002500) := rfl
  have hBridge2 : q11EdgeS002G013082Y = N3.frac (2570410213750000) (15705633198200801) := rfl
  have hInt3 : (39264082995502002500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (15705633198200801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (6426025534375000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (2570410213750000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (79245691110762348287 : Int) * 15705633198200801 * (6426025534375000000 : Int) = (79245691110762348287 : Int) * 39264082995502002500 * (2570410213750000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G013082P01U / q11EdgeS002G013082Y) = N3.frac (79245691110762348287) (6426025534375000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G013082P01AtanArgument = N3.frac (79245691110762348287) (6426025534375000000) := rfl
  have hInt10 : (6426025534375000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (6426025534375000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (79245691110762348287 : Int) * 6426025534375000000 = (79245691110762348287 : Int) * 6426025534375000000 := rfl
  have hBridge13 : (q11EdgeS002G013082P01U / q11EdgeS002G013082Y) = q11EdgeS002G013082P01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G013082P01LogK : Int := 2
def q11EdgeS002G013082P01LogDown : Rat := ((1127058914803 : Rat) / 1099511627776)
def q11EdgeS002G013082P01LogUp : Rat := ((281764728701 : Rat) / 274877906944)
def q11EdgeS002G013082P01LogY : Rat := ((27547287027 : Rat) / 2226570542579)
theorem q11EdgeS002G013082P01LogK_exact : logRed q11EdgeS002G013082P01LogArgument = q11EdgeS002G013082P01LogK := by
  have hBridge1 : q11EdgeS002G013082P01LogArgument = N3.frac (6321173363790798170146901057050691834369) (1541668213477669505672646981510006250000) := rfl
  have hInt2 : (1541668213477669505672646981510006250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-245007106201474878953081401914117644271 : Int) * 6321173363790798170146901057050691834369 + (1004582166331769610540532079784424492159 : Int) * 1541668213477669505672646981510006250000 = 1 := rfl
  have hBridge4 : q11EdgeS002G013082P01LogArgument.num = (6321173363790798170146901057050691834369 : Int) ∧ q11EdgeS002G013082P01LogArgument.den = (1541668213477669505672646981510006250000 : Nat) := N3.canonical hInt2 (-245007106201474878953081401914117644271) (1004582166331769610540532079784424492159) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 132 ≤ 6321173363790798170146901057050691834369 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (6321173363790798170146901057050691834369 : Nat) < 2 ^ (132 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 6321173363790798170146901057050691834369 = 132 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 130 ≤ 1541668213477669505672646981510006250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1541668213477669505672646981510006250000 : Nat) < 2 ^ (130 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1541668213477669505672646981510006250000 = 130 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (1541668213477669505672646981510006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6166672853910678022690587926040025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (6321173363790798170146901057050691834369 : Int) * 1 * (6166672853910678022690587926040025000000 : Int) = (6321173363790798170146901057050691834369 : Int) * 1541668213477669505672646981510006250000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS002G013082P01LogArgument / pow2z (2 : Int)) = N3.frac (6321173363790798170146901057050691834369) (6166672853910678022690587926040025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (6166672853910678022690587926040025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6166672853910678022690587926040024999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (6321173363790798170146901057050691834369 : Int) * 3 ≤ (4 : Int) * 6166672853910678022690587926040025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5703171324270317580321648533008024496893 rfl
  have hBridge42 : (q11EdgeS002G013082P01LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (6166672853910678022690587926040025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6166672853910678022690587926040024999999 rfl
  have hInt45 : (2 : Int) * 6166672853910678022690587926040025000000 ≤ (6321173363790798170146901057050691834369 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6630174383551038465059527319072025503107 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G013082P01LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (132 : Int) - 130 = 2 := rfl
  have he : (Nat.log2 q11EdgeS002G013082P01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G013082P01LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 6321173363790798170146901057050691834369 : Int) - (Nat.log2 1541668213477669505672646981510006250000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G013082P01LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS002G013082P01LogDown_exact : rdn (q11EdgeS002G013082P01LogArgument / pow2z q11EdgeS002G013082P01LogK) = q11EdgeS002G013082P01LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G013082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G013082P01LogK]
  have hBridge8 : pow2z q11EdgeS002G013082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G013082P01LogArgument = N3.frac (6321173363790798170146901057050691834369) (1541668213477669505672646981510006250000) := rfl
  have hInt10 : (1541668213477669505672646981510006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6166672853910678022690587926040025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6321173363790798170146901057050691834369 : Int) * 1 * (6166672853910678022690587926040025000000 : Int) = (6321173363790798170146901057050691834369 : Int) * 1541668213477669505672646981510006250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G013082P01LogArgument / pow2z q11EdgeS002G013082P01LogK) = N3.frac (6321173363790798170146901057050691834369) (6166672853910678022690587926040025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6166672853910678022690587926040025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1127058914803 : Int) * 6166672853910678022690587926040025000000 ≤ (6321173363790798170146901057050691834369 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2226187040905552115096218911020496833344 rfl
  have hInt18 : (6321173363790798170146901057050691834369 : Int) * 1099511627776 < ((1127058914803 : Int)+1) * 6166672853910678022690587926040025000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3940485813005125907594369015019528166655 rfl
  have hBridge19 : (rdn (q11EdgeS002G013082P01LogArgument / pow2z q11EdgeS002G013082P01LogK)) = N3.frac (1127058914803) 1099511627776 := root129_rdn_cert (1127058914803 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G013082P01LogDown = N3.frac (1127058914803) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1127058914803 : Int) * 1099511627776 = (1127058914803 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G013082P01LogArgument / pow2z q11EdgeS002G013082P01LogK)) = q11EdgeS002G013082P01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G013082P01LogUp_exact : rup (q11EdgeS002G013082P01LogArgument / pow2z q11EdgeS002G013082P01LogK) = q11EdgeS002G013082P01LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G013082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G013082P01LogK]
  have hBridge8 : pow2z q11EdgeS002G013082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G013082P01LogArgument = N3.frac (6321173363790798170146901057050691834369) (1541668213477669505672646981510006250000) := rfl
  have hInt10 : (1541668213477669505672646981510006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6166672853910678022690587926040025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6321173363790798170146901057050691834369 : Int) * 1 * (6166672853910678022690587926040025000000 : Int) = (6321173363790798170146901057050691834369 : Int) * 1541668213477669505672646981510006250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G013082P01LogArgument / pow2z q11EdgeS002G013082P01LogK) = N3.frac (6321173363790798170146901057050691834369) (6166672853910678022690587926040025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6166672853910678022690587926040025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1127058914804 : Int)-1) * 6166672853910678022690587926040025000000 < (6321173363790798170146901057050691834369 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2226187040905552115096218911020496833343 rfl
  have hInt18 : (6321173363790798170146901057050691834369 : Int) * 1099511627776 ≤ (1127058914804 : Int) * 6166672853910678022690587926040025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3940485813005125907594369015019528166656 rfl
  have hBridge19 : (rup (q11EdgeS002G013082P01LogArgument / pow2z q11EdgeS002G013082P01LogK)) = N3.frac (1127058914804) 1099511627776 := root129_rup_cert (1127058914804 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G013082P01LogUp = N3.frac (281764728701) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1127058914804 : Int) * 274877906944 = (281764728701 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G013082P01LogArgument / pow2z q11EdgeS002G013082P01LogK)) = q11EdgeS002G013082P01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G013082P01LogY_exact : logCoordinate q11EdgeS002G013082P01LogDown = q11EdgeS002G013082P01LogY := by
  have hBridge1 : q11EdgeS002G013082P01LogDown = N3.frac (1127058914803) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1127058914803 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (27547287027 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS002G013082P01LogDown - (1 : Rat)) = N3.frac (27547287027) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1127058914803 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2226570542579 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS002G013082P01LogDown + (1 : Rat)) = N3.frac (2226570542579) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2226570542579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2226570542579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (27547287027 : Int) * 1099511627776 * (2226570542579 : Int) = (27547287027 : Int) * 1099511627776 * (2226570542579 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G013082P01LogDown - (1 : Rat)) / (q11EdgeS002G013082P01LogDown + (1 : Rat))) = N3.frac (27547287027) (2226570542579) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G013082P01LogDown = ((q11EdgeS002G013082P01LogDown - (1 : Rat)) / (q11EdgeS002G013082P01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G013082P01LogDown = N3.frac (27547287027) (2226570542579) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G013082P01LogY = N3.frac (27547287027) (2226570542579) := rfl
  have hInt23 : (2226570542579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2226570542579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (27547287027 : Int) * 2226570542579 = (27547287027 : Int) * 2226570542579 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G013082P01LogDown = q11EdgeS002G013082P01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G013082P01LogH0 : Rat := ((1153048248997564660698637399955780137024755958644806418231433207760568198827670551674344995862614577621056999366030787072085612 : Rat) / 1152989414953126515951661668191441841953392042085215769346598945549401003951500436901515418943060996573800396495805599138797385)
def q11EdgeS002G013082P01LogH1 : Rat := ((232590670485585256816279697604137712578995341480291439359194811694044527011781224480975519554615108289 : Rat) / 697707926345337053764136645035720782030219847431587336728827462474894264949948673158149147559986377955)
def q11EdgeS002G013082P01LogH2 : Rat := ((9383329477301109875975872761743459393847268642320576669975793445212819671392 : Rat) / 46911517734474068266427245296877659748787139761651449824805317096288380950585)
def q11EdgeS002G013082P01LogH3 : Rat := ((270389752906712294863046328025063387138698232973095 : Rat) / 1892502934010776342603313144530672988069995213166237)
def q11EdgeS002G013082P01LogH4 : Rat := ((54540609869088898274172212 : Rat) / 490804021726973702745152859)
def q11EdgeS002G013082P01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G013082P01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G013082P01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G013082P01LogP1 : Rat := ((758853022547922498729 : Rat) / 4957616381080542451971241)
def q11EdgeS002G013082P01LogP2 : Rat := ((575857909830117772264804682689431006615441 : Rat) / 24577960181958134319523547331567181663246691080081)
def q11EdgeS002G013082P01LogP3 : Rat := ((436991515432713882966032119378308562032962403736684161914274489 : Rat) / 121848098011620956536174663108773142204641921458834934609883940509839950521)
def q11EdgeS002G013082P01LogP4 : Rat := ((331612332313912050809392753563770602227422433038642528845702613472304251906059624481 : Rat) / 604076126705919527068516575788502841584605928512196828336647153657917112510778071998397530354966561)
def q11EdgeS002G013082P01LogP5 : Rat := ((251645020690578270129715438315395875650846352601368958427845298566100830929753210891291282004088939784649 : Rat) / 2994777701176951989484835501795952836242576732688872128172984274154288321951949186757182906345612978113767263625469088672201)
def q11EdgeS002G013082P01LogP6 : Rat := ((190961584560179815744959443283116775279480146106659098120960642733219001749547301856653250413924324733411125541235299236211121 : Rat) / 14846958989049586901882148422005209606325310960538992428276128489264805866369684936171610481742013081010619273267882669542597074241840627255728171441)
theorem q11EdgeS002G013082P01LogH6_exact : hsum (q11EdgeS002G013082P01LogY ^ 2) 6 0 = q11EdgeS002G013082P01LogH6 := by
  have hBridge1 : q11EdgeS002G013082P01LogY = N3.frac (27547287027) (2226570542579) := rfl
  have hInt2 : (2226570542579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2226570542579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4957616381080542451971241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (27547287027 : Int) * (27547287027 : Int) * (4957616381080542451971241 : Int) = (758853022547922498729 : Int) * 2226570542579 * 2226570542579 := rfl
  have hBridge6 : (q11EdgeS002G013082P01LogY * q11EdgeS002G013082P01LogY) = N3.frac (758853022547922498729) (4957616381080542451971241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G013082P01LogY ^ 2) = (q11EdgeS002G013082P01LogY * q11EdgeS002G013082P01LogY) := pow_two q11EdgeS002G013082P01LogY
  have hBridge8 : (q11EdgeS002G013082P01LogY ^ 2) = N3.frac (758853022547922498729) (4957616381080542451971241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G013082P01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G013082P01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G013082P01LogH5_exact : hsum (q11EdgeS002G013082P01LogY ^ 2) 5 1 = q11EdgeS002G013082P01LogH5 := by
  have hBridge1 : q11EdgeS002G013082P01LogY = N3.frac (27547287027) (2226570542579) := rfl
  have hInt2 : (2226570542579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2226570542579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4957616381080542451971241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (27547287027 : Int) * (27547287027 : Int) * (4957616381080542451971241 : Int) = (758853022547922498729 : Int) * 2226570542579 * 2226570542579 := rfl
  have hBridge6 : (q11EdgeS002G013082P01LogY * q11EdgeS002G013082P01LogY) = N3.frac (758853022547922498729) (4957616381080542451971241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G013082P01LogY ^ 2) = (q11EdgeS002G013082P01LogY * q11EdgeS002G013082P01LogY) := pow_two q11EdgeS002G013082P01LogY
  have hBridge8 : (q11EdgeS002G013082P01LogY ^ 2) = N3.frac (758853022547922498729) (4957616381080542451971241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G013082P01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G013082P01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4957616381080542451971241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (758853022547922498729 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4957616381080542451971241 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G013082P01LogY ^ 2) * q11EdgeS002G013082P01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G013082P01LogY ^ 2) * q11EdgeS002G013082P01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G013082P01LogY ^ 2) * q11EdgeS002G013082P01LogH6)) = q11EdgeS002G013082P01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G013082P01LogY ^ 2) 5 0 q11EdgeS002G013082P01LogH6 q11EdgeS002G013082P01LogH5 q11EdgeS002G013082P01LogH6_exact hBridge32
theorem q11EdgeS002G013082P01LogH4_exact : hsum (q11EdgeS002G013082P01LogY ^ 2) 4 2 = q11EdgeS002G013082P01LogH4 := by
  have hBridge1 : q11EdgeS002G013082P01LogY = N3.frac (27547287027) (2226570542579) := rfl
  have hInt2 : (2226570542579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2226570542579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4957616381080542451971241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (27547287027 : Int) * (27547287027 : Int) * (4957616381080542451971241 : Int) = (758853022547922498729 : Int) * 2226570542579 * 2226570542579 := rfl
  have hBridge6 : (q11EdgeS002G013082P01LogY * q11EdgeS002G013082P01LogY) = N3.frac (758853022547922498729) (4957616381080542451971241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G013082P01LogY ^ 2) = (q11EdgeS002G013082P01LogY * q11EdgeS002G013082P01LogY) := pow_two q11EdgeS002G013082P01LogY
  have hBridge8 : (q11EdgeS002G013082P01LogY ^ 2) = N3.frac (758853022547922498729) (4957616381080542451971241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G013082P01LogH4 = N3.frac (54540609869088898274172212) (490804021726973702745152859) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G013082P01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4957616381080542451971241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (54533780191885966971683651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (758853022547922498729 : Int) * (1 : Int) * (54533780191885966971683651 : Int) = (758853022547922498729 : Int) * 4957616381080542451971241 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G013082P01LogY ^ 2) * q11EdgeS002G013082P01LogH5) = N3.frac (758853022547922498729) (54533780191885966971683651) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (54533780191885966971683651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (490804021726973702745152859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 54533780191885966971683651 + (758853022547922498729 : Int) * 9) * (490804021726973702745152859 : Int) = (54540609869088898274172212 : Int) * 9 * 54533780191885966971683651 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G013082P01LogY ^ 2) * q11EdgeS002G013082P01LogH5)) = N3.frac (54540609869088898274172212) (490804021726973702745152859) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (490804021726973702745152859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (490804021726973702745152859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (54540609869088898274172212 : Int) * 490804021726973702745152859 = (54540609869088898274172212 : Int) * 490804021726973702745152859 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G013082P01LogY ^ 2) * q11EdgeS002G013082P01LogH5)) = q11EdgeS002G013082P01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G013082P01LogY ^ 2) 4 1 q11EdgeS002G013082P01LogH5 q11EdgeS002G013082P01LogH4 q11EdgeS002G013082P01LogH5_exact hBridge32
theorem q11EdgeS002G013082P01LogH3_exact : hsum (q11EdgeS002G013082P01LogY ^ 2) 3 3 = q11EdgeS002G013082P01LogH3 := by
  have hBridge1 : q11EdgeS002G013082P01LogY = N3.frac (27547287027) (2226570542579) := rfl
  have hInt2 : (2226570542579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2226570542579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4957616381080542451971241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (27547287027 : Int) * (27547287027 : Int) * (4957616381080542451971241 : Int) = (758853022547922498729 : Int) * 2226570542579 * 2226570542579 := rfl
  have hBridge6 : (q11EdgeS002G013082P01LogY * q11EdgeS002G013082P01LogY) = N3.frac (758853022547922498729) (4957616381080542451971241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G013082P01LogY ^ 2) = (q11EdgeS002G013082P01LogY * q11EdgeS002G013082P01LogY) := pow_two q11EdgeS002G013082P01LogY
  have hBridge8 : (q11EdgeS002G013082P01LogY ^ 2) = N3.frac (758853022547922498729) (4957616381080542451971241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G013082P01LogH3 = N3.frac (270389752906712294863046328025063387138698232973095) (1892502934010776342603313144530672988069995213166237) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G013082P01LogH4 = N3.frac (54540609869088898274172212) (490804021726973702745152859) := rfl
  have hInt19 : (4957616381080542451971241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (490804021726973702745152859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (270357562001539477514759020647238998295713601880891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (758853022547922498729 : Int) * (54540609869088898274172212 : Int) * (270357562001539477514759020647238998295713601880891 : Int) = (4598700738973906898186768260626977569233013172 : Int) * 4957616381080542451971241 * 490804021726973702745152859 := rfl
  have hBridge23 : ((q11EdgeS002G013082P01LogY ^ 2) * q11EdgeS002G013082P01LogH4) = N3.frac (4598700738973906898186768260626977569233013172) (270357562001539477514759020647238998295713601880891) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (270357562001539477514759020647238998295713601880891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1892502934010776342603313144530672988069995213166237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 270357562001539477514759020647238998295713601880891 + (4598700738973906898186768260626977569233013172 : Int) * 7) * (1892502934010776342603313144530672988069995213166237 : Int) = (270389752906712294863046328025063387138698232973095 : Int) * 7 * 270357562001539477514759020647238998295713601880891 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G013082P01LogY ^ 2) * q11EdgeS002G013082P01LogH4)) = N3.frac (270389752906712294863046328025063387138698232973095) (1892502934010776342603313144530672988069995213166237) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1892502934010776342603313144530672988069995213166237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1892502934010776342603313144530672988069995213166237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (270389752906712294863046328025063387138698232973095 : Int) * 1892502934010776342603313144530672988069995213166237 = (270389752906712294863046328025063387138698232973095 : Int) * 1892502934010776342603313144530672988069995213166237 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G013082P01LogY ^ 2) * q11EdgeS002G013082P01LogH4)) = q11EdgeS002G013082P01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G013082P01LogY ^ 2) 3 2 q11EdgeS002G013082P01LogH4 q11EdgeS002G013082P01LogH3 q11EdgeS002G013082P01LogH4_exact hBridge32
theorem q11EdgeS002G013082P01LogH2_exact : hsum (q11EdgeS002G013082P01LogY ^ 2) 2 4 = q11EdgeS002G013082P01LogH2 := by
  have hBridge1 : q11EdgeS002G013082P01LogY = N3.frac (27547287027) (2226570542579) := rfl
  have hInt2 : (2226570542579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2226570542579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4957616381080542451971241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (27547287027 : Int) * (27547287027 : Int) * (4957616381080542451971241 : Int) = (758853022547922498729 : Int) * 2226570542579 * 2226570542579 := rfl
  have hBridge6 : (q11EdgeS002G013082P01LogY * q11EdgeS002G013082P01LogY) = N3.frac (758853022547922498729) (4957616381080542451971241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G013082P01LogY ^ 2) = (q11EdgeS002G013082P01LogY * q11EdgeS002G013082P01LogY) := pow_two q11EdgeS002G013082P01LogY
  have hBridge8 : (q11EdgeS002G013082P01LogY ^ 2) = N3.frac (758853022547922498729) (4957616381080542451971241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G013082P01LogH2 = N3.frac (9383329477301109875975872761743459393847268642320576669975793445212819671392) (46911517734474068266427245296877659748787139761651449824805317096288380950585) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G013082P01LogH3 = N3.frac (270389752906712294863046328025063387138698232973095) (1892502934010776342603313144530672988069995213166237) := rfl
  have hInt19 : (4957616381080542451971241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1892502934010776342603313144530672988069995213166237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9382303546894813653285449059375531949757427952330289964961063419257676190117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (758853022547922498729 : Int) * (270389752906712294863046328025063387138698232973095 : Int) * (9382303546894813653285449059375531949757427952330289964961063419257676190117 : Int) = (205186081259244538084740473585488817968137998057341002946005191028696255 : Int) * 4957616381080542451971241 * 1892502934010776342603313144530672988069995213166237 := rfl
  have hBridge23 : ((q11EdgeS002G013082P01LogY ^ 2) * q11EdgeS002G013082P01LogH3) = N3.frac (205186081259244538084740473585488817968137998057341002946005191028696255) (9382303546894813653285449059375531949757427952330289964961063419257676190117) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9382303546894813653285449059375531949757427952330289964961063419257676190117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (46911517734474068266427245296877659748787139761651449824805317096288380950585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 9382303546894813653285449059375531949757427952330289964961063419257676190117 + (205186081259244538084740473585488817968137998057341002946005191028696255 : Int) * 5) * (46911517734474068266427245296877659748787139761651449824805317096288380950585 : Int) = (9383329477301109875975872761743459393847268642320576669975793445212819671392 : Int) * 5 * 9382303546894813653285449059375531949757427952330289964961063419257676190117 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G013082P01LogY ^ 2) * q11EdgeS002G013082P01LogH3)) = N3.frac (9383329477301109875975872761743459393847268642320576669975793445212819671392) (46911517734474068266427245296877659748787139761651449824805317096288380950585) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (46911517734474068266427245296877659748787139761651449824805317096288380950585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (46911517734474068266427245296877659748787139761651449824805317096288380950585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (9383329477301109875975872761743459393847268642320576669975793445212819671392 : Int) * 46911517734474068266427245296877659748787139761651449824805317096288380950585 = (9383329477301109875975872761743459393847268642320576669975793445212819671392 : Int) * 46911517734474068266427245296877659748787139761651449824805317096288380950585 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G013082P01LogY ^ 2) * q11EdgeS002G013082P01LogH3)) = q11EdgeS002G013082P01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G013082P01LogY ^ 2) 2 3 q11EdgeS002G013082P01LogH3 q11EdgeS002G013082P01LogH2 q11EdgeS002G013082P01LogH3_exact hBridge32
theorem q11EdgeS002G013082P01LogH1_exact : hsum (q11EdgeS002G013082P01LogY ^ 2) 1 5 = q11EdgeS002G013082P01LogH1 := by
  have hBridge1 : q11EdgeS002G013082P01LogY = N3.frac (27547287027) (2226570542579) := rfl
  have hInt2 : (2226570542579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2226570542579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4957616381080542451971241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (27547287027 : Int) * (27547287027 : Int) * (4957616381080542451971241 : Int) = (758853022547922498729 : Int) * 2226570542579 * 2226570542579 := rfl
  have hBridge6 : (q11EdgeS002G013082P01LogY * q11EdgeS002G013082P01LogY) = N3.frac (758853022547922498729) (4957616381080542451971241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G013082P01LogY ^ 2) = (q11EdgeS002G013082P01LogY * q11EdgeS002G013082P01LogY) := pow_two q11EdgeS002G013082P01LogY
  have hBridge8 : (q11EdgeS002G013082P01LogY ^ 2) = N3.frac (758853022547922498729) (4957616381080542451971241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G013082P01LogH1 = N3.frac (232590670485585256816279697604137712578995341480291439359194811694044527011781224480975519554615108289) (697707926345337053764136645035720782030219847431587336728827462474894264949948673158149147559986377955) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G013082P01LogH2 = N3.frac (9383329477301109875975872761743459393847268642320576669975793445212819671392) (46911517734474068266427245296877659748787139761651449824805317096288380950585) := rfl
  have hInt19 : (4957616381080542451971241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (46911517734474068266427245296877659748787139761651449824805317096288380950585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (232569308781779017921378881678573594010073282477195778909609154158298088316649557719383049186662125985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (758853022547922498729 : Int) * (9383329477301109875975872761743459393847268642320576669975793445212819671392 : Int) * (232569308781779017921378881678573594010073282477195778909609154158298088316649557719383049186662125985 : Int) = (7120567935412964966938641854706189640686334365220149861885845248812898377222253864156789317660768 : Int) * 4957616381080542451971241 * 46911517734474068266427245296877659748787139761651449824805317096288380950585 := rfl
  have hBridge23 : ((q11EdgeS002G013082P01LogY ^ 2) * q11EdgeS002G013082P01LogH2) = N3.frac (7120567935412964966938641854706189640686334365220149861885845248812898377222253864156789317660768) (232569308781779017921378881678573594010073282477195778909609154158298088316649557719383049186662125985) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (232569308781779017921378881678573594010073282477195778909609154158298088316649557719383049186662125985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (697707926345337053764136645035720782030219847431587336728827462474894264949948673158149147559986377955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 232569308781779017921378881678573594010073282477195778909609154158298088316649557719383049186662125985 + (7120567935412964966938641854706189640686334365220149861885845248812898377222253864156789317660768 : Int) * 3) * (697707926345337053764136645035720782030219847431587336728827462474894264949948673158149147559986377955 : Int) = (232590670485585256816279697604137712578995341480291439359194811694044527011781224480975519554615108289 : Int) * 3 * 232569308781779017921378881678573594010073282477195778909609154158298088316649557719383049186662125985 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G013082P01LogY ^ 2) * q11EdgeS002G013082P01LogH2)) = N3.frac (232590670485585256816279697604137712578995341480291439359194811694044527011781224480975519554615108289) (697707926345337053764136645035720782030219847431587336728827462474894264949948673158149147559986377955) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (697707926345337053764136645035720782030219847431587336728827462474894264949948673158149147559986377955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (697707926345337053764136645035720782030219847431587336728827462474894264949948673158149147559986377955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (232590670485585256816279697604137712578995341480291439359194811694044527011781224480975519554615108289 : Int) * 697707926345337053764136645035720782030219847431587336728827462474894264949948673158149147559986377955 = (232590670485585256816279697604137712578995341480291439359194811694044527011781224480975519554615108289 : Int) * 697707926345337053764136645035720782030219847431587336728827462474894264949948673158149147559986377955 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G013082P01LogY ^ 2) * q11EdgeS002G013082P01LogH2)) = q11EdgeS002G013082P01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G013082P01LogY ^ 2) 1 4 q11EdgeS002G013082P01LogH2 q11EdgeS002G013082P01LogH1 q11EdgeS002G013082P01LogH2_exact hBridge32
theorem q11EdgeS002G013082P01LogH0_exact : hsum (q11EdgeS002G013082P01LogY ^ 2) 0 6 = q11EdgeS002G013082P01LogH0 := by
  have hBridge1 : q11EdgeS002G013082P01LogY = N3.frac (27547287027) (2226570542579) := rfl
  have hInt2 : (2226570542579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2226570542579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4957616381080542451971241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (27547287027 : Int) * (27547287027 : Int) * (4957616381080542451971241 : Int) = (758853022547922498729 : Int) * 2226570542579 * 2226570542579 := rfl
  have hBridge6 : (q11EdgeS002G013082P01LogY * q11EdgeS002G013082P01LogY) = N3.frac (758853022547922498729) (4957616381080542451971241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G013082P01LogY ^ 2) = (q11EdgeS002G013082P01LogY * q11EdgeS002G013082P01LogY) := pow_two q11EdgeS002G013082P01LogY
  have hBridge8 : (q11EdgeS002G013082P01LogY ^ 2) = N3.frac (758853022547922498729) (4957616381080542451971241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G013082P01LogH0 = N3.frac (1153048248997564660698637399955780137024755958644806418231433207760568198827670551674344995862614577621056999366030787072085612) (1152989414953126515951661668191441841953392042085215769346598945549401003951500436901515418943060996573800396495805599138797385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G013082P01LogH1 = N3.frac (232590670485585256816279697604137712578995341480291439359194811694044527011781224480975519554615108289) (697707926345337053764136645035720782030219847431587336728827462474894264949948673158149147559986377955) := rfl
  have hInt19 : (4957616381080542451971241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (697707926345337053764136645035720782030219847431587336728827462474894264949948673158149147559986377955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1152989414953126515951661668191441841953392042085215769346598945549401003951500436901515418943060996573800396495805599138797385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (758853022547922498729 : Int) * (232590670485585256816279697604137712578995341480291439359194811694044527011781224480975519554615108289 : Int) * (1152989414953126515951661668191441841953392042085215769346598945549401003951500436901515418943060996573800396495805599138797385 : Int) = (58834044438144746975731764338295071363916559590648884834262211167194876170114772829576919553581047256602870225187933288227 : Int) * 4957616381080542451971241 * 697707926345337053764136645035720782030219847431587336728827462474894264949948673158149147559986377955 := rfl
  have hBridge23 : ((q11EdgeS002G013082P01LogY ^ 2) * q11EdgeS002G013082P01LogH1) = N3.frac (58834044438144746975731764338295071363916559590648884834262211167194876170114772829576919553581047256602870225187933288227) (1152989414953126515951661668191441841953392042085215769346598945549401003951500436901515418943060996573800396495805599138797385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1152989414953126515951661668191441841953392042085215769346598945549401003951500436901515418943060996573800396495805599138797385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1152989414953126515951661668191441841953392042085215769346598945549401003951500436901515418943060996573800396495805599138797385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1152989414953126515951661668191441841953392042085215769346598945549401003951500436901515418943060996573800396495805599138797385 + (58834044438144746975731764338295071363916559590648884834262211167194876170114772829576919553581047256602870225187933288227 : Int) * 1) * (1152989414953126515951661668191441841953392042085215769346598945549401003951500436901515418943060996573800396495805599138797385 : Int) = (1153048248997564660698637399955780137024755958644806418231433207760568198827670551674344995862614577621056999366030787072085612 : Int) * 1 * 1152989414953126515951661668191441841953392042085215769346598945549401003951500436901515418943060996573800396495805599138797385 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G013082P01LogY ^ 2) * q11EdgeS002G013082P01LogH1)) = N3.frac (1153048248997564660698637399955780137024755958644806418231433207760568198827670551674344995862614577621056999366030787072085612) (1152989414953126515951661668191441841953392042085215769346598945549401003951500436901515418943060996573800396495805599138797385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1152989414953126515951661668191441841953392042085215769346598945549401003951500436901515418943060996573800396495805599138797385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1152989414953126515951661668191441841953392042085215769346598945549401003951500436901515418943060996573800396495805599138797385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1153048248997564660698637399955780137024755958644806418231433207760568198827670551674344995862614577621056999366030787072085612 : Int) * 1152989414953126515951661668191441841953392042085215769346598945549401003951500436901515418943060996573800396495805599138797385 = (1153048248997564660698637399955780137024755958644806418231433207760568198827670551674344995862614577621056999366030787072085612 : Int) * 1152989414953126515951661668191441841953392042085215769346598945549401003951500436901515418943060996573800396495805599138797385 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G013082P01LogY ^ 2) * q11EdgeS002G013082P01LogH1)) = q11EdgeS002G013082P01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G013082P01LogY ^ 2) 0 5 q11EdgeS002G013082P01LogH1 q11EdgeS002G013082P01LogH0 q11EdgeS002G013082P01LogH1_exact hBridge32
theorem q11EdgeS002G013082P01LogP0_exact : (q11EdgeS002G013082P01LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G013082P01LogP0 := by
  have hBridge1 : q11EdgeS002G013082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G013082P01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G013082P01LogP1_exact : (q11EdgeS002G013082P01LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G013082P01LogP1 := by
  have hBridge1 : q11EdgeS002G013082P01LogP1 = N3.frac (758853022547922498729) (4957616381080542451971241) := rfl
  have hBridge2 : q11EdgeS002G013082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G013082P01LogY = N3.frac (27547287027) (2226570542579) := rfl
  have hInt4 : (2226570542579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2226570542579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4957616381080542451971241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (27547287027 : Int) * (27547287027 : Int) * (4957616381080542451971241 : Int) = (758853022547922498729 : Int) * 2226570542579 * 2226570542579 := rfl
  have hBridge8 : (q11EdgeS002G013082P01LogY * q11EdgeS002G013082P01LogY) = N3.frac (758853022547922498729) (4957616381080542451971241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G013082P01LogY ^ 2) = (q11EdgeS002G013082P01LogY * q11EdgeS002G013082P01LogY) := pow_two q11EdgeS002G013082P01LogY
  have hBridge10 : (q11EdgeS002G013082P01LogY ^ 2) = N3.frac (758853022547922498729) (4957616381080542451971241) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4957616381080542451971241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4957616381080542451971241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (758853022547922498729 : Int) * (4957616381080542451971241 : Int) = (758853022547922498729 : Int) * 1 * 4957616381080542451971241 := rfl
  have hBridge15 : (q11EdgeS002G013082P01LogP0 * (q11EdgeS002G013082P01LogY ^ 2)) = N3.frac (758853022547922498729) (4957616381080542451971241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4957616381080542451971241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4957616381080542451971241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (758853022547922498729 : Int) * 4957616381080542451971241 = (758853022547922498729 : Int) * 4957616381080542451971241 := rfl
  have hBridge19 : (q11EdgeS002G013082P01LogP0 * (q11EdgeS002G013082P01LogY ^ 2)) = q11EdgeS002G013082P01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G013082P01LogY ^ 2) 0 q11EdgeS002G013082P01LogP0 q11EdgeS002G013082P01LogP1 q11EdgeS002G013082P01LogP0_exact hBridge19
theorem q11EdgeS002G013082P01LogP2_exact : (q11EdgeS002G013082P01LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G013082P01LogP2 := by
  have hBridge1 : q11EdgeS002G013082P01LogP2 = N3.frac (575857909830117772264804682689431006615441) (24577960181958134319523547331567181663246691080081) := rfl
  have hBridge2 : q11EdgeS002G013082P01LogP1 = N3.frac (758853022547922498729) (4957616381080542451971241) := rfl
  have hBridge3 : q11EdgeS002G013082P01LogY = N3.frac (27547287027) (2226570542579) := rfl
  have hInt4 : (2226570542579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2226570542579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4957616381080542451971241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (27547287027 : Int) * (27547287027 : Int) * (4957616381080542451971241 : Int) = (758853022547922498729 : Int) * 2226570542579 * 2226570542579 := rfl
  have hBridge8 : (q11EdgeS002G013082P01LogY * q11EdgeS002G013082P01LogY) = N3.frac (758853022547922498729) (4957616381080542451971241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G013082P01LogY ^ 2) = (q11EdgeS002G013082P01LogY * q11EdgeS002G013082P01LogY) := pow_two q11EdgeS002G013082P01LogY
  have hBridge10 : (q11EdgeS002G013082P01LogY ^ 2) = N3.frac (758853022547922498729) (4957616381080542451971241) := hBridge9.trans hBridge8
  have hInt11 : (4957616381080542451971241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4957616381080542451971241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (24577960181958134319523547331567181663246691080081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (758853022547922498729 : Int) * (758853022547922498729 : Int) * (24577960181958134319523547331567181663246691080081 : Int) = (575857909830117772264804682689431006615441 : Int) * 4957616381080542451971241 * 4957616381080542451971241 := rfl
  have hBridge15 : (q11EdgeS002G013082P01LogP1 * (q11EdgeS002G013082P01LogY ^ 2)) = N3.frac (575857909830117772264804682689431006615441) (24577960181958134319523547331567181663246691080081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (24577960181958134319523547331567181663246691080081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (24577960181958134319523547331567181663246691080081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (575857909830117772264804682689431006615441 : Int) * 24577960181958134319523547331567181663246691080081 = (575857909830117772264804682689431006615441 : Int) * 24577960181958134319523547331567181663246691080081 := rfl
  have hBridge19 : (q11EdgeS002G013082P01LogP1 * (q11EdgeS002G013082P01LogY ^ 2)) = q11EdgeS002G013082P01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G013082P01LogY ^ 2) 1 q11EdgeS002G013082P01LogP1 q11EdgeS002G013082P01LogP2 q11EdgeS002G013082P01LogP1_exact hBridge19
theorem q11EdgeS002G013082P01LogP3_exact : (q11EdgeS002G013082P01LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G013082P01LogP3 := by
  have hBridge1 : q11EdgeS002G013082P01LogP3 = N3.frac (436991515432713882966032119378308562032962403736684161914274489) (121848098011620956536174663108773142204641921458834934609883940509839950521) := rfl
  have hBridge2 : q11EdgeS002G013082P01LogP2 = N3.frac (575857909830117772264804682689431006615441) (24577960181958134319523547331567181663246691080081) := rfl
  have hBridge3 : q11EdgeS002G013082P01LogY = N3.frac (27547287027) (2226570542579) := rfl
  have hInt4 : (2226570542579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2226570542579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4957616381080542451971241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (27547287027 : Int) * (27547287027 : Int) * (4957616381080542451971241 : Int) = (758853022547922498729 : Int) * 2226570542579 * 2226570542579 := rfl
  have hBridge8 : (q11EdgeS002G013082P01LogY * q11EdgeS002G013082P01LogY) = N3.frac (758853022547922498729) (4957616381080542451971241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G013082P01LogY ^ 2) = (q11EdgeS002G013082P01LogY * q11EdgeS002G013082P01LogY) := pow_two q11EdgeS002G013082P01LogY
  have hBridge10 : (q11EdgeS002G013082P01LogY ^ 2) = N3.frac (758853022547922498729) (4957616381080542451971241) := hBridge9.trans hBridge8
  have hInt11 : (24577960181958134319523547331567181663246691080081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4957616381080542451971241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (121848098011620956536174663108773142204641921458834934609883940509839950521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (575857909830117772264804682689431006615441 : Int) * (758853022547922498729 : Int) * (121848098011620956536174663108773142204641921458834934609883940509839950521 : Int) = (436991515432713882966032119378308562032962403736684161914274489 : Int) * 24577960181958134319523547331567181663246691080081 * 4957616381080542451971241 := rfl
  have hBridge15 : (q11EdgeS002G013082P01LogP2 * (q11EdgeS002G013082P01LogY ^ 2)) = N3.frac (436991515432713882966032119378308562032962403736684161914274489) (121848098011620956536174663108773142204641921458834934609883940509839950521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (121848098011620956536174663108773142204641921458834934609883940509839950521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (121848098011620956536174663108773142204641921458834934609883940509839950521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (436991515432713882966032119378308562032962403736684161914274489 : Int) * 121848098011620956536174663108773142204641921458834934609883940509839950521 = (436991515432713882966032119378308562032962403736684161914274489 : Int) * 121848098011620956536174663108773142204641921458834934609883940509839950521 := rfl
  have hBridge19 : (q11EdgeS002G013082P01LogP2 * (q11EdgeS002G013082P01LogY ^ 2)) = q11EdgeS002G013082P01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G013082P01LogY ^ 2) 2 q11EdgeS002G013082P01LogP2 q11EdgeS002G013082P01LogP3 q11EdgeS002G013082P01LogP2_exact hBridge19
theorem q11EdgeS002G013082P01LogP4_exact : (q11EdgeS002G013082P01LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G013082P01LogP4 := by
  have hBridge1 : q11EdgeS002G013082P01LogP4 = N3.frac (331612332313912050809392753563770602227422433038642528845702613472304251906059624481) (604076126705919527068516575788502841584605928512196828336647153657917112510778071998397530354966561) := rfl
  have hBridge2 : q11EdgeS002G013082P01LogP3 = N3.frac (436991515432713882966032119378308562032962403736684161914274489) (121848098011620956536174663108773142204641921458834934609883940509839950521) := rfl
  have hBridge3 : q11EdgeS002G013082P01LogY = N3.frac (27547287027) (2226570542579) := rfl
  have hInt4 : (2226570542579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2226570542579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4957616381080542451971241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (27547287027 : Int) * (27547287027 : Int) * (4957616381080542451971241 : Int) = (758853022547922498729 : Int) * 2226570542579 * 2226570542579 := rfl
  have hBridge8 : (q11EdgeS002G013082P01LogY * q11EdgeS002G013082P01LogY) = N3.frac (758853022547922498729) (4957616381080542451971241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G013082P01LogY ^ 2) = (q11EdgeS002G013082P01LogY * q11EdgeS002G013082P01LogY) := pow_two q11EdgeS002G013082P01LogY
  have hBridge10 : (q11EdgeS002G013082P01LogY ^ 2) = N3.frac (758853022547922498729) (4957616381080542451971241) := hBridge9.trans hBridge8
  have hInt11 : (121848098011620956536174663108773142204641921458834934609883940509839950521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4957616381080542451971241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (604076126705919527068516575788502841584605928512196828336647153657917112510778071998397530354966561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (436991515432713882966032119378308562032962403736684161914274489 : Int) * (758853022547922498729 : Int) * (604076126705919527068516575788502841584605928512196828336647153657917112510778071998397530354966561 : Int) = (331612332313912050809392753563770602227422433038642528845702613472304251906059624481 : Int) * 121848098011620956536174663108773142204641921458834934609883940509839950521 * 4957616381080542451971241 := rfl
  have hBridge15 : (q11EdgeS002G013082P01LogP3 * (q11EdgeS002G013082P01LogY ^ 2)) = N3.frac (331612332313912050809392753563770602227422433038642528845702613472304251906059624481) (604076126705919527068516575788502841584605928512196828336647153657917112510778071998397530354966561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (604076126705919527068516575788502841584605928512196828336647153657917112510778071998397530354966561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (604076126705919527068516575788502841584605928512196828336647153657917112510778071998397530354966561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (331612332313912050809392753563770602227422433038642528845702613472304251906059624481 : Int) * 604076126705919527068516575788502841584605928512196828336647153657917112510778071998397530354966561 = (331612332313912050809392753563770602227422433038642528845702613472304251906059624481 : Int) * 604076126705919527068516575788502841584605928512196828336647153657917112510778071998397530354966561 := rfl
  have hBridge19 : (q11EdgeS002G013082P01LogP3 * (q11EdgeS002G013082P01LogY ^ 2)) = q11EdgeS002G013082P01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G013082P01LogY ^ 2) 3 q11EdgeS002G013082P01LogP3 q11EdgeS002G013082P01LogP4 q11EdgeS002G013082P01LogP3_exact hBridge19
theorem q11EdgeS002G013082P01LogP5_exact : (q11EdgeS002G013082P01LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G013082P01LogP5 := by
  have hBridge1 : q11EdgeS002G013082P01LogP5 = N3.frac (251645020690578270129715438315395875650846352601368958427845298566100830929753210891291282004088939784649) (2994777701176951989484835501795952836242576732688872128172984274154288321951949186757182906345612978113767263625469088672201) := rfl
  have hBridge2 : q11EdgeS002G013082P01LogP4 = N3.frac (331612332313912050809392753563770602227422433038642528845702613472304251906059624481) (604076126705919527068516575788502841584605928512196828336647153657917112510778071998397530354966561) := rfl
  have hBridge3 : q11EdgeS002G013082P01LogY = N3.frac (27547287027) (2226570542579) := rfl
  have hInt4 : (2226570542579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2226570542579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4957616381080542451971241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (27547287027 : Int) * (27547287027 : Int) * (4957616381080542451971241 : Int) = (758853022547922498729 : Int) * 2226570542579 * 2226570542579 := rfl
  have hBridge8 : (q11EdgeS002G013082P01LogY * q11EdgeS002G013082P01LogY) = N3.frac (758853022547922498729) (4957616381080542451971241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G013082P01LogY ^ 2) = (q11EdgeS002G013082P01LogY * q11EdgeS002G013082P01LogY) := pow_two q11EdgeS002G013082P01LogY
  have hBridge10 : (q11EdgeS002G013082P01LogY ^ 2) = N3.frac (758853022547922498729) (4957616381080542451971241) := hBridge9.trans hBridge8
  have hInt11 : (604076126705919527068516575788502841584605928512196828336647153657917112510778071998397530354966561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4957616381080542451971241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2994777701176951989484835501795952836242576732688872128172984274154288321951949186757182906345612978113767263625469088672201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (331612332313912050809392753563770602227422433038642528845702613472304251906059624481 : Int) * (758853022547922498729 : Int) * (2994777701176951989484835501795952836242576732688872128172984274154288321951949186757182906345612978113767263625469088672201 : Int) = (251645020690578270129715438315395875650846352601368958427845298566100830929753210891291282004088939784649 : Int) * 604076126705919527068516575788502841584605928512196828336647153657917112510778071998397530354966561 * 4957616381080542451971241 := rfl
  have hBridge15 : (q11EdgeS002G013082P01LogP4 * (q11EdgeS002G013082P01LogY ^ 2)) = N3.frac (251645020690578270129715438315395875650846352601368958427845298566100830929753210891291282004088939784649) (2994777701176951989484835501795952836242576732688872128172984274154288321951949186757182906345612978113767263625469088672201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2994777701176951989484835501795952836242576732688872128172984274154288321951949186757182906345612978113767263625469088672201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2994777701176951989484835501795952836242576732688872128172984274154288321951949186757182906345612978113767263625469088672201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (251645020690578270129715438315395875650846352601368958427845298566100830929753210891291282004088939784649 : Int) * 2994777701176951989484835501795952836242576732688872128172984274154288321951949186757182906345612978113767263625469088672201 = (251645020690578270129715438315395875650846352601368958427845298566100830929753210891291282004088939784649 : Int) * 2994777701176951989484835501795952836242576732688872128172984274154288321951949186757182906345612978113767263625469088672201 := rfl
  have hBridge19 : (q11EdgeS002G013082P01LogP4 * (q11EdgeS002G013082P01LogY ^ 2)) = q11EdgeS002G013082P01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G013082P01LogY ^ 2) 4 q11EdgeS002G013082P01LogP4 q11EdgeS002G013082P01LogP5 q11EdgeS002G013082P01LogP4_exact hBridge19
theorem q11EdgeS002G013082P01LogP6_exact : (q11EdgeS002G013082P01LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G013082P01LogP6 := by
  have hBridge1 : q11EdgeS002G013082P01LogP6 = N3.frac (190961584560179815744959443283116775279480146106659098120960642733219001749547301856653250413924324733411125541235299236211121) (14846958989049586901882148422005209606325310960538992428276128489264805866369684936171610481742013081010619273267882669542597074241840627255728171441) := rfl
  have hBridge2 : q11EdgeS002G013082P01LogP5 = N3.frac (251645020690578270129715438315395875650846352601368958427845298566100830929753210891291282004088939784649) (2994777701176951989484835501795952836242576732688872128172984274154288321951949186757182906345612978113767263625469088672201) := rfl
  have hBridge3 : q11EdgeS002G013082P01LogY = N3.frac (27547287027) (2226570542579) := rfl
  have hInt4 : (2226570542579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2226570542579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4957616381080542451971241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (27547287027 : Int) * (27547287027 : Int) * (4957616381080542451971241 : Int) = (758853022547922498729 : Int) * 2226570542579 * 2226570542579 := rfl
  have hBridge8 : (q11EdgeS002G013082P01LogY * q11EdgeS002G013082P01LogY) = N3.frac (758853022547922498729) (4957616381080542451971241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G013082P01LogY ^ 2) = (q11EdgeS002G013082P01LogY * q11EdgeS002G013082P01LogY) := pow_two q11EdgeS002G013082P01LogY
  have hBridge10 : (q11EdgeS002G013082P01LogY ^ 2) = N3.frac (758853022547922498729) (4957616381080542451971241) := hBridge9.trans hBridge8
  have hInt11 : (2994777701176951989484835501795952836242576732688872128172984274154288321951949186757182906345612978113767263625469088672201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4957616381080542451971241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (14846958989049586901882148422005209606325310960538992428276128489264805866369684936171610481742013081010619273267882669542597074241840627255728171441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (251645020690578270129715438315395875650846352601368958427845298566100830929753210891291282004088939784649 : Int) * (758853022547922498729 : Int) * (14846958989049586901882148422005209606325310960538992428276128489264805866369684936171610481742013081010619273267882669542597074241840627255728171441 : Int) = (190961584560179815744959443283116775279480146106659098120960642733219001749547301856653250413924324733411125541235299236211121 : Int) * 2994777701176951989484835501795952836242576732688872128172984274154288321951949186757182906345612978113767263625469088672201 * 4957616381080542451971241 := rfl
  have hBridge15 : (q11EdgeS002G013082P01LogP5 * (q11EdgeS002G013082P01LogY ^ 2)) = N3.frac (190961584560179815744959443283116775279480146106659098120960642733219001749547301856653250413924324733411125541235299236211121) (14846958989049586901882148422005209606325310960538992428276128489264805866369684936171610481742013081010619273267882669542597074241840627255728171441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (14846958989049586901882148422005209606325310960538992428276128489264805866369684936171610481742013081010619273267882669542597074241840627255728171441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (14846958989049586901882148422005209606325310960538992428276128489264805866369684936171610481742013081010619273267882669542597074241840627255728171441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (190961584560179815744959443283116775279480146106659098120960642733219001749547301856653250413924324733411125541235299236211121 : Int) * 14846958989049586901882148422005209606325310960538992428276128489264805866369684936171610481742013081010619273267882669542597074241840627255728171441 = (190961584560179815744959443283116775279480146106659098120960642733219001749547301856653250413924324733411125541235299236211121 : Int) * 14846958989049586901882148422005209606325310960538992428276128489264805866369684936171610481742013081010619273267882669542597074241840627255728171441 := rfl
  have hBridge19 : (q11EdgeS002G013082P01LogP5 * (q11EdgeS002G013082P01LogY ^ 2)) = q11EdgeS002G013082P01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G013082P01LogY ^ 2) 5 q11EdgeS002G013082P01LogP5 q11EdgeS002G013082P01LogP6 q11EdgeS002G013082P01LogP5_exact hBridge19
def q11EdgeS002G013082P01LogPositive : QI := ⟨((1551454627905 : Rat) / 1099511627776), ((1551454627907 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G013082P01LogPositive_exact : logPos q11EdgeS002G013082P01LogArgument q11EdgeS002G013082P01LogK = q11EdgeS002G013082P01LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G013082P01LogArgument q11EdgeS002G013082P01LogK q11EdgeS002G013082P01LogDown q11EdgeS002G013082P01LogUp q11EdgeS002G013082P01LogY q11EdgeS002G013082P01LogH0 q11EdgeS002G013082P01LogP6 q11EdgeS002G013082P01LogPositive
    q11EdgeS002G013082P01LogDown_exact q11EdgeS002G013082P01LogUp_exact q11EdgeS002G013082P01LogY_exact q11EdgeS002G013082P01LogH0_exact q11EdgeS002G013082P01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G013082P01LogDown = N3.frac (1127058914803) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G013082P01LogUp = N3.frac (281764728701) (274877906944) := rfl
  have hBridge6 : q11EdgeS002G013082P01LogY = N3.frac (27547287027) (2226570542579) := rfl
  have hBridge7 : q11EdgeS002G013082P01LogH0 = N3.frac (1153048248997564660698637399955780137024755958644806418231433207760568198827670551674344995862614577621056999366030787072085612) (1152989414953126515951661668191441841953392042085215769346598945549401003951500436901515418943060996573800396495805599138797385) := rfl
  have hBridge8 : q11EdgeS002G013082P01LogP6 = N3.frac (190961584560179815744959443283116775279480146106659098120960642733219001749547301856653250413924324733411125541235299236211121) (14846958989049586901882148422005209606325310960538992428276128489264805866369684936171610481742013081010619273267882669542597074241840627255728171441) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1127058914803 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1127058914802 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G013082P01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2226570542579 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2226570542578 rfl
  have hInt15 : (0 : Int) * 2226570542579 ≤ (27547287027 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 27547287027 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS002G013082P01LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2226570542579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1152989414953126515951661668191441841953392042085215769346598945549401003951500436901515418943060996573800396495805599138797385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2567212267240026682474923219081654927682487284375179678108343730500239070616739650792962739943385817848419208841711203172178268648996355915 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (27547287027 : Int) * (1153048248997564660698637399955780137024755958644806418231433207760568198827670551674344995862614577621056999366030787072085612 : Int) * (2567212267240026682474923219081654927682487284375179678108343730500239070616739650792962739943385817848419208841711203172178268648996355915 : Int) = (31763351071115678732257230804378872542326342197417024345873096287759696065714245596768617033248571228401628000663407125193463293280955524 : Int) * 2226570542579 * 1152989414953126515951661668191441841953392042085215769346598945549401003951500436901515418943060996573800396495805599138797385 := rfl
  have hBridge21 : (q11EdgeS002G013082P01LogY * q11EdgeS002G013082P01LogH0) = N3.frac (31763351071115678732257230804378872542326342197417024345873096287759696065714245596768617033248571228401628000663407125193463293280955524) (2567212267240026682474923219081654927682487284375179678108343730500239070616739650792962739943385817848419208841711203172178268648996355915) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (2567212267240026682474923219081654927682487284375179678108343730500239070616739650792962739943385817848419208841711203172178268648996355915 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2567212267240026682474923219081654927682487284375179678108343730500239070616739650792962739943385817848419208841711203172178268648996355915 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (31763351071115678732257230804378872542326342197417024345873096287759696065714245596768617033248571228401628000663407125193463293280955524 : Int) * (2567212267240026682474923219081654927682487284375179678108343730500239070616739650792962739943385817848419208841711203172178268648996355915 : Int) = (63526702142231357464514461608757745084652684394834048691746192575519392131428491193537234066497142456803256001326814250386926586561911048 : Int) * 1 * 2567212267240026682474923219081654927682487284375179678108343730500239070616739650792962739943385817848419208841711203172178268648996355915 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS002G013082P01LogY * q11EdgeS002G013082P01LogH0)) = N3.frac (63526702142231357464514461608757745084652684394834048691746192575519392131428491193537234066497142456803256001326814250386926586561911048) (2567212267240026682474923219081654927682487284375179678108343730500239070616739650792962739943385817848419208841711203172178268648996355915) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2226570542579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (14846958989049586901882148422005209606325310960538992428276128489264805866369684936171610481742013081010619273267882669542597074241840627255728171441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (33057801531896300027659546848298348216320370615788200029312752151975858374691851557328905733388557638885530036940864185937971325347433030492432370471122902286339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (27547287027 : Int) * (190961584560179815744959443283116775279480146106659098120960642733219001749547301856653250413924324733411125541235299236211121 : Int) * (33057801531896300027659546848298348216320370615788200029312752151975858374691851557328905733388557638885530036940864185937971325347433030492432370471122902286339 : Int) = (5260473581010004939058371612594145031782497728148034731979059190342385628845194691558637098764879930888431532079539512204141622156427267 : Int) * 2226570542579 * 14846958989049586901882148422005209606325310960538992428276128489264805866369684936171610481742013081010619273267882669542597074241840627255728171441 := rfl
  have hBridge31 : (q11EdgeS002G013082P01LogY * q11EdgeS002G013082P01LogP6) = N3.frac (5260473581010004939058371612594145031782497728148034731979059190342385628845194691558637098764879930888431532079539512204141622156427267) (33057801531896300027659546848298348216320370615788200029312752151975858374691851557328905733388557638885530036940864185937971325347433030492432370471122902286339) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2226570542579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2226570542579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (4957616381080542451971241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (27547287027 : Int) * (27547287027 : Int) * (4957616381080542451971241 : Int) = (758853022547922498729 : Int) * 2226570542579 * 2226570542579 := rfl
  have hBridge36 : (q11EdgeS002G013082P01LogY * q11EdgeS002G013082P01LogY) = N3.frac (758853022547922498729) (4957616381080542451971241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS002G013082P01LogY ^ 2) = (q11EdgeS002G013082P01LogY * q11EdgeS002G013082P01LogY) := pow_two q11EdgeS002G013082P01LogY
  have hBridge38 : (q11EdgeS002G013082P01LogY ^ 2) = N3.frac (758853022547922498729) (4957616381080542451971241) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (4957616381080542451971241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4957616381080542451971241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 4957616381080542451971241 - (758853022547922498729 : Int) * 1) * (4957616381080542451971241 : Int) = (4956857528057994529472512 : Int) * 1 * 4957616381080542451971241 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS002G013082P01LogY ^ 2)) = N3.frac (4956857528057994529472512) (4957616381080542451971241) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (33057801531896300027659546848298348216320370615788200029312752151975858374691851557328905733388557638885530036940864185937971325347433030492432370471122902286339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (4957616381080542451971241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (33052741436341709899847623142707999192656176622040446775529598588516008178361307929670475444702590964943958637907450189144076013249330922310289314752938584834048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (4956857528057994529472512 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (5260473581010004939058371612594145031782497728148034731979059190342385628845194691558637098764879930888431532079539512204141622156427267 : Int) * 4957616381080542451971241 * (33052741436341709899847623142707999192656176622040446775529598588516008178361307929670475444702590964943958637907450189144076013249330922310289314752938584834048 : Int) = (5260473581010004939058371612594145031782497728148034731979059190342385628845194691558637098764879930888431532079539512204141622156427267 : Int) * 33057801531896300027659546848298348216320370615788200029312752151975858374691851557328905733388557638885530036940864185937971325347433030492432370471122902286339 * (4956857528057994529472512 : Int) := rfl
  have hBridge49 : ((q11EdgeS002G013082P01LogY * q11EdgeS002G013082P01LogP6) / ((1 : Rat) - (q11EdgeS002G013082P01LogY ^ 2))) = N3.frac (5260473581010004939058371612594145031782497728148034731979059190342385628845194691558637098764879930888431532079539512204141622156427267) (33052741436341709899847623142707999192656176622040446775529598588516008178361307929670475444702590964943958637907450189144076013249330922310289314752938584834048) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (33052741436341709899847623142707999192656176622040446775529598588516008178361307929670475444702590964943958637907450189144076013249330922310289314752938584834048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (16526370718170854949923811571353999596328088311020223387764799294258004089180653964835237722351295482471979318953725094572038006624665461155144657376469292417024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (5260473581010004939058371612594145031782497728148034731979059190342385628845194691558637098764879930888431532079539512204141622156427267 : Int) * (16526370718170854949923811571353999596328088311020223387764799294258004089180653964835237722351295482471979318953725094572038006624665461155144657376469292417024 : Int) = (5260473581010004939058371612594145031782497728148034731979059190342385628845194691558637098764879930888431532079539512204141622156427267 : Int) * 1 * 33052741436341709899847623142707999192656176622040446775529598588516008178361307929670475444702590964943958637907450189144076013249330922310289314752938584834048 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS002G013082P01LogY * q11EdgeS002G013082P01LogP6) / ((1 : Rat) - (q11EdgeS002G013082P01LogY ^ 2)))) = N3.frac (5260473581010004939058371612594145031782497728148034731979059190342385628845194691558637098764879930888431532079539512204141622156427267) (16526370718170854949923811571353999596328088311020223387764799294258004089180653964835237722351295482471979318953725094572038006624665461155144657376469292417024) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS002G013082P01LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS002G013082P01LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS002G013082P01LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS002G013082P01LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((281764728701 : Int) * 1099511627776 - (1127058914803 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS002G013082P01LogUp - q11EdgeS002G013082P01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1127058914803 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1127058914803 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1127058914803 : Int) = (1 : Int) * 1099511627776 * (1127058914803 : Int) := rfl
  have hBridge76 : ((q11EdgeS002G013082P01LogUp - q11EdgeS002G013082P01LogDown) / q11EdgeS002G013082P01LogDown) = N3.frac (1) (1127058914803) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (2567212267240026682474923219081654927682487284375179678108343730500239070616739650792962739943385817848419208841711203172178268648996355915 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (16526370718170854949923811571353999596328088311020223387764799294258004089180653964835237722351295482471979318953725094572038006624665461155144657376469292417024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (6362652726495779155720667454971289844586313999742786004289447728289331574334551776461566523105248760751712037797184161410234632550496202544730693089940677580554240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((63526702142231357464514461608757745084652684394834048691746192575519392131428491193537234066497142456803256001326814250386926586561911048 : Int) * 16526370718170854949923811571353999596328088311020223387764799294258004089180653964835237722351295482471979318953725094572038006624665461155144657376469292417024 - (5260473581010004939058371612594145031782497728148034731979059190342385628845194691558637098764879930888431532079539512204141622156427267 : Int) * 2567212267240026682474923219081654927682487284375179678108343730500239070616739650792962739943385817848419208841711203172178268648996355915) * (6362652726495779155720667454971289844586313999742786004289447728289331574334551776461566523105248760751712037797184161410234632550496202544730693089940677580554240 : Int) = (157446405873208716082656289496697807670161862973381709141114826752931523025653289557031250226317790671035528087189426850876860969161832350572417685394568828058493 : Int) * 2567212267240026682474923219081654927682487284375179678108343730500239070616739650792962739943385817848419208841711203172178268648996355915 * 16526370718170854949923811571353999596328088311020223387764799294258004089180653964835237722351295482471979318953725094572038006624665461155144657376469292417024 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS002G013082P01LogY * q11EdgeS002G013082P01LogH0)) - ((2 : Rat) * ((q11EdgeS002G013082P01LogY * q11EdgeS002G013082P01LogP6) / ((1 : Rat) - (q11EdgeS002G013082P01LogY ^ 2))))) = N3.frac (157446405873208716082656289496697807670161862973381709141114826752931523025653289557031250226317790671035528087189426850876860969161832350572417685394568828058493) (6362652726495779155720667454971289844586313999742786004289447728289331574334551776461566523105248760751712037797184161410234632550496202544730693089940677580554240) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS002G013082P01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (6362652726495779155720667454971289844586313999742786004289447728289331574334551776461566523105248760751712037797184161410234632550496202544730693089940677580554240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (606789848947122493335787530419472679575568580602911568097061894253667027886824777265698101339840770793124393253057876721404517417001362089608258542055194624000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((157446405873208716082656289496697807670161862973381709141114826752931523025653289557031250226317790671035528087189426850876860969161832350572417685394568828058493 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 6362652726495779155720667454971289844586313999742786004289447728289331574334551776461566523105248760751712037797184161410234632550496202544730693089940677580554240) * (606789848947122493335787530419472679575568580602911568097061894253667027886824777265698101339840770793124393253057876721404517417001362089608258542055194624000000000000000000000 : Int) = (856204605329361440922257879710003586629559241081504275081014476315134823568878001725713571420811805961181457559707551834952406602378667633806611753125740465443294012272125026541 : Int) * 6362652726495779155720667454971289844586313999742786004289447728289331574334551776461566523105248760751712037797184161410234632550496202544730693089940677580554240 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS002G013082P01LogY * q11EdgeS002G013082P01LogH0)) - ((2 : Rat) * ((q11EdgeS002G013082P01LogY * q11EdgeS002G013082P01LogP6) / ((1 : Rat) - (q11EdgeS002G013082P01LogY ^ 2))))) + ((q11EdgeS002G013082P01LogK : Rat) * L2.lo)) = N3.frac (856204605329361440922257879710003586629559241081504275081014476315134823568878001725713571420811805961181457559707551834952406602378667633806611753125740465443294012272125026541) (606789848947122493335787530419472679575568580602911568097061894253667027886824777265698101339840770793124393253057876721404517417001362089608258542055194624000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (2567212267240026682474923219081654927682487284375179678108343730500239070616739650792962739943385817848419208841711203172178268648996355915 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (16526370718170854949923811571353999596328088311020223387764799294258004089180653964835237722351295482471979318953725094572038006624665461155144657376469292417024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (6362652726495779155720667454971289844586313999742786004289447728289331574334551776461566523105248760751712037797184161410234632550496202544730693089940677580554240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((63526702142231357464514461608757745084652684394834048691746192575519392131428491193537234066497142456803256001326814250386926586561911048 : Int) * 16526370718170854949923811571353999596328088311020223387764799294258004089180653964835237722351295482471979318953725094572038006624665461155144657376469292417024 + (5260473581010004939058371612594145031782497728148034731979059190342385628845194691558637098764879930888431532079539512204141622156427267 : Int) * 2567212267240026682474923219081654927682487284375179678108343730500239070616739650792962739943385817848419208841711203172178268648996355915) * (6362652726495779155720667454971289844586313999742786004289447728289331574334551776461566523105248760751712037797184161410234632550496202544730693089940677580554240 : Int) = (157446405873208716082660340061355185373964937919523406632789299276182197012396913432607813863252001470948028237755475808423645061441533595996814874443629277054083 : Int) * 2567212267240026682474923219081654927682487284375179678108343730500239070616739650792962739943385817848419208841711203172178268648996355915 * 16526370718170854949923811571353999596328088311020223387764799294258004089180653964835237722351295482471979318953725094572038006624665461155144657376469292417024 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS002G013082P01LogY * q11EdgeS002G013082P01LogH0)) + ((2 : Rat) * ((q11EdgeS002G013082P01LogY * q11EdgeS002G013082P01LogP6) / ((1 : Rat) - (q11EdgeS002G013082P01LogY ^ 2))))) = N3.frac (157446405873208716082660340061355185373964937919523406632789299276182197012396913432607813863252001470948028237755475808423645061441533595996814874443629277054083) (6362652726495779155720667454971289844586313999742786004289447728289331574334551776461566523105248760751712037797184161410234632550496202544730693089940677580554240) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (6362652726495779155720667454971289844586313999742786004289447728289331574334551776461566523105248760751712037797184161410234632550496202544730693089940677580554240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1127058914803 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (6362652726495779155720667454971289844586313999742786004289447728289331574334551776461566523105248760751712037797184161410234632550496202544730693089940677580554240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((157446405873208716082660340061355185373964937919523406632789299276182197012396913432607813863252001470948028237755475808423645061441533595996814874443629277054083 : Int) * 1127058914803 + (1 : Int) * 6362652726495779155720667454971289844586313999742786004289447728289331574334551776461566523105248760751712037797184161410234632550496202544730693089940677580554240) * (6362652726495779155720667454971289844586313999742786004289447728289331574334551776461566523105248760751712037797184161410234632550496202544730693089940677580554240 : Int) = (157446405878854075560259534574454537215791114466315612947452850514120958467616197671189743514606746013669766467090092685107597014491807961912637697805217068844163 : Int) * 6362652726495779155720667454971289844586313999742786004289447728289331574334551776461566523105248760751712037797184161410234632550496202544730693089940677580554240 * 1127058914803 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS002G013082P01LogY * q11EdgeS002G013082P01LogH0)) + ((2 : Rat) * ((q11EdgeS002G013082P01LogY * q11EdgeS002G013082P01LogP6) / ((1 : Rat) - (q11EdgeS002G013082P01LogY ^ 2))))) + ((q11EdgeS002G013082P01LogUp - q11EdgeS002G013082P01LogDown) / q11EdgeS002G013082P01LogDown)) = N3.frac (157446405878854075560259534574454537215791114466315612947452850514120958467616197671189743514606746013669766467090092685107597014491807961912637697805217068844163) (6362652726495779155720667454971289844586313999742786004289447728289331574334551776461566523105248760751712037797184161410234632550496202544730693089940677580554240) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS002G013082P01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (6362652726495779155720667454971289844586313999742786004289447728289331574334551776461566523105248760751712037797184161410234632550496202544730693089940677580554240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (606789848947122493335787530419472679575568580602911568097061894253667027886824777265698101339840770793124393253057876721404517417001362089608258542055194624000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((157446405878854075560259534574454537215791114466315612947452850514120958467616197671189743514606746013669766467090092685107597014491807961912637697805217068844163 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 6362652726495779155720667454971289844586313999742786004289447728289331574334551776461566523105248760751712037797184161410234632550496202544730693089940677580554240) * (606789848947122493335787530419472679575568580602911568097061894253667027886824777265698101339840770793124393253057876721404517417001362089608258542055194624000000000000000000000 : Int) = (856204605329899824357538541343566465033897180000845980736637974445997537139524459738364743718953100335223717865695020874462576596821067987635107663532963274841480828123325259539 : Int) * 6362652726495779155720667454971289844586313999742786004289447728289331574334551776461566523105248760751712037797184161410234632550496202544730693089940677580554240 * 250000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS002G013082P01LogY * q11EdgeS002G013082P01LogH0)) + ((2 : Rat) * ((q11EdgeS002G013082P01LogY * q11EdgeS002G013082P01LogP6) / ((1 : Rat) - (q11EdgeS002G013082P01LogY ^ 2))))) + ((q11EdgeS002G013082P01LogUp - q11EdgeS002G013082P01LogDown) / q11EdgeS002G013082P01LogDown)) + ((q11EdgeS002G013082P01LogK : Rat) * L2.hi)) = N3.frac (856204605329899824357538541343566465033897180000845980736637974445997537139524459738364743718953100335223717865695020874462576596821067987635107663532963274841480828123325259539) (606789848947122493335787530419472679575568580602911568097061894253667027886824777265698101339840770793124393253057876721404517417001362089608258542055194624000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (606789848947122493335787530419472679575568580602911568097061894253667027886824777265698101339840770793124393253057876721404517417001362089608258542055194624000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1551454627905 : Int) * 606789848947122493335787530419472679575568580602911568097061894253667027886824777265698101339840770793124393253057876721404517417001362089608258542055194624000000000000000000000 ≤ (856204605329361440922257879710003586629559241081504275081014476315134823568878001725713571420811805961181457559707551834952406602378667633806611753125740465443294012272125026541 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 204758596350534762106591708637865130848808739381871053596651775198628066709314853763576852941687402780510396332409356690038501973439952291256185814591694136678308202682112802816 rfl
  have hInt114 : (856204605329361440922257879710003586629559241081504275081014476315134823568878001725713571420811805961181457559707551834952406602378667633806611753125740465443294012272125026541 : Int) * 1099511627776 < ((1551454627905 : Int)+1) * 606789848947122493335787530419472679575568580602911568097061894253667027886824777265698101339840770793124393253057876721404517417001362089608258542055194624000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 402031252596587731229195821781607548726759841221040514500410119055038961177509923502121248398153368012613996920648520031366015443561409798352072727463500487321691797317887197183 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS002G013082P01LogY * q11EdgeS002G013082P01LogH0)) - ((2 : Rat) * ((q11EdgeS002G013082P01LogY * q11EdgeS002G013082P01LogP6) / ((1 : Rat) - (q11EdgeS002G013082P01LogY ^ 2))))) + ((q11EdgeS002G013082P01LogK : Rat) * L2.lo))) = N3.frac (1551454627905) 1099511627776 := root129_rdn_cert (1551454627905 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (606789848947122493335787530419472679575568580602911568097061894253667027886824777265698101339840770793124393253057876721404517417001362089608258542055194624000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1551454627907 : Int)-1) * 606789848947122493335787530419472679575568580602911568097061894253667027886824777265698101339840770793124393253057876721404517417001362089608258542055194624000000000000000000000 < (856204605329899824357538541343566465033897180000845980736637974445997537139524459738364743718953100335223717865695020874462576596821067987635107663532963274841480828123325259539 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 189927594696487288903795847019957172071501314557817203559745542190893260921418531301852108048643262037979925769581748264470471067086482187252537461452676352173835389623561355263 rfl
  have hInt118 : (856204605329899824357538541343566465033897180000845980736637974445997537139524459738364743718953100335223717865695020874462576596821067987635107663532963274841480828123325259539 : Int) * 1099511627776 ≤ (1551454627907 : Int) * 606789848947122493335787530419472679575568580602911568097061894253667027886824777265698101339840770793124393253057876721404517417001362089608258542055194624000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 416862254250635204431991683399515507504067266045094364537316352062773766965406245963845993291197508755144467483476128456934046349914879902355721080602518271826164610376438644736 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS002G013082P01LogY * q11EdgeS002G013082P01LogH0)) + ((2 : Rat) * ((q11EdgeS002G013082P01LogY * q11EdgeS002G013082P01LogP6) / ((1 : Rat) - (q11EdgeS002G013082P01LogY ^ 2))))) + ((q11EdgeS002G013082P01LogUp - q11EdgeS002G013082P01LogDown) / q11EdgeS002G013082P01LogDown)) + ((q11EdgeS002G013082P01LogK : Rat) * L2.hi))) = N3.frac (1551454627907) 1099511627776 := root129_rup_cert (1551454627907 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS002G013082P01LogPositive.lo = N3.frac (1551454627905) (1099511627776) := rfl
  have hBridge121 : q11EdgeS002G013082P01LogPositive.hi = N3.frac (1551454627907) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1551454627905 : Int) * 1099511627776 = (1551454627905 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS002G013082P01LogY * q11EdgeS002G013082P01LogH0)) - ((2 : Rat) * ((q11EdgeS002G013082P01LogY * q11EdgeS002G013082P01LogP6) / ((1 : Rat) - (q11EdgeS002G013082P01LogY ^ 2))))) + ((q11EdgeS002G013082P01LogK : Rat) * L2.lo))) = q11EdgeS002G013082P01LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1551454627907 : Int) * 1099511627776 = (1551454627907 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS002G013082P01LogY * q11EdgeS002G013082P01LogH0)) + ((2 : Rat) * ((q11EdgeS002G013082P01LogY * q11EdgeS002G013082P01LogP6) / ((1 : Rat) - (q11EdgeS002G013082P01LogY ^ 2))))) + ((q11EdgeS002G013082P01LogUp - q11EdgeS002G013082P01LogDown) / q11EdgeS002G013082P01LogDown)) + ((q11EdgeS002G013082P01LogK : Rat) * L2.hi))) = q11EdgeS002G013082P01LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS002G013082P01LogValue : QI := ⟨((1551454627905 : Rat) / 1099511627776), ((1551454627907 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G013082P01LogValue_exact : logI q11EdgeS002G013082P01LogArgument = q11EdgeS002G013082P01LogValue := by
  refine q11LogI082_exact q11EdgeS002G013082P01LogArgument q11EdgeS002G013082P01LogK q11EdgeS002G013082P01LogPositive q11EdgeS002G013082P01LogValue q11EdgeS002G013082P01LogK_exact q11EdgeS002G013082P01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G013082P01LogArgument = N3.frac (6321173363790798170146901057050691834369) (1541668213477669505672646981510006250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1541668213477669505672646981510006250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1541668213477669505672646981510006249999 rfl
  have hInt7 : (0 : Int) * 1541668213477669505672646981510006250000 < (6321173363790798170146901057050691834369 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6321173363790798170146901057050691834368 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G013082P01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G013082P01LogPositive.lo = N3.frac (1551454627905) (1099511627776) := rfl
  have hBridge10 : q11EdgeS002G013082P01LogPositive.hi = N3.frac (1551454627907) (1099511627776) := rfl
  have hBridge11 : q11EdgeS002G013082P01LogValue.lo = N3.frac (1551454627905) (1099511627776) := rfl
  have hBridge12 : q11EdgeS002G013082P01LogValue.hi = N3.frac (1551454627907) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1551454627905 : Int) * 1099511627776 = (1551454627905 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS002G013082P01LogPositive.lo = q11EdgeS002G013082P01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1551454627907 : Int) * 1099511627776 = (1551454627907 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS002G013082P01LogPositive.hi = q11EdgeS002G013082P01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G013082P01AtanMagnitude : Rat := ((79245691110762348287 : Rat) / 6426025534375000000)
def q11EdgeS002G013082P01AtanReduced : Rat := ((6426025534375000000 : Rat) / 79245691110762348287)
def q11EdgeS002G013082P01AtanRatio : Rat := ((6426025534375000000 : Rat) / 79245691110762348287)
def q11EdgeS002G013082P01AtanDown : Rat := ((44579646517 : Rat) / 549755813888)
def q11EdgeS002G013082P01AtanUp : Rat := ((89159293035 : Rat) / 1099511627776)
def q11EdgeS002G013082P01AtanIndex : Nat := 0
theorem q11EdgeS002G013082P01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G013082P01AtanArgument = q11EdgeS002G013082P01AtanMagnitude := by
  have hBridge1 : q11EdgeS002G013082P01AtanArgument = N3.frac (79245691110762348287) (6426025534375000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (6426025534375000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6426025534374999999 rfl
  have hInt5 : (0 : Int) * 6426025534375000000 ≤ (79245691110762348287 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 79245691110762348287 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G013082P01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G013082P01AtanMagnitude = N3.frac (79245691110762348287) (6426025534375000000) := rfl
  have hInt8 : (6426025534375000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (6426025534375000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (79245691110762348287 : Int) * 6426025534375000000 = (79245691110762348287 : Int) * 6426025534375000000 := rfl
  have hBridge11 : q11EdgeS002G013082P01AtanArgument = q11EdgeS002G013082P01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G013082P01AtanReduced_exact : q11AtanPArg082 q11EdgeS002G013082P01AtanMagnitude = q11EdgeS002G013082P01AtanReduced := by
  have hBridge1 : q11EdgeS002G013082P01AtanMagnitude = N3.frac (79245691110762348287) (6426025534375000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (6426025534375000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6426025534374999999 rfl
  have hInt5 : (1 : Int) * 6426025534375000000 < (79245691110762348287 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 72819665576387348286 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G013082P01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (6426025534375000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (79245691110762348287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (79245691110762348287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 6426025534375000000 * (79245691110762348287 : Int) = (6426025534375000000 : Int) * 1 * (79245691110762348287 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G013082P01AtanMagnitude) = N3.frac (6426025534375000000) (79245691110762348287) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G013082P01AtanReduced = N3.frac (6426025534375000000) (79245691110762348287) := rfl
  have hInt14 : (79245691110762348287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (79245691110762348287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (6426025534375000000 : Int) * 79245691110762348287 = (6426025534375000000 : Int) * 79245691110762348287 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G013082P01AtanMagnitude) = q11EdgeS002G013082P01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G013082P01AtanIndex_exact : atIdx q11EdgeS002G013082P01AtanReduced = q11EdgeS002G013082P01AtanIndex := by
  have hBridge1 : q11EdgeS002G013082P01AtanReduced = N3.frac (6426025534375000000) (79245691110762348287) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (79245691110762348287 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 79245691110762348286 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (6426025534375000000 : Int) * 8 < (1 : Int) * 79245691110762348287 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27837486835762348286 rfl
  have hBridge13 : q11EdgeS002G013082P01AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G013082P01AtanIndex]
theorem q11EdgeS002G013082P01AtanRatio_exact : (q11EdgeS002G013082P01AtanReduced - (q11EdgeS002G013082P01AtanIndex : Rat) / 4) / (1 + q11EdgeS002G013082P01AtanReduced * ((q11EdgeS002G013082P01AtanIndex : Rat) / 4)) = q11EdgeS002G013082P01AtanRatio := by
  have hBridge1 : q11EdgeS002G013082P01AtanReduced = N3.frac (6426025534375000000) (79245691110762348287) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G013082P01AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G013082P01AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G013082P01AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G013082P01AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (79245691110762348287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (79245691110762348287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((6426025534375000000 : Int) * 1 - (0 : Int) * 79245691110762348287) * (79245691110762348287 : Int) = (6426025534375000000 : Int) * 79245691110762348287 * 1 := rfl
  have hBridge16 : (q11EdgeS002G013082P01AtanReduced - ((q11EdgeS002G013082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (6426025534375000000) (79245691110762348287) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (79245691110762348287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (6426025534375000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 79245691110762348287 * 1 := rfl
  have hBridge22 : (q11EdgeS002G013082P01AtanReduced * ((q11EdgeS002G013082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G013082P01AtanReduced * ((q11EdgeS002G013082P01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (79245691110762348287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (79245691110762348287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (6426025534375000000 : Int) * 1 * (79245691110762348287 : Int) = (6426025534375000000 : Int) * 79245691110762348287 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G013082P01AtanReduced - ((q11EdgeS002G013082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G013082P01AtanReduced * ((q11EdgeS002G013082P01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (6426025534375000000) (79245691110762348287) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G013082P01AtanRatio = N3.frac (6426025534375000000) (79245691110762348287) := rfl
  have hInt35 : (79245691110762348287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (79245691110762348287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (6426025534375000000 : Int) * 79245691110762348287 = (6426025534375000000 : Int) * 79245691110762348287 := rfl
  have hBridge38 : ((q11EdgeS002G013082P01AtanReduced - ((q11EdgeS002G013082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G013082P01AtanReduced * ((q11EdgeS002G013082P01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G013082P01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G013082P01AtanDown_exact : rdn q11EdgeS002G013082P01AtanRatio = q11EdgeS002G013082P01AtanDown := by
  have hBridge1 : q11EdgeS002G013082P01AtanRatio = N3.frac (6426025534375000000) (79245691110762348287) := rfl
  have hInt2 : 0 < (79245691110762348287 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (89159293034 : Int) * 79245691110762348287 ≤ (6426025534375000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4487330745399067242 rfl
  have hInt4 : (6426025534375000000 : Int) * 1099511627776 < ((89159293034 : Int)+1) * 79245691110762348287 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 74758360365363281044 rfl
  have hBridge5 : (rdn q11EdgeS002G013082P01AtanRatio) = N3.frac (89159293034) 1099511627776 := root129_rdn_cert (89159293034 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G013082P01AtanDown = N3.frac (44579646517) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (89159293034 : Int) * 549755813888 = (44579646517 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G013082P01AtanRatio) = q11EdgeS002G013082P01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G013082P01AtanUp_exact : rup q11EdgeS002G013082P01AtanRatio = q11EdgeS002G013082P01AtanUp := by
  have hBridge1 : q11EdgeS002G013082P01AtanRatio = N3.frac (6426025534375000000) (79245691110762348287) := rfl
  have hInt2 : 0 < (79245691110762348287 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((89159293035 : Int)-1) * 79245691110762348287 < (6426025534375000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4487330745399067241 rfl
  have hInt4 : (6426025534375000000 : Int) * 1099511627776 ≤ (89159293035 : Int) * 79245691110762348287 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 74758360365363281045 rfl
  have hBridge5 : (rup q11EdgeS002G013082P01AtanRatio) = N3.frac (89159293035) 1099511627776 := root129_rup_cert (89159293035 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G013082P01AtanUp = N3.frac (89159293035) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (89159293035 : Int) * 1099511627776 = (89159293035 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G013082P01AtanRatio) = q11EdgeS002G013082P01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G013082P01AtanH0 : Rat := ((1245530301955261744224276606459108421444017607070113019997016690579229564716801133670423788403970794330763196103489488731 : Rat) / (495 * 2 ^ 390))
def q11EdgeS002G013082P01AtanH1 : Rat := ((1371304180281567014350832150996517806516911263100853858665950798550930345514083339607428920713741 : Rat) / (495 * 2 ^ 312))
def q11EdgeS002G013082P01AtanH2 : Rat := ((2720319965094077417625011550317782736917542213550931153560789638652393291 : Rat) / (495 * 2 ^ 234))
def q11EdgeS002G013082P01AtanH3 : Rat := ((8997041065547084090267901061373897874702790243855 : Rat) / (693 * 2 ^ 156))
def q11EdgeS002G013082P01AtanH4 : Rat := ((3306659899988004198360383 : Rat) / (99 * 2 ^ 78))
def q11EdgeS002G013082P01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G013082P01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G013082P01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G013082P01AtanP1 : Rat := ((1987344883580670231289 : Rat) / (1 * 2 ^ 78))
def q11EdgeS002G013082P01AtanP2 : Rat := ((3949539686294267715062419205879220754601521 : Rat) / (1 * 2 ^ 156))
def q11EdgeS002G013082P01AtanP3 : Rat := ((7849097488055718298886977771825173392034494287540597310101190569 : Rat) / (1 * 2 ^ 234))
def q11EdgeS002G013082P01AtanP4 : Rat := ((15598863733613422633981722729705230925283430483061735187205513200543678010695495513441 : Rat) / (1 * 2 ^ 312))
def q11EdgeS002G013082P01AtanP5 : Rat := ((31000322030668706383802858786993557306151985767376442653872734496509726376290952430803725867943247278255449 : Rat) / (1 * 2 ^ 390))
def q11EdgeS002G013082P01AtanP6 : Rat := ((61608331377002586863661925378320469881571368241000551001046034141410511785311148610713167374944642480746201404807778311254543761 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS002G013082P01AtanH6_exact : hsum (-q11EdgeS002G013082P01AtanDown ^ 2) 6 0 = q11EdgeS002G013082P01AtanH6 := by
  have hBridge1 : q11EdgeS002G013082P01AtanDown = N3.frac (44579646517) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (44579646517 : Int) * (44579646517 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1987344883580670231289 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G013082P01AtanDown * q11EdgeS002G013082P01AtanDown) = N3.frac (1987344883580670231289) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G013082P01AtanDown ^ 2) = (q11EdgeS002G013082P01AtanDown * q11EdgeS002G013082P01AtanDown) := pow_two q11EdgeS002G013082P01AtanDown
  have hBridge8 : (q11EdgeS002G013082P01AtanDown ^ 2) = N3.frac (1987344883580670231289) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G013082P01AtanDown ^ 2)) = N3.frac (-1987344883580670231289) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1987344883580670231289) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G013082P01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G013082P01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G013082P01AtanH5_exact : hsum (-q11EdgeS002G013082P01AtanDown ^ 2) 5 1 = q11EdgeS002G013082P01AtanH5 := by
  have hBridge1 : q11EdgeS002G013082P01AtanDown = N3.frac (44579646517) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (44579646517 : Int) * (44579646517 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1987344883580670231289 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G013082P01AtanDown * q11EdgeS002G013082P01AtanDown) = N3.frac (1987344883580670231289) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G013082P01AtanDown ^ 2) = (q11EdgeS002G013082P01AtanDown * q11EdgeS002G013082P01AtanDown) := pow_two q11EdgeS002G013082P01AtanDown
  have hBridge8 : (q11EdgeS002G013082P01AtanDown ^ 2) = N3.frac (1987344883580670231289) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G013082P01AtanDown ^ 2)) = N3.frac (-1987344883580670231289) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1987344883580670231289) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G013082P01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G013082P01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1987344883580670231289 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G013082P01AtanDown ^ 2)) * q11EdgeS002G013082P01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G013082P01AtanDown ^ 2)) * q11EdgeS002G013082P01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G013082P01AtanDown ^ 2)) * q11EdgeS002G013082P01AtanH6)) = q11EdgeS002G013082P01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G013082P01AtanDown ^ 2) 5 0 q11EdgeS002G013082P01AtanH6 q11EdgeS002G013082P01AtanH5 q11EdgeS002G013082P01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_8a6a18c26a9eb5a4 : q11EdgeS002G013082P01AtanH4 = N3.frac (3306659899988004198360383) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS002G013082P01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G013082P01AtanH4_exact : hsum (-q11EdgeS002G013082P01AtanDown ^ 2) 4 2 = q11EdgeS002G013082P01AtanH4 := by
  have hBridge1 : q11EdgeS002G013082P01AtanDown = N3.frac (44579646517) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (44579646517 : Int) * (44579646517 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1987344883580670231289 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G013082P01AtanDown * q11EdgeS002G013082P01AtanDown) = N3.frac (1987344883580670231289) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G013082P01AtanDown ^ 2) = (q11EdgeS002G013082P01AtanDown * q11EdgeS002G013082P01AtanDown) := pow_two q11EdgeS002G013082P01AtanDown
  have hBridge8 : (q11EdgeS002G013082P01AtanDown ^ 2) = N3.frac (1987344883580670231289) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G013082P01AtanDown ^ 2)) = N3.frac (-1987344883580670231289) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1987344883580670231289) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G013082P01AtanH4 = N3.frac (3306659899988004198360383) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_8a6a18c26a9eb5a4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G013082P01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1987344883580670231289 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-1987344883580670231289 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G013082P01AtanDown ^ 2)) * q11EdgeS002G013082P01AtanH5) = N3.frac (-1987344883580670231289) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-1987344883580670231289 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3306659899988004198360383 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G013082P01AtanDown ^ 2)) * q11EdgeS002G013082P01AtanH5)) = N3.frac (3306659899988004198360383) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3306659899988004198360383 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3306659899988004198360383 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G013082P01AtanDown ^ 2)) * q11EdgeS002G013082P01AtanH5)) = q11EdgeS002G013082P01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G013082P01AtanDown ^ 2) 4 1 q11EdgeS002G013082P01AtanH5 q11EdgeS002G013082P01AtanH4 q11EdgeS002G013082P01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_c5b4958a2bc8e718 : q11EdgeS002G013082P01AtanH3 = N3.frac (8997041065547084090267901061373897874702790243855) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS002G013082P01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G013082P01AtanH3_exact : hsum (-q11EdgeS002G013082P01AtanDown ^ 2) 3 3 = q11EdgeS002G013082P01AtanH3 := by
  have hBridge1 : q11EdgeS002G013082P01AtanDown = N3.frac (44579646517) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (44579646517 : Int) * (44579646517 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1987344883580670231289 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G013082P01AtanDown * q11EdgeS002G013082P01AtanDown) = N3.frac (1987344883580670231289) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G013082P01AtanDown ^ 2) = (q11EdgeS002G013082P01AtanDown * q11EdgeS002G013082P01AtanDown) := pow_two q11EdgeS002G013082P01AtanDown
  have hBridge8 : (q11EdgeS002G013082P01AtanDown ^ 2) = N3.frac (1987344883580670231289) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G013082P01AtanDown ^ 2)) = N3.frac (-1987344883580670231289) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1987344883580670231289) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G013082P01AtanH3 = N3.frac (8997041065547084090267901061373897874702790243855) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_c5b4958a2bc8e718
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G013082P01AtanH4 = N3.frac (3306659899988004198360383) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_8a6a18c26a9eb5a4
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-1987344883580670231289 : Int) * (3306659899988004198360383 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-6571473633982530873914120151157615631184623687 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G013082P01AtanDown ^ 2)) * q11EdgeS002G013082P01AtanH4) = N3.frac (-6571473633982530873914120151157615631184623687) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-6571473633982530873914120151157615631184623687 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (8997041065547084090267901061373897874702790243855 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G013082P01AtanDown ^ 2)) * q11EdgeS002G013082P01AtanH4)) = N3.frac (8997041065547084090267901061373897874702790243855) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (8997041065547084090267901061373897874702790243855 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (8997041065547084090267901061373897874702790243855 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G013082P01AtanDown ^ 2)) * q11EdgeS002G013082P01AtanH4)) = q11EdgeS002G013082P01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G013082P01AtanDown ^ 2) 3 2 q11EdgeS002G013082P01AtanH4 q11EdgeS002G013082P01AtanH3 q11EdgeS002G013082P01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_f76338daabaa5e76 : q11EdgeS002G013082P01AtanH2 = N3.frac (2720319965094077417625011550317782736917542213550931153560789638652393291) (((495 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS002G013082P01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G013082P01AtanH2_exact : hsum (-q11EdgeS002G013082P01AtanDown ^ 2) 2 4 = q11EdgeS002G013082P01AtanH2 := by
  have hBridge1 : q11EdgeS002G013082P01AtanDown = N3.frac (44579646517) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (44579646517 : Int) * (44579646517 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1987344883580670231289 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G013082P01AtanDown * q11EdgeS002G013082P01AtanDown) = N3.frac (1987344883580670231289) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G013082P01AtanDown ^ 2) = (q11EdgeS002G013082P01AtanDown * q11EdgeS002G013082P01AtanDown) := pow_two q11EdgeS002G013082P01AtanDown
  have hBridge8 : (q11EdgeS002G013082P01AtanDown ^ 2) = N3.frac (1987344883580670231289) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G013082P01AtanDown ^ 2)) = N3.frac (-1987344883580670231289) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1987344883580670231289) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G013082P01AtanH2 = N3.frac (2720319965094077417625011550317782736917542213550931153560789638652393291) (((495 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_f76338daabaa5e76
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G013082P01AtanH3 = N3.frac (8997041065547084090267901061373897874702790243855) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_c5b4958a2bc8e718
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((99 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-1987344883580670231289 : Int) * (8997041065547084090267901061373897874702790243855 : Int) * (((99 * 2 ^ 234 : Nat) : Int) : Int) = (-2554317646997168439830354228783868450619387885708384456713990794425585 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G013082P01AtanDown ^ 2)) * q11EdgeS002G013082P01AtanH3) = N3.frac (-2554317646997168439830354228783868450619387885708384456713990794425585) (((99 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((495 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 234 : Nat) : Int) + (-2554317646997168439830354228783868450619387885708384456713990794425585 : Int) * 5) * (((495 * 2 ^ 234 : Nat) : Int) : Int) = (2720319965094077417625011550317782736917542213550931153560789638652393291 : Int) * 5 * ((99 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G013082P01AtanDown ^ 2)) * q11EdgeS002G013082P01AtanH3)) = N3.frac (2720319965094077417625011550317782736917542213550931153560789638652393291) (((495 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (2720319965094077417625011550317782736917542213550931153560789638652393291 : Int) * ((495 * 2 ^ 234 : Nat) : Int) = (2720319965094077417625011550317782736917542213550931153560789638652393291 : Int) * ((495 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G013082P01AtanDown ^ 2)) * q11EdgeS002G013082P01AtanH3)) = q11EdgeS002G013082P01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G013082P01AtanDown ^ 2) 2 3 q11EdgeS002G013082P01AtanH3 q11EdgeS002G013082P01AtanH2 q11EdgeS002G013082P01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_9db749c7da08627a : q11EdgeS002G013082P01AtanH1 = N3.frac (1371304180281567014350832150996517806516911263100853858665950798550930345514083339607428920713741) (((495 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS002G013082P01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G013082P01AtanH1_exact : hsum (-q11EdgeS002G013082P01AtanDown ^ 2) 1 5 = q11EdgeS002G013082P01AtanH1 := by
  have hBridge1 : q11EdgeS002G013082P01AtanDown = N3.frac (44579646517) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (44579646517 : Int) * (44579646517 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1987344883580670231289 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G013082P01AtanDown * q11EdgeS002G013082P01AtanDown) = N3.frac (1987344883580670231289) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G013082P01AtanDown ^ 2) = (q11EdgeS002G013082P01AtanDown * q11EdgeS002G013082P01AtanDown) := pow_two q11EdgeS002G013082P01AtanDown
  have hBridge8 : (q11EdgeS002G013082P01AtanDown ^ 2) = N3.frac (1987344883580670231289) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G013082P01AtanDown ^ 2)) = N3.frac (-1987344883580670231289) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1987344883580670231289) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G013082P01AtanH1 = N3.frac (1371304180281567014350832150996517806516911263100853858665950798550930345514083339607428920713741) (((495 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_9db749c7da08627a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G013082P01AtanH2 = N3.frac (2720319965094077417625011550317782736917542213550931153560789638652393291) (((495 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_f76338daabaa5e76
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-1987344883580670231289 : Int) * (2720319965094077417625011550317782736917542213550931153560789638652393291 : Int) * (((495 * 2 ^ 312 : Nat) : Int) : Int) = (-5406213964332062192834183058076329848113136074332496963978362740734712117970139899558361882099 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((495 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G013082P01AtanDown ^ 2)) * q11EdgeS002G013082P01AtanH2) = N3.frac (-5406213964332062192834183058076329848113136074332496963978362740734712117970139899558361882099) (((495 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 312 : Nat) : Int) + (-5406213964332062192834183058076329848113136074332496963978362740734712117970139899558361882099 : Int) * 3) * (((495 * 2 ^ 312 : Nat) : Int) : Int) = (1371304180281567014350832150996517806516911263100853858665950798550930345514083339607428920713741 : Int) * 3 * ((495 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G013082P01AtanDown ^ 2)) * q11EdgeS002G013082P01AtanH2)) = N3.frac (1371304180281567014350832150996517806516911263100853858665950798550930345514083339607428920713741) (((495 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (1371304180281567014350832150996517806516911263100853858665950798550930345514083339607428920713741 : Int) * ((495 * 2 ^ 312 : Nat) : Int) = (1371304180281567014350832150996517806516911263100853858665950798550930345514083339607428920713741 : Int) * ((495 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G013082P01AtanDown ^ 2)) * q11EdgeS002G013082P01AtanH2)) = q11EdgeS002G013082P01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G013082P01AtanDown ^ 2) 1 4 q11EdgeS002G013082P01AtanH2 q11EdgeS002G013082P01AtanH1 q11EdgeS002G013082P01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_9e60b19f4dc1682b : q11EdgeS002G013082P01AtanH0 = N3.frac (1245530301955261744224276606459108421444017607070113019997016690579229564716801133670423788403970794330763196103489488731) (((495 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS002G013082P01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G013082P01AtanH0_exact : hsum (-q11EdgeS002G013082P01AtanDown ^ 2) 0 6 = q11EdgeS002G013082P01AtanH0 := by
  have hBridge1 : q11EdgeS002G013082P01AtanDown = N3.frac (44579646517) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (44579646517 : Int) * (44579646517 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1987344883580670231289 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G013082P01AtanDown * q11EdgeS002G013082P01AtanDown) = N3.frac (1987344883580670231289) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G013082P01AtanDown ^ 2) = (q11EdgeS002G013082P01AtanDown * q11EdgeS002G013082P01AtanDown) := pow_two q11EdgeS002G013082P01AtanDown
  have hBridge8 : (q11EdgeS002G013082P01AtanDown ^ 2) = N3.frac (1987344883580670231289) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G013082P01AtanDown ^ 2)) = N3.frac (-1987344883580670231289) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1987344883580670231289) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G013082P01AtanH0 = N3.frac (1245530301955261744224276606459108421444017607070113019997016690579229564716801133670423788403970794330763196103489488731) (((495 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_9e60b19f4dc1682b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G013082P01AtanH1 = N3.frac (1371304180281567014350832150996517806516911263100853858665950798550930345514083339607428920713741) (((495 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_9db749c7da08627a
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-1987344883580670231289 : Int) * (1371304180281567014350832150996517806516911263100853858665950798550930345514083339607428920713741 : Int) * (((495 * 2 ^ 390 : Nat) : Int) : Int) = (-2725254346515357220723383913441263900908533018232330443585244467274901004230498499180166550783333169990778629430442149 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((495 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G013082P01AtanDown ^ 2)) * q11EdgeS002G013082P01AtanH1) = N3.frac (-2725254346515357220723383913441263900908533018232330443585244467274901004230498499180166550783333169990778629430442149) (((495 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 390 : Nat) : Int) + (-2725254346515357220723383913441263900908533018232330443585244467274901004230498499180166550783333169990778629430442149 : Int) * 1) * (((495 * 2 ^ 390 : Nat) : Int) : Int) = (1245530301955261744224276606459108421444017607070113019997016690579229564716801133670423788403970794330763196103489488731 : Int) * 1 * ((495 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G013082P01AtanDown ^ 2)) * q11EdgeS002G013082P01AtanH1)) = N3.frac (1245530301955261744224276606459108421444017607070113019997016690579229564716801133670423788403970794330763196103489488731) (((495 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (1245530301955261744224276606459108421444017607070113019997016690579229564716801133670423788403970794330763196103489488731 : Int) * ((495 * 2 ^ 390 : Nat) : Int) = (1245530301955261744224276606459108421444017607070113019997016690579229564716801133670423788403970794330763196103489488731 : Int) * ((495 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G013082P01AtanDown ^ 2)) * q11EdgeS002G013082P01AtanH1)) = q11EdgeS002G013082P01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G013082P01AtanDown ^ 2) 0 5 q11EdgeS002G013082P01AtanH1 q11EdgeS002G013082P01AtanH0 q11EdgeS002G013082P01AtanH1_exact hBridge33
theorem q11EdgeS002G013082P01AtanP0_exact : (q11EdgeS002G013082P01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G013082P01AtanP0 := by
  have hBridge1 : q11EdgeS002G013082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G013082P01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_d3e69481da8141ac : q11EdgeS002G013082P01AtanP1 = N3.frac (1987344883580670231289) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS002G013082P01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G013082P01AtanP1_exact : (q11EdgeS002G013082P01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G013082P01AtanP1 := by
  have hBridge1 : q11EdgeS002G013082P01AtanP1 = N3.frac (1987344883580670231289) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_d3e69481da8141ac
  have hBridge2 : q11EdgeS002G013082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G013082P01AtanDown = N3.frac (44579646517) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (44579646517 : Int) * (44579646517 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1987344883580670231289 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G013082P01AtanDown * q11EdgeS002G013082P01AtanDown) = N3.frac (1987344883580670231289) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G013082P01AtanDown ^ 2) = (q11EdgeS002G013082P01AtanDown * q11EdgeS002G013082P01AtanDown) := pow_two q11EdgeS002G013082P01AtanDown
  have hBridge10 : (q11EdgeS002G013082P01AtanDown ^ 2) = N3.frac (1987344883580670231289) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1987344883580670231289 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1987344883580670231289 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G013082P01AtanP0 * (q11EdgeS002G013082P01AtanDown ^ 2)) = N3.frac (1987344883580670231289) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1987344883580670231289 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (1987344883580670231289 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G013082P01AtanP0 * (q11EdgeS002G013082P01AtanDown ^ 2)) = q11EdgeS002G013082P01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G013082P01AtanDown ^ 2) 0 q11EdgeS002G013082P01AtanP0 q11EdgeS002G013082P01AtanP1 q11EdgeS002G013082P01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_85bee510c42eb95b : q11EdgeS002G013082P01AtanP2 = N3.frac (3949539686294267715062419205879220754601521) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS002G013082P01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G013082P01AtanP2_exact : (q11EdgeS002G013082P01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G013082P01AtanP2 := by
  have hBridge1 : q11EdgeS002G013082P01AtanP2 = N3.frac (3949539686294267715062419205879220754601521) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_85bee510c42eb95b
  have hBridge2 : q11EdgeS002G013082P01AtanP1 = N3.frac (1987344883580670231289) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_d3e69481da8141ac
  have hBridge3 : q11EdgeS002G013082P01AtanDown = N3.frac (44579646517) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (44579646517 : Int) * (44579646517 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1987344883580670231289 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G013082P01AtanDown * q11EdgeS002G013082P01AtanDown) = N3.frac (1987344883580670231289) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G013082P01AtanDown ^ 2) = (q11EdgeS002G013082P01AtanDown * q11EdgeS002G013082P01AtanDown) := pow_two q11EdgeS002G013082P01AtanDown
  have hBridge10 : (q11EdgeS002G013082P01AtanDown ^ 2) = N3.frac (1987344883580670231289) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1987344883580670231289 : Int) * (1987344883580670231289 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (3949539686294267715062419205879220754601521 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G013082P01AtanP1 * (q11EdgeS002G013082P01AtanDown ^ 2)) = N3.frac (3949539686294267715062419205879220754601521) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3949539686294267715062419205879220754601521 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (3949539686294267715062419205879220754601521 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G013082P01AtanP1 * (q11EdgeS002G013082P01AtanDown ^ 2)) = q11EdgeS002G013082P01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G013082P01AtanDown ^ 2) 1 q11EdgeS002G013082P01AtanP1 q11EdgeS002G013082P01AtanP2 q11EdgeS002G013082P01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_d7b6decdb650c9fe : q11EdgeS002G013082P01AtanP3 = N3.frac (7849097488055718298886977771825173392034494287540597310101190569) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS002G013082P01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G013082P01AtanP3_exact : (q11EdgeS002G013082P01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G013082P01AtanP3 := by
  have hBridge1 : q11EdgeS002G013082P01AtanP3 = N3.frac (7849097488055718298886977771825173392034494287540597310101190569) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_d7b6decdb650c9fe
  have hBridge2 : q11EdgeS002G013082P01AtanP2 = N3.frac (3949539686294267715062419205879220754601521) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_85bee510c42eb95b
  have hBridge3 : q11EdgeS002G013082P01AtanDown = N3.frac (44579646517) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (44579646517 : Int) * (44579646517 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1987344883580670231289 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G013082P01AtanDown * q11EdgeS002G013082P01AtanDown) = N3.frac (1987344883580670231289) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G013082P01AtanDown ^ 2) = (q11EdgeS002G013082P01AtanDown * q11EdgeS002G013082P01AtanDown) := pow_two q11EdgeS002G013082P01AtanDown
  have hBridge10 : (q11EdgeS002G013082P01AtanDown ^ 2) = N3.frac (1987344883580670231289) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3949539686294267715062419205879220754601521 : Int) * (1987344883580670231289 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (7849097488055718298886977771825173392034494287540597310101190569 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G013082P01AtanP2 * (q11EdgeS002G013082P01AtanDown ^ 2)) = N3.frac (7849097488055718298886977771825173392034494287540597310101190569) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7849097488055718298886977771825173392034494287540597310101190569 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (7849097488055718298886977771825173392034494287540597310101190569 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G013082P01AtanP2 * (q11EdgeS002G013082P01AtanDown ^ 2)) = q11EdgeS002G013082P01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G013082P01AtanDown ^ 2) 2 q11EdgeS002G013082P01AtanP2 q11EdgeS002G013082P01AtanP3 q11EdgeS002G013082P01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_c6d3d03b26c204a9 : q11EdgeS002G013082P01AtanP4 = N3.frac (15598863733613422633981722729705230925283430483061735187205513200543678010695495513441) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS002G013082P01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G013082P01AtanP4_exact : (q11EdgeS002G013082P01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G013082P01AtanP4 := by
  have hBridge1 : q11EdgeS002G013082P01AtanP4 = N3.frac (15598863733613422633981722729705230925283430483061735187205513200543678010695495513441) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_c6d3d03b26c204a9
  have hBridge2 : q11EdgeS002G013082P01AtanP3 = N3.frac (7849097488055718298886977771825173392034494287540597310101190569) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_d7b6decdb650c9fe
  have hBridge3 : q11EdgeS002G013082P01AtanDown = N3.frac (44579646517) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (44579646517 : Int) * (44579646517 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1987344883580670231289 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G013082P01AtanDown * q11EdgeS002G013082P01AtanDown) = N3.frac (1987344883580670231289) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G013082P01AtanDown ^ 2) = (q11EdgeS002G013082P01AtanDown * q11EdgeS002G013082P01AtanDown) := pow_two q11EdgeS002G013082P01AtanDown
  have hBridge10 : (q11EdgeS002G013082P01AtanDown ^ 2) = N3.frac (1987344883580670231289) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7849097488055718298886977771825173392034494287540597310101190569 : Int) * (1987344883580670231289 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (15598863733613422633981722729705230925283430483061735187205513200543678010695495513441 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G013082P01AtanP3 * (q11EdgeS002G013082P01AtanDown ^ 2)) = N3.frac (15598863733613422633981722729705230925283430483061735187205513200543678010695495513441) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (15598863733613422633981722729705230925283430483061735187205513200543678010695495513441 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (15598863733613422633981722729705230925283430483061735187205513200543678010695495513441 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G013082P01AtanP3 * (q11EdgeS002G013082P01AtanDown ^ 2)) = q11EdgeS002G013082P01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G013082P01AtanDown ^ 2) 3 q11EdgeS002G013082P01AtanP3 q11EdgeS002G013082P01AtanP4 q11EdgeS002G013082P01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_ebbec3e56fc25aea : q11EdgeS002G013082P01AtanP5 = N3.frac (31000322030668706383802858786993557306151985767376442653872734496509726376290952430803725867943247278255449) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS002G013082P01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G013082P01AtanP5_exact : (q11EdgeS002G013082P01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G013082P01AtanP5 := by
  have hBridge1 : q11EdgeS002G013082P01AtanP5 = N3.frac (31000322030668706383802858786993557306151985767376442653872734496509726376290952430803725867943247278255449) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_ebbec3e56fc25aea
  have hBridge2 : q11EdgeS002G013082P01AtanP4 = N3.frac (15598863733613422633981722729705230925283430483061735187205513200543678010695495513441) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_c6d3d03b26c204a9
  have hBridge3 : q11EdgeS002G013082P01AtanDown = N3.frac (44579646517) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (44579646517 : Int) * (44579646517 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1987344883580670231289 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G013082P01AtanDown * q11EdgeS002G013082P01AtanDown) = N3.frac (1987344883580670231289) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G013082P01AtanDown ^ 2) = (q11EdgeS002G013082P01AtanDown * q11EdgeS002G013082P01AtanDown) := pow_two q11EdgeS002G013082P01AtanDown
  have hBridge10 : (q11EdgeS002G013082P01AtanDown ^ 2) = N3.frac (1987344883580670231289) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (15598863733613422633981722729705230925283430483061735187205513200543678010695495513441 : Int) * (1987344883580670231289 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (31000322030668706383802858786993557306151985767376442653872734496509726376290952430803725867943247278255449 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G013082P01AtanP4 * (q11EdgeS002G013082P01AtanDown ^ 2)) = N3.frac (31000322030668706383802858786993557306151985767376442653872734496509726376290952430803725867943247278255449) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (31000322030668706383802858786993557306151985767376442653872734496509726376290952430803725867943247278255449 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (31000322030668706383802858786993557306151985767376442653872734496509726376290952430803725867943247278255449 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G013082P01AtanP4 * (q11EdgeS002G013082P01AtanDown ^ 2)) = q11EdgeS002G013082P01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G013082P01AtanDown ^ 2) 4 q11EdgeS002G013082P01AtanP4 q11EdgeS002G013082P01AtanP5 q11EdgeS002G013082P01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_b712c2d8518cdaa1 : q11EdgeS002G013082P01AtanP6 = N3.frac (61608331377002586863661925378320469881571368241000551001046034141410511785311148610713167374944642480746201404807778311254543761) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS002G013082P01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G013082P01AtanP6_exact : (q11EdgeS002G013082P01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G013082P01AtanP6 := by
  have hBridge1 : q11EdgeS002G013082P01AtanP6 = N3.frac (61608331377002586863661925378320469881571368241000551001046034141410511785311148610713167374944642480746201404807778311254543761) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_b712c2d8518cdaa1
  have hBridge2 : q11EdgeS002G013082P01AtanP5 = N3.frac (31000322030668706383802858786993557306151985767376442653872734496509726376290952430803725867943247278255449) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_ebbec3e56fc25aea
  have hBridge3 : q11EdgeS002G013082P01AtanDown = N3.frac (44579646517) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (44579646517 : Int) * (44579646517 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1987344883580670231289 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G013082P01AtanDown * q11EdgeS002G013082P01AtanDown) = N3.frac (1987344883580670231289) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G013082P01AtanDown ^ 2) = (q11EdgeS002G013082P01AtanDown * q11EdgeS002G013082P01AtanDown) := pow_two q11EdgeS002G013082P01AtanDown
  have hBridge10 : (q11EdgeS002G013082P01AtanDown ^ 2) = N3.frac (1987344883580670231289) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (31000322030668706383802858786993557306151985767376442653872734496509726376290952430803725867943247278255449 : Int) * (1987344883580670231289 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (61608331377002586863661925378320469881571368241000551001046034141410511785311148610713167374944642480746201404807778311254543761 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G013082P01AtanP5 * (q11EdgeS002G013082P01AtanDown ^ 2)) = N3.frac (61608331377002586863661925378320469881571368241000551001046034141410511785311148610713167374944642480746201404807778311254543761) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (61608331377002586863661925378320469881571368241000551001046034141410511785311148610713167374944642480746201404807778311254543761 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (61608331377002586863661925378320469881571368241000551001046034141410511785311148610713167374944642480746201404807778311254543761 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G013082P01AtanP5 * (q11EdgeS002G013082P01AtanDown ^ 2)) = q11EdgeS002G013082P01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G013082P01AtanDown ^ 2) 5 q11EdgeS002G013082P01AtanP5 q11EdgeS002G013082P01AtanP6 q11EdgeS002G013082P01AtanP5_exact hBridge19
def q11EdgeS002G013082P01AtanSeries : QI := ⟨((218159400946317969707906319715555611096513000928379311457460458006480650339382182811142055832132761118085622572204632310614019889636906546104051325887193429 : Rat) / (6435 * 2 ^ 507)), ((218159400948772892324437547061846138138052063205453196962161592785664705455835961253748127085078565333134301257276964599245742178025983220222187240862637739 : Rat) / (6435 * 2 ^ 507))⟩
def q11EdgeS002G013082P01AtanShifted : QI := ⟨((218159400946317969707906319715555611096513000928379311457460458006480650339382182811142055832132761118085622572204632310614019889636906546104051325887193429 : Rat) / (6435 * 2 ^ 507)), ((218159400948772892324437547061846138138052063205453196962161592785664705455835961253748127085078565333134301257276964599245742178025983220222187240862637739 : Rat) / (6435 * 2 ^ 507))⟩
def q11EdgeS002G013082P01AtanPositive : QI := ⟨((76619397860358172346099681893034763493955638229900615189037950321310035212831678081411031241989969124306287025659597147942606246245997836465937798218287507004494523340353 : Rat) / (122737884521484375 * 2 ^ 507)), ((76619397860404996279319827294528789634531073538824120397114239562750003572692322719719998616411256964231670369037804087057023017339366749554974668494433798980485356775871 : Rat) / (122737884521484375 * 2 ^ 507))⟩
def q11EdgeS002G013082P01AtanValue : QI := ⟨((1638144190199 : Rat) / 1099511627776), ((1638144190201 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_a9b1d2506b766a54 : q11EdgeS002G013082P01AtanSeries.lo = N3.frac (218159400946317969707906319715555611096513000928379311457460458006480650339382182811142055832132761118085622572204632310614019889636906546104051325887193429) (((6435 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G013082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_79fb8e09e4eb06c2 : q11EdgeS002G013082P01AtanSeries.hi = N3.frac (218159400948772892324437547061846138138052063205453196962161592785664705455835961253748127085078565333134301257276964599245742178025983220222187240862637739) (((6435 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G013082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G013082P01AtanSeries_exact : atser q11EdgeS002G013082P01AtanRatio = q11EdgeS002G013082P01AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G013082P01AtanRatio q11EdgeS002G013082P01AtanDown q11EdgeS002G013082P01AtanUp q11EdgeS002G013082P01AtanH0 q11EdgeS002G013082P01AtanP6 q11EdgeS002G013082P01AtanSeries
    q11EdgeS002G013082P01AtanDown_exact q11EdgeS002G013082P01AtanUp_exact q11EdgeS002G013082P01AtanH0_exact q11EdgeS002G013082P01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G013082P01AtanDown = N3.frac (44579646517) (549755813888) := rfl
  have hBridge5 : q11EdgeS002G013082P01AtanUp = N3.frac (89159293035) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G013082P01AtanH0 = N3.frac (1245530301955261744224276606459108421444017607070113019997016690579229564716801133670423788403970794330763196103489488731) (((495 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_9e60b19f4dc1682b
  have hBridge7 : q11EdgeS002G013082P01AtanP6 = N3.frac (61608331377002586863661925378320469881571368241000551001046034141410511785311148610713167374944642480746201404807778311254543761) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_b712c2d8518cdaa1
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (44579646517 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 44579646517 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G013082P01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt14 : (((495 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt15 : (44579646517 : Int) * (1245530301955261744224276606459108421444017607070113019997016690579229564716801133670423788403970794330763196103489488731 : Int) * (((495 * 2 ^ 429 : Nat) : Int) : Int) = (55525300587377842505731117485979372442952167627509838466706356460571217977270769750012359264637021610457130861126713157853034899927 : Int) * 549755813888 * ((495 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G013082P01AtanDown * q11EdgeS002G013082P01AtanH0) = N3.frac (55525300587377842505731117485979372442952167627509838466706356460571217977270769750012359264637021610457130861126713157853034899927) (((495 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (44579646517 : Int) * (61608331377002586863661925378320469881571368241000551001046034141410511785311148610713167374944642480746201404807778311254543761 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (2746477635288975185376636305557158042465796448691844630028862699268794207177233597924848640852488964234607637016819581447826763675487730437 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G013082P01AtanDown * q11EdgeS002G013082P01AtanP6) = N3.frac (2746477635288975185376636305557158042465796448691844630028862699268794207177233597924848640852488964234607637016819581447826763675487730437) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (2746477635288975185376636305557158042465796448691844630028862699268794207177233597924848640852488964234607637016819581447826763675487730437 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (2746477635288975185376636305557158042465796448691844630028862699268794207177233597924848640852488964234607637016819581447826763675487730437 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G013082P01AtanDown * q11EdgeS002G013082P01AtanP6) / (13 : Rat)) = N3.frac (2746477635288975185376636305557158042465796448691844630028862699268794207177233597924848640852488964234607637016819581447826763675487730437) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((495 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt32 : ((55525300587377842505731117485979372442952167627509838466706356460571217977270769750012359264637021610457130861126713157853034899927 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (2746477635288975185376636305557158042465796448691844630028862699268794207177233597924848640852488964234607637016819581447826763675487730437 : Int) * ((495 * 2 ^ 429 : Nat) : Int)) * (((6435 * 2 ^ 507 : Nat) : Int) : Int) = (218159400946317969707906319715555611096513000928379311457460458006480650339382182811142055832132761118085622572204632310614019889636906546104051325887193429 : Int) * ((495 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G013082P01AtanDown * q11EdgeS002G013082P01AtanH0) - ((q11EdgeS002G013082P01AtanDown * q11EdgeS002G013082P01AtanP6) / (13 : Rat))) = N3.frac (218159400946317969707906319715555611096513000928379311457460458006480650339382182811142055832132761118085622572204632310614019889636906546104051325887193429) (((6435 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((495 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt37 : ((55525300587377842505731117485979372442952167627509838466706356460571217977270769750012359264637021610457130861126713157853034899927 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (2746477635288975185376636305557158042465796448691844630028862699268794207177233597924848640852488964234607637016819581447826763675487730437 : Int) * ((495 * 2 ^ 429 : Nat) : Int)) * (((6435 * 2 ^ 507 : Nat) : Int) : Int) = (218159400946320688720765255800989133966455502514841352595944662932664378913454458917407161293394706718240066536279224572174666541022539894600090058740326059 : Int) * ((495 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G013082P01AtanDown * q11EdgeS002G013082P01AtanH0) + ((q11EdgeS002G013082P01AtanDown * q11EdgeS002G013082P01AtanP6) / (13 : Rat))) = N3.frac (218159400946320688720765255800989133966455502514841352595944662932664378913454458917407161293394706718240066536279224572174666541022539894600090058740326059) (((6435 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((89159293035 : Int) * 549755813888 - (44579646517 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS002G013082P01AtanUp - q11EdgeS002G013082P01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt47 : ((218159400946320688720765255800989133966455502514841352595944662932664378913454458917407161293394706718240066536279224572174666541022539894600090058740326059 : Int) * 1099511627776 + (1 : Int) * ((6435 * 2 ^ 507 : Nat) : Int)) * (((6435 * 2 ^ 507 : Nat) : Int) : Int) = (218159400948772892324437547061846138138052063205453196962161592785664705455835961253748127085078565333134301257276964599245742178025983220222187240862637739 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G013082P01AtanDown * q11EdgeS002G013082P01AtanH0) + ((q11EdgeS002G013082P01AtanDown * q11EdgeS002G013082P01AtanP6) / (13 : Rat))) + (q11EdgeS002G013082P01AtanUp - q11EdgeS002G013082P01AtanDown)) = N3.frac (218159400948772892324437547061846138138052063205453196962161592785664705455835961253748127085078565333134301257276964599245742178025983220222187240862637739) (((6435 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G013082P01AtanSeries.lo = N3.frac (218159400946317969707906319715555611096513000928379311457460458006480650339382182811142055832132761118085622572204632310614019889636906546104051325887193429) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a9b1d2506b766a54
  have hBridge52 : q11EdgeS002G013082P01AtanSeries.hi = N3.frac (218159400948772892324437547061846138138052063205453196962161592785664705455835961253748127085078565333134301257276964599245742178025983220222187240862637739) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_79fb8e09e4eb06c2
  have hInt53 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt54 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt55 : (218159400946317969707906319715555611096513000928379311457460458006480650339382182811142055832132761118085622572204632310614019889636906546104051325887193429 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) = (218159400946317969707906319715555611096513000928379311457460458006480650339382182811142055832132761118085622572204632310614019889636906546104051325887193429 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G013082P01AtanDown * q11EdgeS002G013082P01AtanH0) - ((q11EdgeS002G013082P01AtanDown * q11EdgeS002G013082P01AtanP6) / (13 : Rat))) = q11EdgeS002G013082P01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt58 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt59 : (218159400948772892324437547061846138138052063205453196962161592785664705455835961253748127085078565333134301257276964599245742178025983220222187240862637739 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) = (218159400948772892324437547061846138138052063205453196962161592785664705455835961253748127085078565333134301257276964599245742178025983220222187240862637739 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G013082P01AtanDown * q11EdgeS002G013082P01AtanH0) + ((q11EdgeS002G013082P01AtanDown * q11EdgeS002G013082P01AtanP6) / (13 : Rat))) + (q11EdgeS002G013082P01AtanUp - q11EdgeS002G013082P01AtanDown)) = q11EdgeS002G013082P01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_169aa4f932878bc9 : q11EdgeS002G013082P01AtanShifted.lo = N3.frac (218159400946317969707906319715555611096513000928379311457460458006480650339382182811142055832132761118085622572204632310614019889636906546104051325887193429) (((6435 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G013082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1c64d88f5a55b32d : q11EdgeS002G013082P01AtanShifted.hi = N3.frac (218159400948772892324437547061846138138052063205453196962161592785664705455835961253748127085078565333134301257276964599245742178025983220222187240862637739) (((6435 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G013082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G013082P01AtanShifted_exact : atanS q11EdgeS002G013082P01AtanReduced = q11EdgeS002G013082P01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G013082P01AtanReduced q11EdgeS002G013082P01AtanRatio q11EdgeS002G013082P01AtanIndex q11EdgeS002G013082P01AtanSeries q11EdgeS002G013082P01AtanShifted
    q11EdgeS002G013082P01AtanIndex_exact q11EdgeS002G013082P01AtanRatio_exact q11EdgeS002G013082P01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G013082P01AtanSeries.lo = N3.frac (218159400946317969707906319715555611096513000928379311457460458006480650339382182811142055832132761118085622572204632310614019889636906546104051325887193429) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a9b1d2506b766a54
  have hBridge5 : q11EdgeS002G013082P01AtanSeries.hi = N3.frac (218159400948772892324437547061846138138052063205453196962161592785664705455835961253748127085078565333134301257276964599245742178025983220222187240862637739) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_79fb8e09e4eb06c2
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt8 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt9 : ((0 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) + (218159400946317969707906319715555611096513000928379311457460458006480650339382182811142055832132761118085622572204632310614019889636906546104051325887193429 : Int) * 1) * (((6435 * 2 ^ 507 : Nat) : Int) : Int) = (218159400946317969707906319715555611096513000928379311457460458006480650339382182811142055832132761118085622572204632310614019889636906546104051325887193429 : Int) * 1 * ((6435 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G013082P01AtanSeries.lo) = N3.frac (218159400946317969707906319715555611096513000928379311457460458006480650339382182811142055832132761118085622572204632310614019889636906546104051325887193429) (((6435 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt13 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt14 : ((0 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) + (218159400948772892324437547061846138138052063205453196962161592785664705455835961253748127085078565333134301257276964599245742178025983220222187240862637739 : Int) * 1) * (((6435 * 2 ^ 507 : Nat) : Int) : Int) = (218159400948772892324437547061846138138052063205453196962161592785664705455835961253748127085078565333134301257276964599245742178025983220222187240862637739 : Int) * 1 * ((6435 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G013082P01AtanSeries.hi) = N3.frac (218159400948772892324437547061846138138052063205453196962161592785664705455835961253748127085078565333134301257276964599245742178025983220222187240862637739) (((6435 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G013082P01AtanShifted.lo = N3.frac (218159400946317969707906319715555611096513000928379311457460458006480650339382182811142055832132761118085622572204632310614019889636906546104051325887193429) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_169aa4f932878bc9
  have hBridge17 : q11EdgeS002G013082P01AtanShifted.hi = N3.frac (218159400948772892324437547061846138138052063205453196962161592785664705455835961253748127085078565333134301257276964599245742178025983220222187240862637739) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_1c64d88f5a55b32d
  have hInt18 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt19 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt20 : (218159400946317969707906319715555611096513000928379311457460458006480650339382182811142055832132761118085622572204632310614019889636906546104051325887193429 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) = (218159400946317969707906319715555611096513000928379311457460458006480650339382182811142055832132761118085622572204632310614019889636906546104051325887193429 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G013082P01AtanSeries.lo) = q11EdgeS002G013082P01AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt23 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt24 : (218159400948772892324437547061846138138052063205453196962161592785664705455835961253748127085078565333134301257276964599245742178025983220222187240862637739 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) = (218159400948772892324437547061846138138052063205453196962161592785664705455835961253748127085078565333134301257276964599245742178025983220222187240862637739 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G013082P01AtanSeries.hi) = q11EdgeS002G013082P01AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G013082P01AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_517bbf770afbbe68 : q11EdgeS002G013082P01AtanPositive.lo = N3.frac (76619397860358172346099681893034763493955638229900615189037950321310035212831678081411031241989969124306287025659597147942606246245997836465937798218287507004494523340353) (((122737884521484375 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G013082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_af73bf859119778b : q11EdgeS002G013082P01AtanPositive.hi = N3.frac (76619397860404996279319827294528789634531073538824120397114239562750003572692322719719998616411256964231670369037804087057023017339366749554974668494433798980485356775871) (((122737884521484375 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G013082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G013082P01AtanPositive_exact : atanP q11EdgeS002G013082P01AtanMagnitude = q11EdgeS002G013082P01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G013082P01AtanMagnitude q11EdgeS002G013082P01AtanReduced q11EdgeS002G013082P01AtanShifted q11EdgeS002G013082P01AtanPositive
    q11EdgeS002G013082P01AtanReduced_exact q11EdgeS002G013082P01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G013082P01AtanMagnitude = N3.frac (79245691110762348287) (6426025534375000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6426025534375000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6426025534374999999 rfl
  have hInt7 : (1 : Int) * 6426025534375000000 < (79245691110762348287 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 72819665576387348286 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G013082P01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G013082P01AtanShifted.lo = N3.frac (218159400946317969707906319715555611096513000928379311457460458006480650339382182811142055832132761118085622572204632310614019889636906546104051325887193429) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_169aa4f932878bc9
  have hBridge24 : q11EdgeS002G013082P01AtanShifted.hi = N3.frac (218159400948772892324437547061846138138052063205453196962161592785664705455835961253748127085078565333134301257276964599245742178025983220222187240862637739) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_1c64d88f5a55b32d
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt32 : (((122737884521484375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt33 : ((157079632679489661923 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) - (218159400948772892324437547061846138138052063205453196962161592785664705455835961253748127085078565333134301257276964599245742178025983220222187240862637739 : Int) * 100000000000000000000) * (((122737884521484375 * 2 ^ 507 : Nat) : Int) : Int) = (76619397860358172346099681893034763493955638229900615189037950321310035212831678081411031241989969124306287025659597147942606246245997836465937798218287507004494523340353 : Int) * 100000000000000000000 * ((6435 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G013082P01AtanShifted.hi) = N3.frac (76619397860358172346099681893034763493955638229900615189037950321310035212831678081411031241989969124306287025659597147942606246245997836465937798218287507004494523340353) (((122737884521484375 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt42 : (((122737884521484375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt43 : ((314159265358979323847 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) - (218159400946317969707906319715555611096513000928379311457460458006480650339382182811142055832132761118085622572204632310614019889636906546104051325887193429 : Int) * 200000000000000000000) * (((122737884521484375 * 2 ^ 507 : Nat) : Int) : Int) = (76619397860404996279319827294528789634531073538824120397114239562750003572692322719719998616411256964231670369037804087057023017339366749554974668494433798980485356775871 : Int) * 200000000000000000000 * ((6435 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G013082P01AtanShifted.lo) = N3.frac (76619397860404996279319827294528789634531073538824120397114239562750003572692322719719998616411256964231670369037804087057023017339366749554974668494433798980485356775871) (((122737884521484375 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G013082P01AtanPositive.lo = N3.frac (76619397860358172346099681893034763493955638229900615189037950321310035212831678081411031241989969124306287025659597147942606246245997836465937798218287507004494523340353) (((122737884521484375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_517bbf770afbbe68
  have hBridge46 : q11EdgeS002G013082P01AtanPositive.hi = N3.frac (76619397860404996279319827294528789634531073538824120397114239562750003572692322719719998616411256964231670369037804087057023017339366749554974668494433798980485356775871) (((122737884521484375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_af73bf859119778b
  have hInt47 : (((122737884521484375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt48 : (((122737884521484375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt49 : (76619397860358172346099681893034763493955638229900615189037950321310035212831678081411031241989969124306287025659597147942606246245997836465937798218287507004494523340353 : Int) * ((122737884521484375 * 2 ^ 507 : Nat) : Int) = (76619397860358172346099681893034763493955638229900615189037950321310035212831678081411031241989969124306287025659597147942606246245997836465937798218287507004494523340353 : Int) * ((122737884521484375 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G013082P01AtanShifted.hi) = q11EdgeS002G013082P01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((122737884521484375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt52 : (((122737884521484375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt53 : (76619397860404996279319827294528789634531073538824120397114239562750003572692322719719998616411256964231670369037804087057023017339366749554974668494433798980485356775871 : Int) * ((122737884521484375 * 2 ^ 507 : Nat) : Int) = (76619397860404996279319827294528789634531073538824120397114239562750003572692322719719998616411256964231670369037804087057023017339366749554974668494433798980485356775871 : Int) * ((122737884521484375 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G013082P01AtanShifted.lo) = q11EdgeS002G013082P01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G013082P01AtanValue_exact : atanI q11EdgeS002G013082P01AtanArgument = q11EdgeS002G013082P01AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G013082P01AtanArgument q11EdgeS002G013082P01AtanMagnitude q11EdgeS002G013082P01AtanPositive q11EdgeS002G013082P01AtanValue
    q11EdgeS002G013082P01AtanMagnitude_exact q11EdgeS002G013082P01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G013082P01AtanArgument = N3.frac (79245691110762348287) (6426025534375000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6426025534375000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6426025534374999999 rfl
  have hInt7 : (0 : Int) * 6426025534375000000 ≤ (79245691110762348287 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 79245691110762348287 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G013082P01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G013082P01AtanPositive.lo = N3.frac (76619397860358172346099681893034763493955638229900615189037950321310035212831678081411031241989969124306287025659597147942606246245997836465937798218287507004494523340353) (((122737884521484375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_517bbf770afbbe68
  have hBridge10 : q11EdgeS002G013082P01AtanPositive.hi = N3.frac (76619397860404996279319827294528789634531073538824120397114239562750003572692322719719998616411256964231670369037804087057023017339366749554974668494433798980485356775871) (((122737884521484375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_af73bf859119778b
  have hInt11 : 0 < ((122737884521484375 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 122737884521484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt12 : (1638144190199 : Int) * ((122737884521484375 * 2 ^ 507 : Nat) : Int) ≤ (76619397860358172346099681893034763493955638229900615189037950321310035212831678081411031241989969124306287025659597147942606246245997836465937798218287507004494523340353 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 6950721059117840284060406325033450729592353787999274743371430294172167877000963597643413701429522709638802417533714167346024901168803227846106986310375106028751896444928 rfl
  have hInt13 : (76619397860358172346099681893034763493955638229900615189037950321310035212831678081411031241989969124306287025659597147942606246245997836465937798218287507004494523340353 : Int) * 1099511627776 < ((1638144190199 : Int)+1) * ((122737884521484375 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 44475715859367689338827473799687253724787752575006394007421977795912355999620327321970460917997218626459722514987889975584426870981520268975594857043224893971248103555071 rfl
  have hBridge14 : (rdn q11EdgeS002G013082P01AtanPositive.lo) = N3.frac (1638144190199) 1099511627776 := root129_rdn_cert (1638144190199 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((122737884521484375 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 122737884521484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt16 : ((1638144190201 : Int)-1) * ((122737884521484375 * 2 ^ 507 : Nat) : Int) < (76619397860404996279319827294528789634531073538824120397114239562750003572692322719719998616411256964231670369037804087057023017339366749554974668494433798980485356775871 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 7007743174389102413270270364304624109480877024567971438033907740401970788159158545656597944595943632109739914883017918159610039221281388430565257785023887170034410192895 rfl
  have hInt17 : (76619397860404996279319827294528789634531073538824120397114239562750003572692322719719998616411256964231670369037804087057023017339366749554974668494433798980485356775871 : Int) * 1099511627776 ≤ (1638144190201 : Int) * ((122737884521484375 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 44418693744096427209617609760416080344899229338437697312759500349682553088462132373957276674830797703988785017638586224770841732929042108391136585568576112829965589807104 rfl
  have hBridge18 : (rup q11EdgeS002G013082P01AtanPositive.hi) = N3.frac (1638144190201) 1099511627776 := root129_rup_cert (1638144190201 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G013082P01AtanValue.lo = N3.frac (1638144190199) (1099511627776) := rfl
  have hBridge20 : q11EdgeS002G013082P01AtanValue.hi = N3.frac (1638144190201) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1638144190199 : Int) * 1099511627776 = (1638144190199 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G013082P01AtanPositive.lo) = q11EdgeS002G013082P01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1638144190201 : Int) * 1099511627776 = (1638144190201 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G013082P01AtanPositive.hi) = q11EdgeS002G013082P01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G013082P01 : EV := ⟨⟨((-48173018985 : Rat) / 137438953472), ((-385384151877 : Rat) / 1099511627776)⟩, ⟨((1551454627905 : Rat) / 2199023255552), ((1551454627907 : Rat) / 2199023255552)⟩, ⟨((1638144190199 : Rat) / 1099511627776), ((1638144190201 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS002G013082P01AtU_exact : edge q11EdgeS002G013082P01U q11EdgeS002G013082Y = q11EdgeS002G013082P01 := by
  refine q11Edge082_exact q11EdgeS002G013082P01U q11EdgeS002G013082Y q11EdgeS002G013082P01LogArgument q11EdgeS002G013082P01AtanArgument q11EdgeS002G013082P01LogValue q11EdgeS002G013082P01AtanValue q11EdgeS002G013082P01
    q11EdgeS002G013082P01LogArgument_exact q11EdgeS002G013082P01AtanArgument_exact q11EdgeS002G013082P01LogValue_exact q11EdgeS002G013082P01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G013082P01U = N3.frac (79245691110762348287) (39264082995502002500) := rfl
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
  have hInt17 : 0 < (39264082995502002500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 39264082995502002499 rfl
  have hInt18 : (0 : Int) * 39264082995502002500 ≤ (79245691110762348287 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 79245691110762348287 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G013082P01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (15705633198200801 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15705633198200800 rfl
  have hInt22 : (0 : Int) * 15705633198200801 ≤ (2570410213750000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2570410213750000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G013082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G013082P01LogValue.lo = N3.frac (1551454627905) (1099511627776) := rfl
  have hBridge25 : q11EdgeS002G013082P01LogValue.hi = N3.frac (1551454627907) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1551454627905 : Int) * (2199023255552 : Int) = (1551454627905 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G013082P01LogValue.lo) = N3.frac (1551454627905) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1551454627907 : Int) * (2199023255552 : Int) = (1551454627907 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G013082P01LogValue.hi) = N3.frac (1551454627907) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G013082P01AtanValue.lo = N3.frac (1638144190199) (1099511627776) := rfl
  have hBridge37 : q11EdgeS002G013082P01AtanValue.hi = N3.frac (1638144190201) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1551454627905 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-647568627647 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G013082P01LogValue.lo) - (1 : Rat)) = N3.frac (-647568627647) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (39264082995502002500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (86342631615032737710085242880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (79245691110762348287 : Int) * (-647568627647 : Int) * (86342631615032737710085242880000 : Int) = (-51317023439534440952171631290689 : Int) * 39264082995502002500 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS002G013082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G013082P01LogValue.lo) - (1 : Rat))) = N3.frac (-51317023439534440952171631290689) (86342631615032737710085242880000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (15705633198200801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1079282895187909221376065536 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (2570410213750000 : Int) * (1638144190199 : Int) * (1079282895187909221376065536 : Int) = (263168909880170765314765625 : Int) * 15705633198200801 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS002G013082Y * q11EdgeS002G013082P01AtanValue.lo) = N3.frac (263168909880170765314765625) (1079282895187909221376065536) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (86342631615032737710085242880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1079282895187909221376065536 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (86342631615032737710085242880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-51317023439534440952171631290689 : Int) * 1079282895187909221376065536 + (263168909880170765314765625 : Int) * 86342631615032737710085242880000) * (86342631615032737710085242880000 : Int) = (-30263510649120779726990381290689 : Int) * 86342631615032737710085242880000 * 1079282895187909221376065536 := rfl
  have hBridge57 : ((q11EdgeS002G013082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G013082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS002G013082Y * q11EdgeS002G013082P01AtanValue.lo)) = N3.frac (-30263510649120779726990381290689) (86342631615032737710085242880000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1551454627907 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-647568627645 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G013082P01LogValue.hi) - (1 : Rat)) = N3.frac (-647568627645) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (39264082995502002500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (17268526323006547542017048576000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (79245691110762348287 : Int) * (-647568627645 : Int) * (17268526323006547542017048576000 : Int) = (-10263404687875189913990021318823 : Int) * 39264082995502002500 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS002G013082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G013082P01LogValue.hi) - (1 : Rat))) = N3.frac (-10263404687875189913990021318823) (17268526323006547542017048576000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (15705633198200801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (63487229128700542433886208 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (2570410213750000 : Int) * (1638144190201 : Int) * (63487229128700542433886208 : Int) = (15480524110617180387734375 : Int) * 15705633198200801 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS002G013082Y * q11EdgeS002G013082P01AtanValue.hi) = N3.frac (15480524110617180387734375) (63487229128700542433886208) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (17268526323006547542017048576000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (63487229128700542433886208 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (17268526323006547542017048576000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-10263404687875189913990021318823 : Int) * 63487229128700542433886208 + (15480524110617180387734375 : Int) * 17268526323006547542017048576000) * (17268526323006547542017048576000 : Int) = (-6052702129787316848526271318823 : Int) * 17268526323006547542017048576000 * 63487229128700542433886208 := rfl
  have hBridge77 : ((q11EdgeS002G013082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G013082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS002G013082Y * q11EdgeS002G013082P01AtanValue.hi)) = N3.frac (-6052702129787316848526271318823) (17268526323006547542017048576000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (86342631615032737710085242880000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-385384151880 : Int) * 86342631615032737710085242880000 ≤ (-30263510649120779726990381290689 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15567379986159635392250391822336 rfl
  have hInt80 : (-30263510649120779726990381290689 : Int) * 1099511627776 < ((-385384151880 : Int)+1) * 86342631615032737710085242880000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 70775251628873102317834851057663 rfl
  have hBridge81 : (rdn ((q11EdgeS002G013082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G013082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS002G013082Y * q11EdgeS002G013082P01AtanValue.lo))) = N3.frac (-385384151880) 1099511627776 := root129_rdn_cert (-385384151880 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (17268526323006547542017048576000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-385384151877 : Int)-1) * 17268526323006547542017048576000 < (-6052702129787316848526271318823 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9081438718534830419588627300351 rfl
  have hInt84 : (-6052702129787316848526271318823 : Int) * 1099511627776 ≤ (-385384151877 : Int) * 17268526323006547542017048576000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8187087604471717122428421275648 rfl
  have hBridge85 : (rup ((q11EdgeS002G013082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G013082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS002G013082Y * q11EdgeS002G013082P01AtanValue.hi))) = N3.frac (-385384151877) 1099511627776 := root129_rup_cert (-385384151877 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G013082P01.g.lo = N3.frac (-48173018985) (137438953472) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-385384151880 : Int) * 137438953472 = (-48173018985 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G013082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G013082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS002G013082Y * q11EdgeS002G013082P01AtanValue.lo))) = q11EdgeS002G013082P01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G013082P01.g.hi = N3.frac (-385384151877) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-385384151877 : Int) * 1099511627776 = (-385384151877 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G013082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G013082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS002G013082Y * q11EdgeS002G013082P01AtanValue.hi))) = q11EdgeS002G013082P01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G013082P01.l.lo = N3.frac (1551454627905) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1551454627905 : Int) * 2199023255552 = (1551454627905 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G013082P01LogValue.lo) = q11EdgeS002G013082P01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G013082P01.l.hi = N3.frac (1551454627907) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1551454627907 : Int) * 2199023255552 = (1551454627907 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G013082P01LogValue.hi) = q11EdgeS002G013082P01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G013082P01.a.lo = N3.frac (1638144190199) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1638144190199 : Int) * 1099511627776 = (1638144190199 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS002G013082P01AtanValue.lo = q11EdgeS002G013082P01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G013082P01.a.hi = N3.frac (1638144190201) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1638144190201 : Int) * 1099511627776 = (1638144190201 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS002G013082P01AtanValue.hi = q11EdgeS002G013082P01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G013082P01_exact : edge (q11EdgeS002G013082X - pinnedEdge 1) q11EdgeS002G013082Y = q11EdgeS002G013082P01 := by
  rw [q11EdgeS002G013082P01U_exact]
  exact q11EdgeS002G013082P01AtU_exact

end Li2Lean.P0.Q11Data
end
