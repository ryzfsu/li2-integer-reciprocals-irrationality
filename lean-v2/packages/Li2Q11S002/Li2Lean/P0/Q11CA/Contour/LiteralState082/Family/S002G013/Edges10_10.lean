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
def q11EdgeS002G013082F01U : Rat := ((305731693454657205949 : Rat) / 78528165991004005000)
def q11EdgeS002G013082F01LogArgument : Rat := ((93637043599326241842814620735351400990601 : Rat) / 6166672853910678022690587926040025000000)
def q11EdgeS002G013082F01AtanArgument : Rat := ((305731693454657205949 : Rat) / 12852051068750000000)
theorem q11EdgeS002G013082F01U_exact : q11EdgeS002G013082X + frequencyEdge 1 = q11EdgeS002G013082F01U := by
  have hBridge1 : q11EdgeS002G013082X = N3.frac (187939444468151198449) (78528165991004005000) := rfl
  have hBridge2 : frequencyEdge 1 = N3.frac (3) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (78528165991004005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (78528165991004005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((187939444468151198449 : Int) * 2 + (3 : Int) * 78528165991004005000) * (78528165991004005000 : Int) = (305731693454657205949 : Int) * 78528165991004005000 * 2 := rfl
  have hBridge7 : (q11EdgeS002G013082X + frequencyEdge 1) = N3.frac (305731693454657205949) (78528165991004005000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G013082F01U = N3.frac (305731693454657205949) (78528165991004005000) := rfl
  have hInt9 : (78528165991004005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (78528165991004005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (305731693454657205949 : Int) * 78528165991004005000 = (305731693454657205949 : Int) * 78528165991004005000 := rfl
  have hBridge12 : (q11EdgeS002G013082X + frequencyEdge 1) = q11EdgeS002G013082F01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G013082F01LogArgument_exact : q11EdgeS002G013082F01U ^ 2 + q11EdgeS002G013082Y ^ 2 = q11EdgeS002G013082F01LogArgument := by
  have hBridge1 : q11EdgeS002G013082F01U = N3.frac (305731693454657205949) (78528165991004005000) := rfl
  have hInt2 : (78528165991004005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (78528165991004005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6166672853910678022690587926040025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (305731693454657205949 : Int) * (305731693454657205949 : Int) * (6166672853910678022690587926040025000000 : Int) = (93471868382652483825588058235351400990601 : Int) * 78528165991004005000 * 78528165991004005000 := rfl
  have hBridge6 : (q11EdgeS002G013082F01U * q11EdgeS002G013082F01U) = N3.frac (93471868382652483825588058235351400990601) (6166672853910678022690587926040025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G013082F01U ^ 2) = (q11EdgeS002G013082F01U * q11EdgeS002G013082F01U) := pow_two q11EdgeS002G013082F01U
  have hBridge8 : (q11EdgeS002G013082F01U ^ 2) = N3.frac (93471868382652483825588058235351400990601) (6166672853910678022690587926040025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((93471868382652483825588058235351400990601 : Int) * 246666914156427120907623517041601 + (6607008666950320689062500000000 : Int) * 6166672853910678022690587926040025000000) * (6166672853910678022690587926040025000000 : Int) = (93637043599326241842814620735351400990601 : Int) * 6166672853910678022690587926040025000000 * 246666914156427120907623517041601 := rfl
  have hBridge21 : ((q11EdgeS002G013082F01U ^ 2) + (q11EdgeS002G013082Y ^ 2)) = N3.frac (93637043599326241842814620735351400990601) (6166672853910678022690587926040025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G013082F01LogArgument = N3.frac (93637043599326241842814620735351400990601) (6166672853910678022690587926040025000000) := rfl
  have hInt23 : (6166672853910678022690587926040025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6166672853910678022690587926040025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (93637043599326241842814620735351400990601 : Int) * 6166672853910678022690587926040025000000 = (93637043599326241842814620735351400990601 : Int) * 6166672853910678022690587926040025000000 := rfl
  have hBridge26 : ((q11EdgeS002G013082F01U ^ 2) + (q11EdgeS002G013082Y ^ 2)) = q11EdgeS002G013082F01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G013082F01AtanArgument_exact : q11EdgeS002G013082F01U / q11EdgeS002G013082Y = q11EdgeS002G013082F01AtanArgument := by
  have hBridge1 : q11EdgeS002G013082F01U = N3.frac (305731693454657205949) (78528165991004005000) := rfl
  have hBridge2 : q11EdgeS002G013082Y = N3.frac (2570410213750000) (15705633198200801) := rfl
  have hInt3 : (78528165991004005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (15705633198200801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (12852051068750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (2570410213750000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (305731693454657205949 : Int) * 15705633198200801 * (12852051068750000000 : Int) = (305731693454657205949 : Int) * 78528165991004005000 * (2570410213750000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G013082F01U / q11EdgeS002G013082Y) = N3.frac (305731693454657205949) (12852051068750000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G013082F01AtanArgument = N3.frac (305731693454657205949) (12852051068750000000) := rfl
  have hInt10 : (12852051068750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (12852051068750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (305731693454657205949 : Int) * 12852051068750000000 = (305731693454657205949 : Int) * 12852051068750000000 := rfl
  have hBridge13 : (q11EdgeS002G013082F01U / q11EdgeS002G013082Y) = q11EdgeS002G013082F01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G013082F01LogK : Int := 4
def q11EdgeS002G013082F01LogDown : Rat := ((1043461975637 : Rat) / 1099511627776)
def q11EdgeS002G013082F01LogUp : Rat := ((521730987819 : Rat) / 549755813888)
def q11EdgeS002G013082F01LogY : Rat := ((-56049652139 : Rat) / 2142973603413)
theorem q11EdgeS002G013082F01LogK_exact : logRed q11EdgeS002G013082F01LogArgument = q11EdgeS002G013082F01LogK := by
  have hBridge1 : q11EdgeS002G013082F01LogArgument = N3.frac (93637043599326241842814620735351400990601) (6166672853910678022690587926040025000000) := rfl
  have hInt2 : (6166672853910678022690587926040025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-2661649748994986776972723118960853630599 : Int) * 93637043599326241842814620735351400990601 + (40415475167411777693552871433521888583037 : Int) * 6166672853910678022690587926040025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G013082F01LogArgument.num = (93637043599326241842814620735351400990601 : Int) ∧ q11EdgeS002G013082F01LogArgument.den = (6166672853910678022690587926040025000000 : Nat) := N3.canonical hInt2 (-2661649748994986776972723118960853630599) (40415475167411777693552871433521888583037) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 136 ≤ 93637043599326241842814620735351400990601 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (93637043599326241842814620735351400990601 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 93637043599326241842814620735351400990601 = 136 := N3.log2 hInt5 hInt6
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
  have hInt21 : (93637043599326241842814620735351400990601 : Int) * 1 * (98666765662570848363049406816640400000000 : Int) = (93637043599326241842814620735351400990601 : Int) * 6166672853910678022690587926040025000000 * (16 : Int) := rfl
  have hBridge22 : (q11EdgeS002G013082F01LogArgument / pow2z (4 : Int)) = N3.frac (93637043599326241842814620735351400990601) (98666765662570848363049406816640400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (98666765662570848363049406816640400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 98666765662570848363049406816640399999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (93637043599326241842814620735351400990601 : Int) * 3 ≤ (4 : Int) * 98666765662570848363049406816640400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 113755931852304667923753765060507397028197 rfl
  have hBridge42 : (q11EdgeS002G013082F01LogArgument / pow2z (4 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (98666765662570848363049406816640400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 98666765662570848363049406816640399999999 rfl
  have hInt45 : (2 : Int) * 98666765662570848363049406816640400000000 ≤ (93637043599326241842814620735351400990601 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 83577599472837028802345048572773402971803 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G013082F01LogArgument / pow2z (4 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (136 : Int) - 132 = 4 := rfl
  have he : (Nat.log2 q11EdgeS002G013082F01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G013082F01LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 93637043599326241842814620735351400990601 : Int) - (Nat.log2 6166672853910678022690587926040025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G013082F01LogArgument (4) he hBridge42 hBridge46
theorem q11EdgeS002G013082F01LogDown_exact : rdn (q11EdgeS002G013082F01LogArgument / pow2z q11EdgeS002G013082F01LogK) = q11EdgeS002G013082F01LogDown := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G013082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS002G013082F01LogK]
  have hBridge8 : pow2z q11EdgeS002G013082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G013082F01LogArgument = N3.frac (93637043599326241842814620735351400990601) (6166672853910678022690587926040025000000) := rfl
  have hInt10 : (6166672853910678022690587926040025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (98666765662570848363049406816640400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (93637043599326241842814620735351400990601 : Int) * 1 * (98666765662570848363049406816640400000000 : Int) = (93637043599326241842814620735351400990601 : Int) * 6166672853910678022690587926040025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS002G013082F01LogArgument / pow2z q11EdgeS002G013082F01LogK) = N3.frac (93637043599326241842814620735351400990601) (98666765662570848363049406816640400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (98666765662570848363049406816640400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1043461975637 : Int) * 98666765662570848363049406816640400000000 ≤ (93637043599326241842814620735351400990601 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 48387368075064107405774219547869586533376 rfl
  have hInt18 : (93637043599326241842814620735351400990601 : Int) * 1099511627776 < ((1043461975637 : Int)+1) * 98666765662570848363049406816640400000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50279397587506740957275187268770813466623 rfl
  have hBridge19 : (rdn (q11EdgeS002G013082F01LogArgument / pow2z q11EdgeS002G013082F01LogK)) = N3.frac (1043461975637) 1099511627776 := root129_rdn_cert (1043461975637 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G013082F01LogDown = N3.frac (1043461975637) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1043461975637 : Int) * 1099511627776 = (1043461975637 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G013082F01LogArgument / pow2z q11EdgeS002G013082F01LogK)) = q11EdgeS002G013082F01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G013082F01LogUp_exact : rup (q11EdgeS002G013082F01LogArgument / pow2z q11EdgeS002G013082F01LogK) = q11EdgeS002G013082F01LogUp := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G013082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS002G013082F01LogK]
  have hBridge8 : pow2z q11EdgeS002G013082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G013082F01LogArgument = N3.frac (93637043599326241842814620735351400990601) (6166672853910678022690587926040025000000) := rfl
  have hInt10 : (6166672853910678022690587926040025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (98666765662570848363049406816640400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (93637043599326241842814620735351400990601 : Int) * 1 * (98666765662570848363049406816640400000000 : Int) = (93637043599326241842814620735351400990601 : Int) * 6166672853910678022690587926040025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS002G013082F01LogArgument / pow2z q11EdgeS002G013082F01LogK) = N3.frac (93637043599326241842814620735351400990601) (98666765662570848363049406816640400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (98666765662570848363049406816640400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1043461975638 : Int)-1) * 98666765662570848363049406816640400000000 < (93637043599326241842814620735351400990601 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 48387368075064107405774219547869586533375 rfl
  have hInt18 : (93637043599326241842814620735351400990601 : Int) * 1099511627776 ≤ (1043461975638 : Int) * 98666765662570848363049406816640400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 50279397587506740957275187268770813466624 rfl
  have hBridge19 : (rup (q11EdgeS002G013082F01LogArgument / pow2z q11EdgeS002G013082F01LogK)) = N3.frac (1043461975638) 1099511627776 := root129_rup_cert (1043461975638 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G013082F01LogUp = N3.frac (521730987819) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1043461975638 : Int) * 549755813888 = (521730987819 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G013082F01LogArgument / pow2z q11EdgeS002G013082F01LogK)) = q11EdgeS002G013082F01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G013082F01LogY_exact : logCoordinate q11EdgeS002G013082F01LogDown = q11EdgeS002G013082F01LogY := by
  have hBridge1 : q11EdgeS002G013082F01LogDown = N3.frac (1043461975637) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1043461975637 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-56049652139 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS002G013082F01LogDown - (1 : Rat)) = N3.frac (-56049652139) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1043461975637 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2142973603413 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS002G013082F01LogDown + (1 : Rat)) = N3.frac (2142973603413) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2142973603413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2142973603413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-56049652139 : Int) * 1099511627776 * (2142973603413 : Int) = (-56049652139 : Int) * 1099511627776 * (2142973603413 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G013082F01LogDown - (1 : Rat)) / (q11EdgeS002G013082F01LogDown + (1 : Rat))) = N3.frac (-56049652139) (2142973603413) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G013082F01LogDown = ((q11EdgeS002G013082F01LogDown - (1 : Rat)) / (q11EdgeS002G013082F01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G013082F01LogDown = N3.frac (-56049652139) (2142973603413) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G013082F01LogY = N3.frac (-56049652139) (2142973603413) := rfl
  have hInt23 : (2142973603413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2142973603413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-56049652139 : Int) * 2142973603413 = (-56049652139 : Int) * 2142973603413 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G013082F01LogDown = q11EdgeS002G013082F01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G013082F01LogH0 : Rat := ((786553026186095454587233434560556660958109155071972688482788775753242256499047882367978670155962597097028211517471150259119148 : Rat) / 786373636199111636315792973644218064280096647883633647717850858319492035952683471941227352339053515786244071197480597908931865)
def q11EdgeS002G013082F01LogH1 : Rat := ((57102136150948975778972126182908869199382810621096664199464199325929093325420470083872763591594346923 : Rat) / 171236089721841771796139358932260660183269874026322597267938712456425757244421544578869617975933551585)
def q11EdgeS002G013082F01LogH2 : Rat := ((7461118314220719182507803245359004465768398813329148170163466981238753839968 : Rat) / 37287361978399664484733464511685680279995452646452563523506064221969080543465)
def q11EdgeS002G013082F01LogH3 : Rat := ((232108536726776485288374609351389636711108108091655 : Rat) / 1623895249613214209940863759582135593993378494177597)
def q11EdgeS002G013082F01LogH4 : Rat := ((5615996509524222447023572 : Rat) / 50515694514173875857734259)
def q11EdgeS002G013082F01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G013082F01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G013082F01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G013082F01LogP1 : Rat := ((3141563504902907275321 : Rat) / 4592335864924897805248569)
def q11EdgeS002G013082F01LogP2 : Rat := ((9869421255337839104104308517395592095653041 : Rat) / 21089548696275509220011217656910851870043876547761)
def q11EdgeS002G013082F01LogP3 : Rat := ((31005413630282392774330403980245050129792897842397275657477901161 : Rat) / 96850290852986141518788219510871896831157019860915749411704062914205404009)
def q11EdgeS002G013082F01LogP4 : Rat := ((97405475915314327894748575697585189552420102662663987871456002812643558740048252547681 : Rat) / 444769064212576030639323010213664052424077594873565187708931720666040927907588427477583423314113121)
def q11EdgeS002G013082F01LogP5 : Rat := ((306005488313250600062473027004234794976257249779017358108757860262286883787109521473907632866117948347080601 : Rat) / 2042528925192497756664397334140826140987264020476970513552859372258420872604372654392798317763775365678556029084365189373849)
def q11EdgeS002G013082F01LogP6 : Rat := ((961335674384901186448554589063986278537781216281728489501317648739874626880636086965987335535449145472516887768663065073685147921 : Rat) / 9379978838308011071736716639533406704715547168109014113992982466311575317726047683129797177317772970082519377374950026575676983484289835258913272081)
theorem q11EdgeS002G013082F01LogH6_exact : hsum (q11EdgeS002G013082F01LogY ^ 2) 6 0 = q11EdgeS002G013082F01LogH6 := by
  have hBridge1 : q11EdgeS002G013082F01LogY = N3.frac (-56049652139) (2142973603413) := rfl
  have hInt2 : (2142973603413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2142973603413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4592335864924897805248569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-56049652139 : Int) * (-56049652139 : Int) * (4592335864924897805248569 : Int) = (3141563504902907275321 : Int) * 2142973603413 * 2142973603413 := rfl
  have hBridge6 : (q11EdgeS002G013082F01LogY * q11EdgeS002G013082F01LogY) = N3.frac (3141563504902907275321) (4592335864924897805248569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G013082F01LogY ^ 2) = (q11EdgeS002G013082F01LogY * q11EdgeS002G013082F01LogY) := pow_two q11EdgeS002G013082F01LogY
  have hBridge8 : (q11EdgeS002G013082F01LogY ^ 2) = N3.frac (3141563504902907275321) (4592335864924897805248569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G013082F01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G013082F01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G013082F01LogH5_exact : hsum (q11EdgeS002G013082F01LogY ^ 2) 5 1 = q11EdgeS002G013082F01LogH5 := by
  have hBridge1 : q11EdgeS002G013082F01LogY = N3.frac (-56049652139) (2142973603413) := rfl
  have hInt2 : (2142973603413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2142973603413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4592335864924897805248569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-56049652139 : Int) * (-56049652139 : Int) * (4592335864924897805248569 : Int) = (3141563504902907275321 : Int) * 2142973603413 * 2142973603413 := rfl
  have hBridge6 : (q11EdgeS002G013082F01LogY * q11EdgeS002G013082F01LogY) = N3.frac (3141563504902907275321) (4592335864924897805248569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G013082F01LogY ^ 2) = (q11EdgeS002G013082F01LogY * q11EdgeS002G013082F01LogY) := pow_two q11EdgeS002G013082F01LogY
  have hBridge8 : (q11EdgeS002G013082F01LogY ^ 2) = N3.frac (3141563504902907275321) (4592335864924897805248569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G013082F01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G013082F01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4592335864924897805248569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3141563504902907275321 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4592335864924897805248569 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G013082F01LogY ^ 2) * q11EdgeS002G013082F01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G013082F01LogY ^ 2) * q11EdgeS002G013082F01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G013082F01LogY ^ 2) * q11EdgeS002G013082F01LogH6)) = q11EdgeS002G013082F01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G013082F01LogY ^ 2) 5 0 q11EdgeS002G013082F01LogH6 q11EdgeS002G013082F01LogH5 q11EdgeS002G013082F01LogH6_exact hBridge32
theorem q11EdgeS002G013082F01LogH4_exact : hsum (q11EdgeS002G013082F01LogY ^ 2) 4 2 = q11EdgeS002G013082F01LogH4 := by
  have hBridge1 : q11EdgeS002G013082F01LogY = N3.frac (-56049652139) (2142973603413) := rfl
  have hInt2 : (2142973603413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2142973603413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4592335864924897805248569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-56049652139 : Int) * (-56049652139 : Int) * (4592335864924897805248569 : Int) = (3141563504902907275321 : Int) * 2142973603413 * 2142973603413 := rfl
  have hBridge6 : (q11EdgeS002G013082F01LogY * q11EdgeS002G013082F01LogY) = N3.frac (3141563504902907275321) (4592335864924897805248569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G013082F01LogY ^ 2) = (q11EdgeS002G013082F01LogY * q11EdgeS002G013082F01LogY) := pow_two q11EdgeS002G013082F01LogY
  have hBridge8 : (q11EdgeS002G013082F01LogY ^ 2) = N3.frac (3141563504902907275321) (4592335864924897805248569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G013082F01LogH4 = N3.frac (5615996509524222447023572) (50515694514173875857734259) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G013082F01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4592335864924897805248569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (50515694514173875857734259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3141563504902907275321 : Int) * (1 : Int) * (50515694514173875857734259 : Int) = (3141563504902907275321 : Int) * 4592335864924897805248569 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G013082F01LogY ^ 2) * q11EdgeS002G013082F01LogH5) = N3.frac (3141563504902907275321) (50515694514173875857734259) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (50515694514173875857734259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (50515694514173875857734259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 50515694514173875857734259 + (3141563504902907275321 : Int) * 9) * (50515694514173875857734259 : Int) = (5615996509524222447023572 : Int) * 9 * 50515694514173875857734259 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G013082F01LogY ^ 2) * q11EdgeS002G013082F01LogH5)) = N3.frac (5615996509524222447023572) (50515694514173875857734259) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (50515694514173875857734259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (50515694514173875857734259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5615996509524222447023572 : Int) * 50515694514173875857734259 = (5615996509524222447023572 : Int) * 50515694514173875857734259 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G013082F01LogY ^ 2) * q11EdgeS002G013082F01LogH5)) = q11EdgeS002G013082F01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G013082F01LogY ^ 2) 4 1 q11EdgeS002G013082F01LogH5 q11EdgeS002G013082F01LogH4 q11EdgeS002G013082F01LogH5_exact hBridge32
theorem q11EdgeS002G013082F01LogH3_exact : hsum (q11EdgeS002G013082F01LogY ^ 2) 3 3 = q11EdgeS002G013082F01LogH3 := by
  have hBridge1 : q11EdgeS002G013082F01LogY = N3.frac (-56049652139) (2142973603413) := rfl
  have hInt2 : (2142973603413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2142973603413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4592335864924897805248569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-56049652139 : Int) * (-56049652139 : Int) * (4592335864924897805248569 : Int) = (3141563504902907275321 : Int) * 2142973603413 * 2142973603413 := rfl
  have hBridge6 : (q11EdgeS002G013082F01LogY * q11EdgeS002G013082F01LogY) = N3.frac (3141563504902907275321) (4592335864924897805248569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G013082F01LogY ^ 2) = (q11EdgeS002G013082F01LogY * q11EdgeS002G013082F01LogY) := pow_two q11EdgeS002G013082F01LogY
  have hBridge8 : (q11EdgeS002G013082F01LogY ^ 2) = N3.frac (3141563504902907275321) (4592335864924897805248569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G013082F01LogH3 = N3.frac (232108536726776485288374609351389636711108108091655) (1623895249613214209940863759582135593993378494177597) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G013082F01LogH4 = N3.frac (5615996509524222447023572) (50515694514173875857734259) := rfl
  have hInt19 : (4592335864924897805248569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (50515694514173875857734259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (231985035659030601420123394226019370570482642025371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3141563504902907275321 : Int) * (5615996509524222447023572 : Int) * (231985035659030601420123394226019370570482642025371 : Int) = (17643009677983409750173589338609448660780866612 : Int) * 4592335864924897805248569 * 50515694514173875857734259 := rfl
  have hBridge23 : ((q11EdgeS002G013082F01LogY ^ 2) * q11EdgeS002G013082F01LogH4) = N3.frac (17643009677983409750173589338609448660780866612) (231985035659030601420123394226019370570482642025371) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (231985035659030601420123394226019370570482642025371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1623895249613214209940863759582135593993378494177597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 231985035659030601420123394226019370570482642025371 + (17643009677983409750173589338609448660780866612 : Int) * 7) * (1623895249613214209940863759582135593993378494177597 : Int) = (232108536726776485288374609351389636711108108091655 : Int) * 7 * 231985035659030601420123394226019370570482642025371 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G013082F01LogY ^ 2) * q11EdgeS002G013082F01LogH4)) = N3.frac (232108536726776485288374609351389636711108108091655) (1623895249613214209940863759582135593993378494177597) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1623895249613214209940863759582135593993378494177597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1623895249613214209940863759582135593993378494177597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (232108536726776485288374609351389636711108108091655 : Int) * 1623895249613214209940863759582135593993378494177597 = (232108536726776485288374609351389636711108108091655 : Int) * 1623895249613214209940863759582135593993378494177597 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G013082F01LogY ^ 2) * q11EdgeS002G013082F01LogH4)) = q11EdgeS002G013082F01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G013082F01LogY ^ 2) 3 2 q11EdgeS002G013082F01LogH4 q11EdgeS002G013082F01LogH3 q11EdgeS002G013082F01LogH4_exact hBridge32
theorem q11EdgeS002G013082F01LogH2_exact : hsum (q11EdgeS002G013082F01LogY ^ 2) 2 4 = q11EdgeS002G013082F01LogH2 := by
  have hBridge1 : q11EdgeS002G013082F01LogY = N3.frac (-56049652139) (2142973603413) := rfl
  have hInt2 : (2142973603413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2142973603413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4592335864924897805248569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-56049652139 : Int) * (-56049652139 : Int) * (4592335864924897805248569 : Int) = (3141563504902907275321 : Int) * 2142973603413 * 2142973603413 := rfl
  have hBridge6 : (q11EdgeS002G013082F01LogY * q11EdgeS002G013082F01LogY) = N3.frac (3141563504902907275321) (4592335864924897805248569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G013082F01LogY ^ 2) = (q11EdgeS002G013082F01LogY * q11EdgeS002G013082F01LogY) := pow_two q11EdgeS002G013082F01LogY
  have hBridge8 : (q11EdgeS002G013082F01LogY ^ 2) = N3.frac (3141563504902907275321) (4592335864924897805248569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G013082F01LogH2 = N3.frac (7461118314220719182507803245359004465768398813329148170163466981238753839968) (37287361978399664484733464511685680279995452646452563523506064221969080543465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G013082F01LogH3 = N3.frac (232108536726776485288374609351389636711108108091655) (1623895249613214209940863759582135593993378494177597) := rfl
  have hInt19 : (4592335864924897805248569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1623895249613214209940863759582135593993378494177597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (7457472395679932896946692902337136055999090529290512704701212844393816108693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3141563504902907275321 : Int) * (232108536726776485288374609351389636711108108091655 : Int) * (7457472395679932896946692902337136055999090529290512704701212844393816108693 : Int) = (729183708157257112222068604373681953861656807727093092450827368987546255 : Int) * 4592335864924897805248569 * 1623895249613214209940863759582135593993378494177597 := rfl
  have hBridge23 : ((q11EdgeS002G013082F01LogY ^ 2) * q11EdgeS002G013082F01LogH3) = N3.frac (729183708157257112222068604373681953861656807727093092450827368987546255) (7457472395679932896946692902337136055999090529290512704701212844393816108693) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7457472395679932896946692902337136055999090529290512704701212844393816108693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (37287361978399664484733464511685680279995452646452563523506064221969080543465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 7457472395679932896946692902337136055999090529290512704701212844393816108693 + (729183708157257112222068604373681953861656807727093092450827368987546255 : Int) * 5) * (37287361978399664484733464511685680279995452646452563523506064221969080543465 : Int) = (7461118314220719182507803245359004465768398813329148170163466981238753839968 : Int) * 5 * 7457472395679932896946692902337136055999090529290512704701212844393816108693 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G013082F01LogY ^ 2) * q11EdgeS002G013082F01LogH3)) = N3.frac (7461118314220719182507803245359004465768398813329148170163466981238753839968) (37287361978399664484733464511685680279995452646452563523506064221969080543465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (37287361978399664484733464511685680279995452646452563523506064221969080543465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (37287361978399664484733464511685680279995452646452563523506064221969080543465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (7461118314220719182507803245359004465768398813329148170163466981238753839968 : Int) * 37287361978399664484733464511685680279995452646452563523506064221969080543465 = (7461118314220719182507803245359004465768398813329148170163466981238753839968 : Int) * 37287361978399664484733464511685680279995452646452563523506064221969080543465 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G013082F01LogY ^ 2) * q11EdgeS002G013082F01LogH3)) = q11EdgeS002G013082F01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G013082F01LogY ^ 2) 2 3 q11EdgeS002G013082F01LogH3 q11EdgeS002G013082F01LogH2 q11EdgeS002G013082F01LogH3_exact hBridge32
theorem q11EdgeS002G013082F01LogH1_exact : hsum (q11EdgeS002G013082F01LogY ^ 2) 1 5 = q11EdgeS002G013082F01LogH1 := by
  have hBridge1 : q11EdgeS002G013082F01LogY = N3.frac (-56049652139) (2142973603413) := rfl
  have hInt2 : (2142973603413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2142973603413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4592335864924897805248569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-56049652139 : Int) * (-56049652139 : Int) * (4592335864924897805248569 : Int) = (3141563504902907275321 : Int) * 2142973603413 * 2142973603413 := rfl
  have hBridge6 : (q11EdgeS002G013082F01LogY * q11EdgeS002G013082F01LogY) = N3.frac (3141563504902907275321) (4592335864924897805248569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G013082F01LogY ^ 2) = (q11EdgeS002G013082F01LogY * q11EdgeS002G013082F01LogY) := pow_two q11EdgeS002G013082F01LogY
  have hBridge8 : (q11EdgeS002G013082F01LogY ^ 2) = N3.frac (3141563504902907275321) (4592335864924897805248569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G013082F01LogH1 = N3.frac (57102136150948975778972126182908869199382810621096664199464199325929093325420470083872763591594346923) (171236089721841771796139358932260660183269874026322597267938712456425757244421544578869617975933551585) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G013082F01LogH2 = N3.frac (7461118314220719182507803245359004465768398813329148170163466981238753839968) (37287361978399664484733464511685680279995452646452563523506064221969080543465) := rfl
  have hInt19 : (4592335864924897805248569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (37287361978399664484733464511685680279995452646452563523506064221969080543465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (171236089721841771796139358932260660183269874026322597267938712456425757244421544578869617975933551585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3141563504902907275321 : Int) * (7461118314220719182507803245359004465768398813329148170163466981238753839968 : Int) * (171236089721841771796139358932260660183269874026322597267938712456425757244421544578869617975933551585 : Int) = (23439577001718513592339872155315804959519278989131776817961840453840910613288557582890932949829728 : Int) * 4592335864924897805248569 * 37287361978399664484733464511685680279995452646452563523506064221969080543465 := rfl
  have hBridge23 : ((q11EdgeS002G013082F01LogY ^ 2) * q11EdgeS002G013082F01LogH2) = N3.frac (23439577001718513592339872155315804959519278989131776817961840453840910613288557582890932949829728) (171236089721841771796139358932260660183269874026322597267938712456425757244421544578869617975933551585) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (171236089721841771796139358932260660183269874026322597267938712456425757244421544578869617975933551585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (171236089721841771796139358932260660183269874026322597267938712456425757244421544578869617975933551585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 171236089721841771796139358932260660183269874026322597267938712456425757244421544578869617975933551585 + (23439577001718513592339872155315804959519278989131776817961840453840910613288557582890932949829728 : Int) * 3) * (171236089721841771796139358932260660183269874026322597267938712456425757244421544578869617975933551585 : Int) = (57102136150948975778972126182908869199382810621096664199464199325929093325420470083872763591594346923 : Int) * 3 * 171236089721841771796139358932260660183269874026322597267938712456425757244421544578869617975933551585 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G013082F01LogY ^ 2) * q11EdgeS002G013082F01LogH2)) = N3.frac (57102136150948975778972126182908869199382810621096664199464199325929093325420470083872763591594346923) (171236089721841771796139358932260660183269874026322597267938712456425757244421544578869617975933551585) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (171236089721841771796139358932260660183269874026322597267938712456425757244421544578869617975933551585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (171236089721841771796139358932260660183269874026322597267938712456425757244421544578869617975933551585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (57102136150948975778972126182908869199382810621096664199464199325929093325420470083872763591594346923 : Int) * 171236089721841771796139358932260660183269874026322597267938712456425757244421544578869617975933551585 = (57102136150948975778972126182908869199382810621096664199464199325929093325420470083872763591594346923 : Int) * 171236089721841771796139358932260660183269874026322597267938712456425757244421544578869617975933551585 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G013082F01LogY ^ 2) * q11EdgeS002G013082F01LogH2)) = q11EdgeS002G013082F01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G013082F01LogY ^ 2) 1 4 q11EdgeS002G013082F01LogH2 q11EdgeS002G013082F01LogH1 q11EdgeS002G013082F01LogH2_exact hBridge32
theorem q11EdgeS002G013082F01LogH0_exact : hsum (q11EdgeS002G013082F01LogY ^ 2) 0 6 = q11EdgeS002G013082F01LogH0 := by
  have hBridge1 : q11EdgeS002G013082F01LogY = N3.frac (-56049652139) (2142973603413) := rfl
  have hInt2 : (2142973603413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2142973603413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4592335864924897805248569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-56049652139 : Int) * (-56049652139 : Int) * (4592335864924897805248569 : Int) = (3141563504902907275321 : Int) * 2142973603413 * 2142973603413 := rfl
  have hBridge6 : (q11EdgeS002G013082F01LogY * q11EdgeS002G013082F01LogY) = N3.frac (3141563504902907275321) (4592335864924897805248569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G013082F01LogY ^ 2) = (q11EdgeS002G013082F01LogY * q11EdgeS002G013082F01LogY) := pow_two q11EdgeS002G013082F01LogY
  have hBridge8 : (q11EdgeS002G013082F01LogY ^ 2) = N3.frac (3141563504902907275321) (4592335864924897805248569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G013082F01LogH0 = N3.frac (786553026186095454587233434560556660958109155071972688482788775753242256499047882367978670155962597097028211517471150259119148) (786373636199111636315792973644218064280096647883633647717850858319492035952683471941227352339053515786244071197480597908931865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G013082F01LogH1 = N3.frac (57102136150948975778972126182908869199382810621096664199464199325929093325420470083872763591594346923) (171236089721841771796139358932260660183269874026322597267938712456425757244421544578869617975933551585) := rfl
  have hInt19 : (4592335864924897805248569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (171236089721841771796139358932260660183269874026322597267938712456425757244421544578869617975933551585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (786373636199111636315792973644218064280096647883633647717850858319492035952683471941227352339053515786244071197480597908931865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3141563504902907275321 : Int) * (57102136150948975778972126182908869199382810621096664199464199325929093325420470083872763591594346923 : Int) * (786373636199111636315792973644218064280096647883633647717850858319492035952683471941227352339053515786244071197480597908931865 : Int) = (179389986983818271440460916338596678012507188339040764937917433750220546364410426751317816909081310784140319990552350187283 : Int) * 4592335864924897805248569 * 171236089721841771796139358932260660183269874026322597267938712456425757244421544578869617975933551585 := rfl
  have hBridge23 : ((q11EdgeS002G013082F01LogY ^ 2) * q11EdgeS002G013082F01LogH1) = N3.frac (179389986983818271440460916338596678012507188339040764937917433750220546364410426751317816909081310784140319990552350187283) (786373636199111636315792973644218064280096647883633647717850858319492035952683471941227352339053515786244071197480597908931865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (786373636199111636315792973644218064280096647883633647717850858319492035952683471941227352339053515786244071197480597908931865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (786373636199111636315792973644218064280096647883633647717850858319492035952683471941227352339053515786244071197480597908931865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 786373636199111636315792973644218064280096647883633647717850858319492035952683471941227352339053515786244071197480597908931865 + (179389986983818271440460916338596678012507188339040764937917433750220546364410426751317816909081310784140319990552350187283 : Int) * 1) * (786373636199111636315792973644218064280096647883633647717850858319492035952683471941227352339053515786244071197480597908931865 : Int) = (786553026186095454587233434560556660958109155071972688482788775753242256499047882367978670155962597097028211517471150259119148 : Int) * 1 * 786373636199111636315792973644218064280096647883633647717850858319492035952683471941227352339053515786244071197480597908931865 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G013082F01LogY ^ 2) * q11EdgeS002G013082F01LogH1)) = N3.frac (786553026186095454587233434560556660958109155071972688482788775753242256499047882367978670155962597097028211517471150259119148) (786373636199111636315792973644218064280096647883633647717850858319492035952683471941227352339053515786244071197480597908931865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (786373636199111636315792973644218064280096647883633647717850858319492035952683471941227352339053515786244071197480597908931865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (786373636199111636315792973644218064280096647883633647717850858319492035952683471941227352339053515786244071197480597908931865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (786553026186095454587233434560556660958109155071972688482788775753242256499047882367978670155962597097028211517471150259119148 : Int) * 786373636199111636315792973644218064280096647883633647717850858319492035952683471941227352339053515786244071197480597908931865 = (786553026186095454587233434560556660958109155071972688482788775753242256499047882367978670155962597097028211517471150259119148 : Int) * 786373636199111636315792973644218064280096647883633647717850858319492035952683471941227352339053515786244071197480597908931865 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G013082F01LogY ^ 2) * q11EdgeS002G013082F01LogH1)) = q11EdgeS002G013082F01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G013082F01LogY ^ 2) 0 5 q11EdgeS002G013082F01LogH1 q11EdgeS002G013082F01LogH0 q11EdgeS002G013082F01LogH1_exact hBridge32
theorem q11EdgeS002G013082F01LogP0_exact : (q11EdgeS002G013082F01LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G013082F01LogP0 := by
  have hBridge1 : q11EdgeS002G013082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G013082F01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G013082F01LogP1_exact : (q11EdgeS002G013082F01LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G013082F01LogP1 := by
  have hBridge1 : q11EdgeS002G013082F01LogP1 = N3.frac (3141563504902907275321) (4592335864924897805248569) := rfl
  have hBridge2 : q11EdgeS002G013082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G013082F01LogY = N3.frac (-56049652139) (2142973603413) := rfl
  have hInt4 : (2142973603413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2142973603413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4592335864924897805248569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-56049652139 : Int) * (-56049652139 : Int) * (4592335864924897805248569 : Int) = (3141563504902907275321 : Int) * 2142973603413 * 2142973603413 := rfl
  have hBridge8 : (q11EdgeS002G013082F01LogY * q11EdgeS002G013082F01LogY) = N3.frac (3141563504902907275321) (4592335864924897805248569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G013082F01LogY ^ 2) = (q11EdgeS002G013082F01LogY * q11EdgeS002G013082F01LogY) := pow_two q11EdgeS002G013082F01LogY
  have hBridge10 : (q11EdgeS002G013082F01LogY ^ 2) = N3.frac (3141563504902907275321) (4592335864924897805248569) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4592335864924897805248569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4592335864924897805248569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (3141563504902907275321 : Int) * (4592335864924897805248569 : Int) = (3141563504902907275321 : Int) * 1 * 4592335864924897805248569 := rfl
  have hBridge15 : (q11EdgeS002G013082F01LogP0 * (q11EdgeS002G013082F01LogY ^ 2)) = N3.frac (3141563504902907275321) (4592335864924897805248569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4592335864924897805248569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4592335864924897805248569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3141563504902907275321 : Int) * 4592335864924897805248569 = (3141563504902907275321 : Int) * 4592335864924897805248569 := rfl
  have hBridge19 : (q11EdgeS002G013082F01LogP0 * (q11EdgeS002G013082F01LogY ^ 2)) = q11EdgeS002G013082F01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G013082F01LogY ^ 2) 0 q11EdgeS002G013082F01LogP0 q11EdgeS002G013082F01LogP1 q11EdgeS002G013082F01LogP0_exact hBridge19
theorem q11EdgeS002G013082F01LogP2_exact : (q11EdgeS002G013082F01LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G013082F01LogP2 := by
  have hBridge1 : q11EdgeS002G013082F01LogP2 = N3.frac (9869421255337839104104308517395592095653041) (21089548696275509220011217656910851870043876547761) := rfl
  have hBridge2 : q11EdgeS002G013082F01LogP1 = N3.frac (3141563504902907275321) (4592335864924897805248569) := rfl
  have hBridge3 : q11EdgeS002G013082F01LogY = N3.frac (-56049652139) (2142973603413) := rfl
  have hInt4 : (2142973603413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2142973603413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4592335864924897805248569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-56049652139 : Int) * (-56049652139 : Int) * (4592335864924897805248569 : Int) = (3141563504902907275321 : Int) * 2142973603413 * 2142973603413 := rfl
  have hBridge8 : (q11EdgeS002G013082F01LogY * q11EdgeS002G013082F01LogY) = N3.frac (3141563504902907275321) (4592335864924897805248569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G013082F01LogY ^ 2) = (q11EdgeS002G013082F01LogY * q11EdgeS002G013082F01LogY) := pow_two q11EdgeS002G013082F01LogY
  have hBridge10 : (q11EdgeS002G013082F01LogY ^ 2) = N3.frac (3141563504902907275321) (4592335864924897805248569) := hBridge9.trans hBridge8
  have hInt11 : (4592335864924897805248569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4592335864924897805248569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (21089548696275509220011217656910851870043876547761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3141563504902907275321 : Int) * (3141563504902907275321 : Int) * (21089548696275509220011217656910851870043876547761 : Int) = (9869421255337839104104308517395592095653041 : Int) * 4592335864924897805248569 * 4592335864924897805248569 := rfl
  have hBridge15 : (q11EdgeS002G013082F01LogP1 * (q11EdgeS002G013082F01LogY ^ 2)) = N3.frac (9869421255337839104104308517395592095653041) (21089548696275509220011217656910851870043876547761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (21089548696275509220011217656910851870043876547761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (21089548696275509220011217656910851870043876547761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (9869421255337839104104308517395592095653041 : Int) * 21089548696275509220011217656910851870043876547761 = (9869421255337839104104308517395592095653041 : Int) * 21089548696275509220011217656910851870043876547761 := rfl
  have hBridge19 : (q11EdgeS002G013082F01LogP1 * (q11EdgeS002G013082F01LogY ^ 2)) = q11EdgeS002G013082F01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G013082F01LogY ^ 2) 1 q11EdgeS002G013082F01LogP1 q11EdgeS002G013082F01LogP2 q11EdgeS002G013082F01LogP1_exact hBridge19
theorem q11EdgeS002G013082F01LogP3_exact : (q11EdgeS002G013082F01LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G013082F01LogP3 := by
  have hBridge1 : q11EdgeS002G013082F01LogP3 = N3.frac (31005413630282392774330403980245050129792897842397275657477901161) (96850290852986141518788219510871896831157019860915749411704062914205404009) := rfl
  have hBridge2 : q11EdgeS002G013082F01LogP2 = N3.frac (9869421255337839104104308517395592095653041) (21089548696275509220011217656910851870043876547761) := rfl
  have hBridge3 : q11EdgeS002G013082F01LogY = N3.frac (-56049652139) (2142973603413) := rfl
  have hInt4 : (2142973603413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2142973603413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4592335864924897805248569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-56049652139 : Int) * (-56049652139 : Int) * (4592335864924897805248569 : Int) = (3141563504902907275321 : Int) * 2142973603413 * 2142973603413 := rfl
  have hBridge8 : (q11EdgeS002G013082F01LogY * q11EdgeS002G013082F01LogY) = N3.frac (3141563504902907275321) (4592335864924897805248569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G013082F01LogY ^ 2) = (q11EdgeS002G013082F01LogY * q11EdgeS002G013082F01LogY) := pow_two q11EdgeS002G013082F01LogY
  have hBridge10 : (q11EdgeS002G013082F01LogY ^ 2) = N3.frac (3141563504902907275321) (4592335864924897805248569) := hBridge9.trans hBridge8
  have hInt11 : (21089548696275509220011217656910851870043876547761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4592335864924897805248569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (96850290852986141518788219510871896831157019860915749411704062914205404009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9869421255337839104104308517395592095653041 : Int) * (3141563504902907275321 : Int) * (96850290852986141518788219510871896831157019860915749411704062914205404009 : Int) = (31005413630282392774330403980245050129792897842397275657477901161 : Int) * 21089548696275509220011217656910851870043876547761 * 4592335864924897805248569 := rfl
  have hBridge15 : (q11EdgeS002G013082F01LogP2 * (q11EdgeS002G013082F01LogY ^ 2)) = N3.frac (31005413630282392774330403980245050129792897842397275657477901161) (96850290852986141518788219510871896831157019860915749411704062914205404009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (96850290852986141518788219510871896831157019860915749411704062914205404009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (96850290852986141518788219510871896831157019860915749411704062914205404009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (31005413630282392774330403980245050129792897842397275657477901161 : Int) * 96850290852986141518788219510871896831157019860915749411704062914205404009 = (31005413630282392774330403980245050129792897842397275657477901161 : Int) * 96850290852986141518788219510871896831157019860915749411704062914205404009 := rfl
  have hBridge19 : (q11EdgeS002G013082F01LogP2 * (q11EdgeS002G013082F01LogY ^ 2)) = q11EdgeS002G013082F01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G013082F01LogY ^ 2) 2 q11EdgeS002G013082F01LogP2 q11EdgeS002G013082F01LogP3 q11EdgeS002G013082F01LogP2_exact hBridge19
theorem q11EdgeS002G013082F01LogP4_exact : (q11EdgeS002G013082F01LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G013082F01LogP4 := by
  have hBridge1 : q11EdgeS002G013082F01LogP4 = N3.frac (97405475915314327894748575697585189552420102662663987871456002812643558740048252547681) (444769064212576030639323010213664052424077594873565187708931720666040927907588427477583423314113121) := rfl
  have hBridge2 : q11EdgeS002G013082F01LogP3 = N3.frac (31005413630282392774330403980245050129792897842397275657477901161) (96850290852986141518788219510871896831157019860915749411704062914205404009) := rfl
  have hBridge3 : q11EdgeS002G013082F01LogY = N3.frac (-56049652139) (2142973603413) := rfl
  have hInt4 : (2142973603413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2142973603413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4592335864924897805248569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-56049652139 : Int) * (-56049652139 : Int) * (4592335864924897805248569 : Int) = (3141563504902907275321 : Int) * 2142973603413 * 2142973603413 := rfl
  have hBridge8 : (q11EdgeS002G013082F01LogY * q11EdgeS002G013082F01LogY) = N3.frac (3141563504902907275321) (4592335864924897805248569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G013082F01LogY ^ 2) = (q11EdgeS002G013082F01LogY * q11EdgeS002G013082F01LogY) := pow_two q11EdgeS002G013082F01LogY
  have hBridge10 : (q11EdgeS002G013082F01LogY ^ 2) = N3.frac (3141563504902907275321) (4592335864924897805248569) := hBridge9.trans hBridge8
  have hInt11 : (96850290852986141518788219510871896831157019860915749411704062914205404009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4592335864924897805248569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (444769064212576030639323010213664052424077594873565187708931720666040927907588427477583423314113121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (31005413630282392774330403980245050129792897842397275657477901161 : Int) * (3141563504902907275321 : Int) * (444769064212576030639323010213664052424077594873565187708931720666040927907588427477583423314113121 : Int) = (97405475915314327894748575697585189552420102662663987871456002812643558740048252547681 : Int) * 96850290852986141518788219510871896831157019860915749411704062914205404009 * 4592335864924897805248569 := rfl
  have hBridge15 : (q11EdgeS002G013082F01LogP3 * (q11EdgeS002G013082F01LogY ^ 2)) = N3.frac (97405475915314327894748575697585189552420102662663987871456002812643558740048252547681) (444769064212576030639323010213664052424077594873565187708931720666040927907588427477583423314113121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (444769064212576030639323010213664052424077594873565187708931720666040927907588427477583423314113121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (444769064212576030639323010213664052424077594873565187708931720666040927907588427477583423314113121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (97405475915314327894748575697585189552420102662663987871456002812643558740048252547681 : Int) * 444769064212576030639323010213664052424077594873565187708931720666040927907588427477583423314113121 = (97405475915314327894748575697585189552420102662663987871456002812643558740048252547681 : Int) * 444769064212576030639323010213664052424077594873565187708931720666040927907588427477583423314113121 := rfl
  have hBridge19 : (q11EdgeS002G013082F01LogP3 * (q11EdgeS002G013082F01LogY ^ 2)) = q11EdgeS002G013082F01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G013082F01LogY ^ 2) 3 q11EdgeS002G013082F01LogP3 q11EdgeS002G013082F01LogP4 q11EdgeS002G013082F01LogP3_exact hBridge19
theorem q11EdgeS002G013082F01LogP5_exact : (q11EdgeS002G013082F01LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G013082F01LogP5 := by
  have hBridge1 : q11EdgeS002G013082F01LogP5 = N3.frac (306005488313250600062473027004234794976257249779017358108757860262286883787109521473907632866117948347080601) (2042528925192497756664397334140826140987264020476970513552859372258420872604372654392798317763775365678556029084365189373849) := rfl
  have hBridge2 : q11EdgeS002G013082F01LogP4 = N3.frac (97405475915314327894748575697585189552420102662663987871456002812643558740048252547681) (444769064212576030639323010213664052424077594873565187708931720666040927907588427477583423314113121) := rfl
  have hBridge3 : q11EdgeS002G013082F01LogY = N3.frac (-56049652139) (2142973603413) := rfl
  have hInt4 : (2142973603413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2142973603413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4592335864924897805248569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-56049652139 : Int) * (-56049652139 : Int) * (4592335864924897805248569 : Int) = (3141563504902907275321 : Int) * 2142973603413 * 2142973603413 := rfl
  have hBridge8 : (q11EdgeS002G013082F01LogY * q11EdgeS002G013082F01LogY) = N3.frac (3141563504902907275321) (4592335864924897805248569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G013082F01LogY ^ 2) = (q11EdgeS002G013082F01LogY * q11EdgeS002G013082F01LogY) := pow_two q11EdgeS002G013082F01LogY
  have hBridge10 : (q11EdgeS002G013082F01LogY ^ 2) = N3.frac (3141563504902907275321) (4592335864924897805248569) := hBridge9.trans hBridge8
  have hInt11 : (444769064212576030639323010213664052424077594873565187708931720666040927907588427477583423314113121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4592335864924897805248569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2042528925192497756664397334140826140987264020476970513552859372258420872604372654392798317763775365678556029084365189373849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (97405475915314327894748575697585189552420102662663987871456002812643558740048252547681 : Int) * (3141563504902907275321 : Int) * (2042528925192497756664397334140826140987264020476970513552859372258420872604372654392798317763775365678556029084365189373849 : Int) = (306005488313250600062473027004234794976257249779017358108757860262286883787109521473907632866117948347080601 : Int) * 444769064212576030639323010213664052424077594873565187708931720666040927907588427477583423314113121 * 4592335864924897805248569 := rfl
  have hBridge15 : (q11EdgeS002G013082F01LogP4 * (q11EdgeS002G013082F01LogY ^ 2)) = N3.frac (306005488313250600062473027004234794976257249779017358108757860262286883787109521473907632866117948347080601) (2042528925192497756664397334140826140987264020476970513552859372258420872604372654392798317763775365678556029084365189373849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2042528925192497756664397334140826140987264020476970513552859372258420872604372654392798317763775365678556029084365189373849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2042528925192497756664397334140826140987264020476970513552859372258420872604372654392798317763775365678556029084365189373849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (306005488313250600062473027004234794976257249779017358108757860262286883787109521473907632866117948347080601 : Int) * 2042528925192497756664397334140826140987264020476970513552859372258420872604372654392798317763775365678556029084365189373849 = (306005488313250600062473027004234794976257249779017358108757860262286883787109521473907632866117948347080601 : Int) * 2042528925192497756664397334140826140987264020476970513552859372258420872604372654392798317763775365678556029084365189373849 := rfl
  have hBridge19 : (q11EdgeS002G013082F01LogP4 * (q11EdgeS002G013082F01LogY ^ 2)) = q11EdgeS002G013082F01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G013082F01LogY ^ 2) 4 q11EdgeS002G013082F01LogP4 q11EdgeS002G013082F01LogP5 q11EdgeS002G013082F01LogP4_exact hBridge19
theorem q11EdgeS002G013082F01LogP6_exact : (q11EdgeS002G013082F01LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G013082F01LogP6 := by
  have hBridge1 : q11EdgeS002G013082F01LogP6 = N3.frac (961335674384901186448554589063986278537781216281728489501317648739874626880636086965987335535449145472516887768663065073685147921) (9379978838308011071736716639533406704715547168109014113992982466311575317726047683129797177317772970082519377374950026575676983484289835258913272081) := rfl
  have hBridge2 : q11EdgeS002G013082F01LogP5 = N3.frac (306005488313250600062473027004234794976257249779017358108757860262286883787109521473907632866117948347080601) (2042528925192497756664397334140826140987264020476970513552859372258420872604372654392798317763775365678556029084365189373849) := rfl
  have hBridge3 : q11EdgeS002G013082F01LogY = N3.frac (-56049652139) (2142973603413) := rfl
  have hInt4 : (2142973603413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2142973603413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4592335864924897805248569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-56049652139 : Int) * (-56049652139 : Int) * (4592335864924897805248569 : Int) = (3141563504902907275321 : Int) * 2142973603413 * 2142973603413 := rfl
  have hBridge8 : (q11EdgeS002G013082F01LogY * q11EdgeS002G013082F01LogY) = N3.frac (3141563504902907275321) (4592335864924897805248569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G013082F01LogY ^ 2) = (q11EdgeS002G013082F01LogY * q11EdgeS002G013082F01LogY) := pow_two q11EdgeS002G013082F01LogY
  have hBridge10 : (q11EdgeS002G013082F01LogY ^ 2) = N3.frac (3141563504902907275321) (4592335864924897805248569) := hBridge9.trans hBridge8
  have hInt11 : (2042528925192497756664397334140826140987264020476970513552859372258420872604372654392798317763775365678556029084365189373849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4592335864924897805248569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (9379978838308011071736716639533406704715547168109014113992982466311575317726047683129797177317772970082519377374950026575676983484289835258913272081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (306005488313250600062473027004234794976257249779017358108757860262286883787109521473907632866117948347080601 : Int) * (3141563504902907275321 : Int) * (9379978838308011071736716639533406704715547168109014113992982466311575317726047683129797177317772970082519377374950026575676983484289835258913272081 : Int) = (961335674384901186448554589063986278537781216281728489501317648739874626880636086965987335535449145472516887768663065073685147921 : Int) * 2042528925192497756664397334140826140987264020476970513552859372258420872604372654392798317763775365678556029084365189373849 * 4592335864924897805248569 := rfl
  have hBridge15 : (q11EdgeS002G013082F01LogP5 * (q11EdgeS002G013082F01LogY ^ 2)) = N3.frac (961335674384901186448554589063986278537781216281728489501317648739874626880636086965987335535449145472516887768663065073685147921) (9379978838308011071736716639533406704715547168109014113992982466311575317726047683129797177317772970082519377374950026575676983484289835258913272081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (9379978838308011071736716639533406704715547168109014113992982466311575317726047683129797177317772970082519377374950026575676983484289835258913272081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (9379978838308011071736716639533406704715547168109014113992982466311575317726047683129797177317772970082519377374950026575676983484289835258913272081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (961335674384901186448554589063986278537781216281728489501317648739874626880636086965987335535449145472516887768663065073685147921 : Int) * 9379978838308011071736716639533406704715547168109014113992982466311575317726047683129797177317772970082519377374950026575676983484289835258913272081 = (961335674384901186448554589063986278537781216281728489501317648739874626880636086965987335535449145472516887768663065073685147921 : Int) * 9379978838308011071736716639533406704715547168109014113992982466311575317726047683129797177317772970082519377374950026575676983484289835258913272081 := rfl
  have hBridge19 : (q11EdgeS002G013082F01LogP5 * (q11EdgeS002G013082F01LogY ^ 2)) = q11EdgeS002G013082F01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G013082F01LogY ^ 2) 5 q11EdgeS002G013082F01LogP5 q11EdgeS002G013082F01LogP6 q11EdgeS002G013082F01LogP5_exact hBridge19
def q11EdgeS002G013082F01LogPositive : QI := ⟨((373870597883 : Rat) / 137438953472), ((1495482391533 : Rat) / 549755813888)⟩
theorem q11EdgeS002G013082F01LogPositive_exact : logPos q11EdgeS002G013082F01LogArgument q11EdgeS002G013082F01LogK = q11EdgeS002G013082F01LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G013082F01LogArgument q11EdgeS002G013082F01LogK q11EdgeS002G013082F01LogDown q11EdgeS002G013082F01LogUp q11EdgeS002G013082F01LogY q11EdgeS002G013082F01LogH0 q11EdgeS002G013082F01LogP6 q11EdgeS002G013082F01LogPositive
    q11EdgeS002G013082F01LogDown_exact q11EdgeS002G013082F01LogUp_exact q11EdgeS002G013082F01LogY_exact q11EdgeS002G013082F01LogH0_exact q11EdgeS002G013082F01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G013082F01LogDown = N3.frac (1043461975637) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G013082F01LogUp = N3.frac (521730987819) (549755813888) := rfl
  have hBridge6 : q11EdgeS002G013082F01LogY = N3.frac (-56049652139) (2142973603413) := rfl
  have hBridge7 : q11EdgeS002G013082F01LogH0 = N3.frac (786553026186095454587233434560556660958109155071972688482788775753242256499047882367978670155962597097028211517471150259119148) (786373636199111636315792973644218064280096647883633647717850858319492035952683471941227352339053515786244071197480597908931865) := rfl
  have hBridge8 : q11EdgeS002G013082F01LogP6 = N3.frac (961335674384901186448554589063986278537781216281728489501317648739874626880636086965987335535449145472516887768663065073685147921) (9379978838308011071736716639533406704715547168109014113992982466311575317726047683129797177317772970082519377374950026575676983484289835258913272081) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1043461975637 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1043461975636 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G013082F01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2142973603413 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2142973603412 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-56049652139 : Int) * 1 < (0 : Int) * 2142973603413 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 56049652138 rfl
  have hBridge16 : q11EdgeS002G013082F01LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G013082F01LogY) = N3.frac (56049652139) (2142973603413) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-56049652139) (2142973603413))
  have hInt18 : (2142973603413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (786373636199111636315792973644218064280096647883633647717850858319492035952683471941227352339053515786244071197480597908931865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1685177944794593800425113620330856523443066375251092638357896277777036777901277848232899657395898886850293937111172322828057471556948455245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-56049652139 : Int) * (786553026186095454587233434560556660958109155071972688482788775753242256499047882367978670155962597097028211517471150259119148 : Int) * (1685177944794593800425113620330856523443066375251092638357896277777036777901277848232899657395898886850293937111172322828057471556948455245 : Int) = (-44086023506608408108263505837509421176901380592975276697968922569582906178167045791429796054813524443983442486223571292991827957954057572 : Int) * 2142973603413 * 786373636199111636315792973644218064280096647883633647717850858319492035952683471941227352339053515786244071197480597908931865 := rfl
  have hBridge22 : (q11EdgeS002G013082F01LogY * q11EdgeS002G013082F01LogH0) = N3.frac (-44086023506608408108263505837509421176901380592975276697968922569582906178167045791429796054813524443983442486223571292991827957954057572) (1685177944794593800425113620330856523443066375251092638357896277777036777901277848232899657395898886850293937111172322828057471556948455245) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1685177944794593800425113620330856523443066375251092638357896277777036777901277848232899657395898886850293937111172322828057471556948455245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1685177944794593800425113620330856523443066375251092638357896277777036777901277848232899657395898886850293937111172322828057471556948455245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-44086023506608408108263505837509421176901380592975276697968922569582906178167045791429796054813524443983442486223571292991827957954057572 : Int) * (1685177944794593800425113620330856523443066375251092638357896277777036777901277848232899657395898886850293937111172322828057471556948455245 : Int) = (-88172047013216816216527011675018842353802761185950553395937845139165812356334091582859592109627048887966884972447142585983655915908115144 : Int) * 1 * 1685177944794593800425113620330856523443066375251092638357896277777036777901277848232899657395898886850293937111172322828057471556948455245 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G013082F01LogY * q11EdgeS002G013082F01LogH0)) = N3.frac (-88172047013216816216527011675018842353802761185950553395937845139165812356334091582859592109627048887966884972447142585983655915908115144) (1685177944794593800425113620330856523443066375251092638357896277777036777901277848232899657395898886850293937111172322828057471556948455245) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2142973603413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (9379978838308011071736716639533406704715547168109014113992982466311575317726047683129797177317772970082519377374950026575676983484289835258913272081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (20101047051066604170384731697038220776995930174006541653070417181626644437819938776687321466868504051865987994094593843251678618437254676340081514497871059212453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (56049652139 : Int) * (961335674384901186448554589063986278537781216281728489501317648739874626880636086965987335535449145472516887768663065073685147921 : Int) * (20101047051066604170384731697038220776995930174006541653070417181626644437819938776687321466868504051865987994094593843251678618437254676340081514497871059212453 : Int) = (53882530138084684294329865536388524524711798741479204858194767794011364535132071349493742081441397906859378344236468702477572943782809053019 : Int) * 2142973603413 * 9379978838308011071736716639533406704715547168109014113992982466311575317726047683129797177317772970082519377374950026575676983484289835258913272081 := rfl
  have hBridge32 : ((-q11EdgeS002G013082F01LogY) * q11EdgeS002G013082F01LogP6) = N3.frac (53882530138084684294329865536388524524711798741479204858194767794011364535132071349493742081441397906859378344236468702477572943782809053019) (20101047051066604170384731697038220776995930174006541653070417181626644437819938776687321466868504051865987994094593843251678618437254676340081514497871059212453) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2142973603413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2142973603413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4592335864924897805248569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-56049652139 : Int) * (-56049652139 : Int) * (4592335864924897805248569 : Int) = (3141563504902907275321 : Int) * 2142973603413 * 2142973603413 := rfl
  have hBridge37 : (q11EdgeS002G013082F01LogY * q11EdgeS002G013082F01LogY) = N3.frac (3141563504902907275321) (4592335864924897805248569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G013082F01LogY ^ 2) = (q11EdgeS002G013082F01LogY * q11EdgeS002G013082F01LogY) := pow_two q11EdgeS002G013082F01LogY
  have hBridge39 : (q11EdgeS002G013082F01LogY ^ 2) = N3.frac (3141563504902907275321) (4592335864924897805248569) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4592335864924897805248569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4592335864924897805248569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4592335864924897805248569 - (3141563504902907275321 : Int) * 1) * (4592335864924897805248569 : Int) = (4589194301419994897973248 : Int) * 1 * 4592335864924897805248569 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G013082F01LogY ^ 2)) = N3.frac (4589194301419994897973248) (4592335864924897805248569) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (20101047051066604170384731697038220776995930174006541653070417181626644437819938776687321466868504051865987994094593843251678618437254676340081514497871059212453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4592335864924897805248569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (20087296158779243177952301240212149272971140985745599941144870290099866062935435918913689829823202231589381151511148269395999278832759571650674890695558064766976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4589194301419994897973248 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (53882530138084684294329865536388524524711798741479204858194767794011364535132071349493742081441397906859378344236468702477572943782809053019 : Int) * 4592335864924897805248569 * (20087296158779243177952301240212149272971140985745599941144870290099866062935435918913689829823202231589381151511148269395999278832759571650674890695558064766976 : Int) = (53882530138084684294329865536388524524711798741479204858194767794011364535132071349493742081441397906859378344236468702477572943782809053019 : Int) * 20101047051066604170384731697038220776995930174006541653070417181626644437819938776687321466868504051865987994094593843251678618437254676340081514497871059212453 * (4589194301419994897973248 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G013082F01LogY) * q11EdgeS002G013082F01LogP6) / ((1 : Rat) - (q11EdgeS002G013082F01LogY ^ 2))) = N3.frac (53882530138084684294329865536388524524711798741479204858194767794011364535132071349493742081441397906859378344236468702477572943782809053019) (20087296158779243177952301240212149272971140985745599941144870290099866062935435918913689829823202231589381151511148269395999278832759571650674890695558064766976) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (20087296158779243177952301240212149272971140985745599941144870290099866062935435918913689829823202231589381151511148269395999278832759571650674890695558064766976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (10043648079389621588976150620106074636485570492872799970572435145049933031467717959456844914911601115794690575755574134697999639416379785825337445347779032383488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (53882530138084684294329865536388524524711798741479204858194767794011364535132071349493742081441397906859378344236468702477572943782809053019 : Int) * (10043648079389621588976150620106074636485570492872799970572435145049933031467717959456844914911601115794690575755574134697999639416379785825337445347779032383488 : Int) = (53882530138084684294329865536388524524711798741479204858194767794011364535132071349493742081441397906859378344236468702477572943782809053019 : Int) * 1 * 20087296158779243177952301240212149272971140985745599941144870290099866062935435918913689829823202231589381151511148269395999278832759571650674890695558064766976 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G013082F01LogY) * q11EdgeS002G013082F01LogP6) / ((1 : Rat) - (q11EdgeS002G013082F01LogY ^ 2)))) = N3.frac (53882530138084684294329865536388524524711798741479204858194767794011364535132071349493742081441397906859378344236468702477572943782809053019) (10043648079389621588976150620106074636485570492872799970572435145049933031467717959456844914911601115794690575755574134697999639416379785825337445347779032383488) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge61 : (q11EdgeS002G013082F01LogK : Rat) = (4 : Rat) := by simp only [q11EdgeS002G013082F01LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS002G013082F01LogK : Rat) = N3.frac (4) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (4 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G013082F01LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((521730987819 : Int) * 1099511627776 - (1043461975637 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS002G013082F01LogUp - q11EdgeS002G013082F01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1043461975637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1043461975637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (1043461975637 : Int) = (1 : Int) * 1099511627776 * (1043461975637 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G013082F01LogUp - q11EdgeS002G013082F01LogDown) / q11EdgeS002G013082F01LogDown) = N3.frac (1) (1043461975637) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (1685177944794593800425113620330856523443066375251092638357896277777036777901277848232899657395898886850293937111172322828057471556948455245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (10043648079389621588976150620106074636485570492872799970572435145049933031467717959456844914911601115794690575755574134697999639416379785825337445347779032383488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (3866804510565004311755817988740838735046944639756027988670387530844224217115071414390885292240966429580955871665896041858729861175306217542754916458894927467642880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-88172047013216816216527011675018842353802761185950553395937845139165812356334091582859592109627048887966884972447142585983655915908115144 : Int) * 10043648079389621588976150620106074636485570492872799970572435145049933031467717959456844914911601115794690575755574134697999639416379785825337445347779032383488 - (53882530138084684294329865536388524524711798741479204858194767794011364535132071349493742081441397906859378344236468702477572943782809053019 : Int) * 1685177944794593800425113620330856523443066375251092638357896277777036777901277848232899657395898886850293937111172322828057471556948455245) * (3866804510565004311755817988740838735046944639756027988670387530844224217115071414390885292240966429580955871665896041858729861175306217542754916458894927467642880 : Int) = (-202319327848795247294574057487464787109796435500890405661112485366571602689824688738991386360422919124797977401306383818571048943750646998506508072463462193246171 : Int) * 1685177944794593800425113620330856523443066375251092638357896277777036777901277848232899657395898886850293937111172322828057471556948455245 * 10043648079389621588976150620106074636485570492872799970572435145049933031467717959456844914911601115794690575755574134697999639416379785825337445347779032383488 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G013082F01LogY * q11EdgeS002G013082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS002G013082F01LogY) * q11EdgeS002G013082F01LogP6) / ((1 : Rat) - (q11EdgeS002G013082F01LogY ^ 2))))) = N3.frac (-202319327848795247294574057487464787109796435500890405661112485366571602689824688738991386360422919124797977401306383818571048943750646998506508072463462193246171) (3866804510565004311755817988740838735046944639756027988670387530844224217115071414390885292240966429580955871665896041858729861175306217542754916458894927467642880) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (4 : Int) * (693147180559945309417 : Int) * (250000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G013082F01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (3866804510565004311755817988740838735046944639756027988670387530844224217115071414390885292240966429580955871665896041858729861175306217542754916458894927467642880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (368767214828968459296781348108371613983816589332201765887297394833013936721331731261337784980866091688247286955442051111100183599024411920810214658631794688000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-202319327848795247294574057487464787109796435500890405661112485366571602689824688738991386360422919124797977401306383818571048943750646998506508072463462193246171 : Int) * 250000000000000000000 + (693147180559945309417 : Int) * 3866804510565004311755817988740838735046944639756027988670387530844224217115071414390885292240966429580955871665896041858729861175306217542754916458894927467642880) * (368767214828968459296781348108371613983816589332201765887297394833013936721331731261337784980866091688247286955442051111100183599024411920810214658631794688000000000000000000000 : Int) = (1003145146298375389740415633375232146267139932063195947746784834547861652790996961471072754537716721689579416860255899369613991479743730352411181647569486414094378239379678610709 : Int) * 3866804510565004311755817988740838735046944639756027988670387530844224217115071414390885292240966429580955871665896041858729861175306217542754916458894927467642880 * 250000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G013082F01LogY * q11EdgeS002G013082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS002G013082F01LogY) * q11EdgeS002G013082F01LogP6) / ((1 : Rat) - (q11EdgeS002G013082F01LogY ^ 2))))) + ((q11EdgeS002G013082F01LogK : Rat) * L2.lo)) = N3.frac (1003145146298375389740415633375232146267139932063195947746784834547861652790996961471072754537716721689579416860255899369613991479743730352411181647569486414094378239379678610709) (368767214828968459296781348108371613983816589332201765887297394833013936721331731261337784980866091688247286955442051111100183599024411920810214658631794688000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (1685177944794593800425113620330856523443066375251092638357896277777036777901277848232899657395898886850293937111172322828057471556948455245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (10043648079389621588976150620106074636485570492872799970572435145049933031467717959456844914911601115794690575755574134697999639416379785825337445347779032383488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (1288934836855001437251939329580279578348981546585342662890129176948074739038357138130295097413655476526985290555298680619576620391768739180918305486298309155880960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-88172047013216816216527011675018842353802761185950553395937845139165812356334091582859592109627048887966884972447142585983655915908115144 : Int) * 10043648079389621588976150620106074636485570492872799970572435145049933031467717959456844914911601115794690575755574134697999639416379785825337445347779032383488 + (53882530138084684294329865536388524524711798741479204858194767794011364535132071349493742081441397906859378344236468702477572943782809053019 : Int) * 1685177944794593800425113620330856523443066375251092638357896277777036777901277848232899657395898886850293937111172322828057471556948455245) * (1288934836855001437251939329580279578348981546585342662890129176948074739038357138130295097413655476526985290555298680619576620391768739180918305486298309155880960 : Int) = (-67439775949598415751028169760379860067720813012623747259028133445210871649671572512534211889457074728562598666198835810096442539562855365866258968583566407473847 : Int) * 1685177944794593800425113620330856523443066375251092638357896277777036777901277848232899657395898886850293937111172322828057471556948455245 * 10043648079389621588976150620106074636485570492872799970572435145049933031467717959456844914911601115794690575755574134697999639416379785825337445347779032383488 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G013082F01LogY * q11EdgeS002G013082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS002G013082F01LogY) * q11EdgeS002G013082F01LogP6) / ((1 : Rat) - (q11EdgeS002G013082F01LogY ^ 2))))) = N3.frac (-67439775949598415751028169760379860067720813012623747259028133445210871649671572512534211889457074728562598666198835810096442539562855365866258968583566407473847) (1288934836855001437251939329580279578348981546585342662890129176948074739038357138130295097413655476526985290555298680619576620391768739180918305486298309155880960) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (1288934836855001437251939329580279578348981546585342662890129176948074739038357138130295097413655476526985290555298680619576620391768739180918305486298309155880960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1043461975637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (1288934836855001437251939329580279578348981546585342662890129176948074739038357138130295097413655476526985290555298680619576620391768739180918305486298309155880960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-67439775949598415751028169760379860067720813012623747259028133445210871649671572512534211889457074728562598666198835810096442539562855365866258968583566407473847 : Int) * 1043461975637 + (1 : Int) * 1288934836855001437251939329580279578348981546585342662890129176948074739038357138130295097413655476526985290555298680619576620391768739180918305486298309155880960) * (1288934836855001437251939329580279578348981546585342662890129176948074739038357138130295097413655476526985290555298680619576620391768739180918305486298309155880960 : Int) = (-67439775948363167254245957696733103562734327343442951116152706173528564294977171737558177094829737270256040331300520391151663302397311076322486157177060650883767 : Int) * 1288934836855001437251939329580279578348981546585342662890129176948074739038357138130295097413655476526985290555298680619576620391768739180918305486298309155880960 * 1043461975637 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G013082F01LogY * q11EdgeS002G013082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS002G013082F01LogY) * q11EdgeS002G013082F01LogP6) / ((1 : Rat) - (q11EdgeS002G013082F01LogY ^ 2))))) + ((q11EdgeS002G013082F01LogUp - q11EdgeS002G013082F01LogDown) / q11EdgeS002G013082F01LogDown)) = N3.frac (-67439775948363167254245957696733103562734327343442951116152706173528564294977171737558177094829737270256040331300520391151663302397311076322486157177060650883767) (1288934836855001437251939329580279578348981546585342662890129176948074739038357138130295097413655476526985290555298680619576620391768739180918305486298309155880960) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (4 : Int) * (693147180559945309418 : Int) * (125000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G013082F01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (125000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (1288934836855001437251939329580279578348981546585342662890129176948074739038357138130295097413655476526985290555298680619576620391768739180918305486298309155880960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (122922404942989486432260449369457204661272196444067255295765798277671312240443910420445928326955363896082428985147350370366727866341470640270071552877264896000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-67439775948363167254245957696733103562734327343442951116152706173528564294977171737558177094829737270256040331300520391151663302397311076322486157177060650883767 : Int) * 125000000000000000000 + (346573590279972654709 : Int) * 1288934836855001437251939329580279578348981546585342662890129176948074739038357138130295097413655476526985290555298680619576620391768739180918305486298309155880960) * (122922404942989486432260449369457204661272196444067255295765798277671312240443910420445928326955363896082428985147350370366727866341470640270071552877264896000000000000000000000 : Int) = (334381715432909599058525213694896689215047897957372743234576183704172637498515415902602182978496630496829912303700942603345346127251304496672091201733008161297485263608088127737 : Int) * 1288934836855001437251939329580279578348981546585342662890129176948074739038357138130295097413655476526985290555298680619576620391768739180918305486298309155880960 * 125000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G013082F01LogY * q11EdgeS002G013082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS002G013082F01LogY) * q11EdgeS002G013082F01LogP6) / ((1 : Rat) - (q11EdgeS002G013082F01LogY ^ 2))))) + ((q11EdgeS002G013082F01LogUp - q11EdgeS002G013082F01LogDown) / q11EdgeS002G013082F01LogDown)) + ((q11EdgeS002G013082F01LogK : Rat) * L2.hi)) = N3.frac (334381715432909599058525213694896689215047897957372743234576183704172637498515415902602182978496630496829912303700942603345346127251304496672091201733008161297485263608088127737) (122922404942989486432260449369457204661272196444067255295765798277671312240443910420445928326955363896082428985147350370366727866341470640270071552877264896000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (368767214828968459296781348108371613983816589332201765887297394833013936721331731261337784980866091688247286955442051111100183599024411920810214658631794688000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (2990964783064 : Int) * 368767214828968459296781348108371613983816589332201765887297394833013936721331731261337784980866091688247286955442051111100183599024411920810214658631794688000000000000000000000 ≤ (1003145146298375389740415633375232146267139932063195947746784834547861652790996961471072754537716721689579416860255899369613991479743730352411181647569486414094378239379678610709 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 79254034286864308802358962663614924021399271336264894172323089272217611682444732966575734111749461774531600056171244051002928343737226212824947182319442838983413756382815453184 rfl
  have hInt115 : (1003145146298375389740415633375232146267139932063195947746784834547861652790996961471072754537716721689579416860255899369613991479743730352411181647569486414094378239379678610709 : Int) * 1099511627776 < ((2990964783064 : Int)+1) * 368767214828968459296781348108371613983816589332201765887297394833013936721331731261337784980866091688247286955442051111100183599024411920810214658631794688000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 289513180542104150494422385444756689962417317995936871714974305560796325038886998294762050869116629913715686899270807060097255255287185707985267476312351849016586243617184546815 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G013082F01LogY * q11EdgeS002G013082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS002G013082F01LogY) * q11EdgeS002G013082F01LogP6) / ((1 : Rat) - (q11EdgeS002G013082F01LogY ^ 2))))) + ((q11EdgeS002G013082F01LogK : Rat) * L2.lo))) = N3.frac (2990964783064) 1099511627776 := root129_rdn_cert (2990964783064 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (122922404942989486432260449369457204661272196444067255295765798277671312240443910420445928326955363896082428985147350370366727866341470640270071552877264896000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((2990964783066 : Int)-1) * 122922404942989486432260449369457204661272196444067255295765798277671312240443910420445928326955363896082428985147350370366727866341470640270071552877264896000000000000000000000 < (334381715432909599058525213694896689215047897957372743234576183704172637498515415902602182978496630496829912303700942603345346127251304496672091201733008161297485263608088127737 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33020801252939033716122006487196152672367732253227891435134850698662072510413521863241835516345071930040563346321006202312390966918156963811519342111000125101432247369085222911 rfl
  have hInt119 : (334381715432909599058525213694896689215047897957372743234576183704172637498515415902602182978496630496829912303700942603345346127251304496672091201733008161297485263608088127737 : Int) * 1099511627776 ≤ (2990964783066 : Int) * 122922404942989486432260449369457204661272196444067255295765798277671312240443910420445928326955363896082428985147350370366727866341470640270071552877264896000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 89901603690050452716138442882261051988904464190839363860630947579009239730030388557204092810610291966041865638826344168054336899423313676458552210766264770898567752630914777088 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G013082F01LogY * q11EdgeS002G013082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS002G013082F01LogY) * q11EdgeS002G013082F01LogP6) / ((1 : Rat) - (q11EdgeS002G013082F01LogY ^ 2))))) + ((q11EdgeS002G013082F01LogUp - q11EdgeS002G013082F01LogDown) / q11EdgeS002G013082F01LogDown)) + ((q11EdgeS002G013082F01LogK : Rat) * L2.hi))) = N3.frac (2990964783066) 1099511627776 := root129_rup_cert (2990964783066 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G013082F01LogPositive.lo = N3.frac (373870597883) (137438953472) := rfl
  have hBridge122 : q11EdgeS002G013082F01LogPositive.hi = N3.frac (1495482391533) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (2990964783064 : Int) * 137438953472 = (373870597883 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G013082F01LogY * q11EdgeS002G013082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS002G013082F01LogY) * q11EdgeS002G013082F01LogP6) / ((1 : Rat) - (q11EdgeS002G013082F01LogY ^ 2))))) + ((q11EdgeS002G013082F01LogK : Rat) * L2.lo))) = q11EdgeS002G013082F01LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (2990964783066 : Int) * 549755813888 = (1495482391533 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G013082F01LogY * q11EdgeS002G013082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS002G013082F01LogY) * q11EdgeS002G013082F01LogP6) / ((1 : Rat) - (q11EdgeS002G013082F01LogY ^ 2))))) + ((q11EdgeS002G013082F01LogUp - q11EdgeS002G013082F01LogDown) / q11EdgeS002G013082F01LogDown)) + ((q11EdgeS002G013082F01LogK : Rat) * L2.hi))) = q11EdgeS002G013082F01LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G013082F01LogValue : QI := ⟨((373870597883 : Rat) / 137438953472), ((1495482391533 : Rat) / 549755813888)⟩
theorem q11EdgeS002G013082F01LogValue_exact : logI q11EdgeS002G013082F01LogArgument = q11EdgeS002G013082F01LogValue := by
  refine q11LogI082_exact q11EdgeS002G013082F01LogArgument q11EdgeS002G013082F01LogK q11EdgeS002G013082F01LogPositive q11EdgeS002G013082F01LogValue q11EdgeS002G013082F01LogK_exact q11EdgeS002G013082F01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G013082F01LogArgument = N3.frac (93637043599326241842814620735351400990601) (6166672853910678022690587926040025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6166672853910678022690587926040025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6166672853910678022690587926040024999999 rfl
  have hInt7 : (0 : Int) * 6166672853910678022690587926040025000000 < (93637043599326241842814620735351400990601 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 93637043599326241842814620735351400990600 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G013082F01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G013082F01LogPositive.lo = N3.frac (373870597883) (137438953472) := rfl
  have hBridge10 : q11EdgeS002G013082F01LogPositive.hi = N3.frac (1495482391533) (549755813888) := rfl
  have hBridge11 : q11EdgeS002G013082F01LogValue.lo = N3.frac (373870597883) (137438953472) := rfl
  have hBridge12 : q11EdgeS002G013082F01LogValue.hi = N3.frac (1495482391533) (549755813888) := rfl
  have hInt13 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (373870597883 : Int) * 137438953472 = (373870597883 : Int) * 137438953472 := rfl
  have hBridge16 : q11EdgeS002G013082F01LogPositive.lo = q11EdgeS002G013082F01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1495482391533 : Int) * 549755813888 = (1495482391533 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS002G013082F01LogPositive.hi = q11EdgeS002G013082F01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G013082F01AtanMagnitude : Rat := ((305731693454657205949 : Rat) / 12852051068750000000)
def q11EdgeS002G013082F01AtanReduced : Rat := ((12852051068750000000 : Rat) / 305731693454657205949)
def q11EdgeS002G013082F01AtanRatio : Rat := ((12852051068750000000 : Rat) / 305731693454657205949)
def q11EdgeS002G013082F01AtanDown : Rat := ((46220198603 : Rat) / 1099511627776)
def q11EdgeS002G013082F01AtanUp : Rat := ((11555049651 : Rat) / 274877906944)
def q11EdgeS002G013082F01AtanIndex : Nat := 0
theorem q11EdgeS002G013082F01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G013082F01AtanArgument = q11EdgeS002G013082F01AtanMagnitude := by
  have hBridge1 : q11EdgeS002G013082F01AtanArgument = N3.frac (305731693454657205949) (12852051068750000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (12852051068750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12852051068749999999 rfl
  have hInt5 : (0 : Int) * 12852051068750000000 ≤ (305731693454657205949 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 305731693454657205949 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G013082F01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G013082F01AtanMagnitude = N3.frac (305731693454657205949) (12852051068750000000) := rfl
  have hInt8 : (12852051068750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (12852051068750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (305731693454657205949 : Int) * 12852051068750000000 = (305731693454657205949 : Int) * 12852051068750000000 := rfl
  have hBridge11 : q11EdgeS002G013082F01AtanArgument = q11EdgeS002G013082F01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G013082F01AtanReduced_exact : q11AtanPArg082 q11EdgeS002G013082F01AtanMagnitude = q11EdgeS002G013082F01AtanReduced := by
  have hBridge1 : q11EdgeS002G013082F01AtanMagnitude = N3.frac (305731693454657205949) (12852051068750000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (12852051068750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12852051068749999999 rfl
  have hInt5 : (1 : Int) * 12852051068750000000 < (305731693454657205949 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 292879642385907205948 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G013082F01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (12852051068750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (305731693454657205949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (305731693454657205949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 12852051068750000000 * (305731693454657205949 : Int) = (12852051068750000000 : Int) * 1 * (305731693454657205949 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G013082F01AtanMagnitude) = N3.frac (12852051068750000000) (305731693454657205949) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G013082F01AtanReduced = N3.frac (12852051068750000000) (305731693454657205949) := rfl
  have hInt14 : (305731693454657205949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (305731693454657205949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (12852051068750000000 : Int) * 305731693454657205949 = (12852051068750000000 : Int) * 305731693454657205949 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G013082F01AtanMagnitude) = q11EdgeS002G013082F01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G013082F01AtanIndex_exact : atIdx q11EdgeS002G013082F01AtanReduced = q11EdgeS002G013082F01AtanIndex := by
  have hBridge1 : q11EdgeS002G013082F01AtanReduced = N3.frac (12852051068750000000) (305731693454657205949) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (305731693454657205949 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 305731693454657205948 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (12852051068750000000 : Int) * 8 < (1 : Int) * 305731693454657205949 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 202915284904657205948 rfl
  have hBridge13 : q11EdgeS002G013082F01AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G013082F01AtanIndex]
theorem q11EdgeS002G013082F01AtanRatio_exact : (q11EdgeS002G013082F01AtanReduced - (q11EdgeS002G013082F01AtanIndex : Rat) / 4) / (1 + q11EdgeS002G013082F01AtanReduced * ((q11EdgeS002G013082F01AtanIndex : Rat) / 4)) = q11EdgeS002G013082F01AtanRatio := by
  have hBridge1 : q11EdgeS002G013082F01AtanReduced = N3.frac (12852051068750000000) (305731693454657205949) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G013082F01AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G013082F01AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G013082F01AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G013082F01AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (305731693454657205949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (305731693454657205949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((12852051068750000000 : Int) * 1 - (0 : Int) * 305731693454657205949) * (305731693454657205949 : Int) = (12852051068750000000 : Int) * 305731693454657205949 * 1 := rfl
  have hBridge16 : (q11EdgeS002G013082F01AtanReduced - ((q11EdgeS002G013082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (12852051068750000000) (305731693454657205949) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (305731693454657205949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (12852051068750000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 305731693454657205949 * 1 := rfl
  have hBridge22 : (q11EdgeS002G013082F01AtanReduced * ((q11EdgeS002G013082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G013082F01AtanReduced * ((q11EdgeS002G013082F01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (305731693454657205949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (305731693454657205949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (12852051068750000000 : Int) * 1 * (305731693454657205949 : Int) = (12852051068750000000 : Int) * 305731693454657205949 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G013082F01AtanReduced - ((q11EdgeS002G013082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G013082F01AtanReduced * ((q11EdgeS002G013082F01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (12852051068750000000) (305731693454657205949) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G013082F01AtanRatio = N3.frac (12852051068750000000) (305731693454657205949) := rfl
  have hInt35 : (305731693454657205949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (305731693454657205949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (12852051068750000000 : Int) * 305731693454657205949 = (12852051068750000000 : Int) * 305731693454657205949 := rfl
  have hBridge38 : ((q11EdgeS002G013082F01AtanReduced - ((q11EdgeS002G013082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G013082F01AtanReduced * ((q11EdgeS002G013082F01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G013082F01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G013082F01AtanDown_exact : rdn q11EdgeS002G013082F01AtanRatio = q11EdgeS002G013082F01AtanDown := by
  have hBridge1 : q11EdgeS002G013082F01AtanRatio = N3.frac (12852051068750000000) (305731693454657205949) := rfl
  have hInt2 : 0 < (305731693454657205949 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (46220198603 : Int) * 305731693454657205949 ≤ (12852051068750000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 155821751352146910753 rfl
  have hInt4 : (12852051068750000000 : Int) * 1099511627776 < ((46220198603 : Int)+1) * 305731693454657205949 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 149909942102510295195 rfl
  have hBridge5 : (rdn q11EdgeS002G013082F01AtanRatio) = N3.frac (46220198603) 1099511627776 := root129_rdn_cert (46220198603 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G013082F01AtanDown = N3.frac (46220198603) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (46220198603 : Int) * 1099511627776 = (46220198603 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G013082F01AtanRatio) = q11EdgeS002G013082F01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G013082F01AtanUp_exact : rup q11EdgeS002G013082F01AtanRatio = q11EdgeS002G013082F01AtanUp := by
  have hBridge1 : q11EdgeS002G013082F01AtanRatio = N3.frac (12852051068750000000) (305731693454657205949) := rfl
  have hInt2 : 0 < (305731693454657205949 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((46220198604 : Int)-1) * 305731693454657205949 < (12852051068750000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 155821751352146910752 rfl
  have hInt4 : (12852051068750000000 : Int) * 1099511627776 ≤ (46220198604 : Int) * 305731693454657205949 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 149909942102510295196 rfl
  have hBridge5 : (rup q11EdgeS002G013082F01AtanRatio) = N3.frac (46220198604) 1099511627776 := root129_rup_cert (46220198604 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G013082F01AtanUp = N3.frac (11555049651) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (46220198604 : Int) * 274877906944 = (11555049651 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G013082F01AtanRatio) = q11EdgeS002G013082F01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G013082F01AtanH0 : Rat := ((8942231000875664215799887613159921738835021230532146823639803401784046889311535179880287175096289352592580856234814899285373 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS002G013082F01AtanH1 : Rat := ((2464452576175466692206936933284596596202691513922982192139656980202943292968677951652858581621007963 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS002G013082F01AtanH2 : Rat := ((1222881640148294769888274780332086717802952715930172071537681732404338489613 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS002G013082F01AtanH3 : Rat := ((144490086612815347746262479494938735206827055890959 : Rat) / (693 * 2 ^ 160))
def q11EdgeS002G013082F01AtanH4 : Rat := ((13278957254930814053403455 : Rat) / (99 * 2 ^ 80))
def q11EdgeS002G013082F01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G013082F01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G013082F01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G013082F01AtanP1 : Rat := ((2136306758900763151609 : Rat) / (1 * 2 ^ 80))
def q11EdgeS002G013082F01AtanP2 : Rat := ((4563806568125083381090744802540578319288881 : Rat) / (1 * 2 ^ 160))
def q11EdgeS002G013082F01AtanP3 : Rat := ((9749690817801311803975852001398021917082705951549946725270959529 : Rat) / (1 * 2 ^ 240))
def q11EdgeS002G013082F01AtanP4 : Rat := ((20828330391261651336354822119918201334606132865272846051764271493578315371825530232161 : Rat) / (1 * 2 ^ 320))
def q11EdgeS002G013082F01AtanP5 : Rat := ((44495702991470442422080898712145816008945806475770694730700593213954366276385683991085348539646851810697049 : Rat) / (1 * 2 ^ 400))
def q11EdgeS002G013082F01AtanP6 : Rat := ((95056471042719212163196237302753765157247089345330169190350079640408968451817445929231556505452176467693166394235604116355901841 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS002G013082F01AtanH6_exact : hsum (-q11EdgeS002G013082F01AtanDown ^ 2) 6 0 = q11EdgeS002G013082F01AtanH6 := by
  have hBridge1 : q11EdgeS002G013082F01AtanDown = N3.frac (46220198603) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (46220198603 : Int) * (46220198603 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2136306758900763151609 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G013082F01AtanDown * q11EdgeS002G013082F01AtanDown) = N3.frac (2136306758900763151609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G013082F01AtanDown ^ 2) = (q11EdgeS002G013082F01AtanDown * q11EdgeS002G013082F01AtanDown) := pow_two q11EdgeS002G013082F01AtanDown
  have hBridge8 : (q11EdgeS002G013082F01AtanDown ^ 2) = N3.frac (2136306758900763151609) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G013082F01AtanDown ^ 2)) = N3.frac (-2136306758900763151609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2136306758900763151609) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G013082F01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G013082F01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G013082F01AtanH5_exact : hsum (-q11EdgeS002G013082F01AtanDown ^ 2) 5 1 = q11EdgeS002G013082F01AtanH5 := by
  have hBridge1 : q11EdgeS002G013082F01AtanDown = N3.frac (46220198603) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (46220198603 : Int) * (46220198603 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2136306758900763151609 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G013082F01AtanDown * q11EdgeS002G013082F01AtanDown) = N3.frac (2136306758900763151609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G013082F01AtanDown ^ 2) = (q11EdgeS002G013082F01AtanDown * q11EdgeS002G013082F01AtanDown) := pow_two q11EdgeS002G013082F01AtanDown
  have hBridge8 : (q11EdgeS002G013082F01AtanDown ^ 2) = N3.frac (2136306758900763151609) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G013082F01AtanDown ^ 2)) = N3.frac (-2136306758900763151609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2136306758900763151609) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G013082F01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G013082F01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-2136306758900763151609 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G013082F01AtanDown ^ 2)) * q11EdgeS002G013082F01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G013082F01AtanDown ^ 2)) * q11EdgeS002G013082F01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G013082F01AtanDown ^ 2)) * q11EdgeS002G013082F01AtanH6)) = q11EdgeS002G013082F01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G013082F01AtanDown ^ 2) 5 0 q11EdgeS002G013082F01AtanH6 q11EdgeS002G013082F01AtanH5 q11EdgeS002G013082F01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_ac4ad203c34a0525 : q11EdgeS002G013082F01AtanH4 = N3.frac (13278957254930814053403455) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G013082F01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G013082F01AtanH4_exact : hsum (-q11EdgeS002G013082F01AtanDown ^ 2) 4 2 = q11EdgeS002G013082F01AtanH4 := by
  have hBridge1 : q11EdgeS002G013082F01AtanDown = N3.frac (46220198603) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (46220198603 : Int) * (46220198603 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2136306758900763151609 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G013082F01AtanDown * q11EdgeS002G013082F01AtanDown) = N3.frac (2136306758900763151609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G013082F01AtanDown ^ 2) = (q11EdgeS002G013082F01AtanDown * q11EdgeS002G013082F01AtanDown) := pow_two q11EdgeS002G013082F01AtanDown
  have hBridge8 : (q11EdgeS002G013082F01AtanDown ^ 2) = N3.frac (2136306758900763151609) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G013082F01AtanDown ^ 2)) = N3.frac (-2136306758900763151609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2136306758900763151609) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G013082F01AtanH4 = N3.frac (13278957254930814053403455) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_ac4ad203c34a0525
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G013082F01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-2136306758900763151609 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-2136306758900763151609 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G013082F01AtanDown ^ 2)) * q11EdgeS002G013082F01AtanH5) = N3.frac (-2136306758900763151609) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-2136306758900763151609 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13278957254930814053403455 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G013082F01AtanDown ^ 2)) * q11EdgeS002G013082F01AtanH5)) = N3.frac (13278957254930814053403455) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13278957254930814053403455 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13278957254930814053403455 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G013082F01AtanDown ^ 2)) * q11EdgeS002G013082F01AtanH5)) = q11EdgeS002G013082F01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G013082F01AtanDown ^ 2) 4 1 q11EdgeS002G013082F01AtanH5 q11EdgeS002G013082F01AtanH4 q11EdgeS002G013082F01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_f225958087122094 : q11EdgeS002G013082F01AtanH3 = N3.frac (144490086612815347746262479494938735206827055890959) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G013082F01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G013082F01AtanH3_exact : hsum (-q11EdgeS002G013082F01AtanDown ^ 2) 3 3 = q11EdgeS002G013082F01AtanH3 := by
  have hBridge1 : q11EdgeS002G013082F01AtanDown = N3.frac (46220198603) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (46220198603 : Int) * (46220198603 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2136306758900763151609 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G013082F01AtanDown * q11EdgeS002G013082F01AtanDown) = N3.frac (2136306758900763151609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G013082F01AtanDown ^ 2) = (q11EdgeS002G013082F01AtanDown * q11EdgeS002G013082F01AtanDown) := pow_two q11EdgeS002G013082F01AtanDown
  have hBridge8 : (q11EdgeS002G013082F01AtanDown ^ 2) = N3.frac (2136306758900763151609) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G013082F01AtanDown ^ 2)) = N3.frac (-2136306758900763151609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2136306758900763151609) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G013082F01AtanH3 = N3.frac (144490086612815347746262479494938735206827055890959) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_f225958087122094
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G013082F01AtanH4 = N3.frac (13278957254930814053403455) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_ac4ad203c34a0525
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-2136306758900763151609 : Int) * (13278957254930814053403455 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-28367926134863022271759849139040534158609409095 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G013082F01AtanDown ^ 2)) * q11EdgeS002G013082F01AtanH4) = N3.frac (-28367926134863022271759849139040534158609409095) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-28367926134863022271759849139040534158609409095 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144490086612815347746262479494938735206827055890959 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G013082F01AtanDown ^ 2)) * q11EdgeS002G013082F01AtanH4)) = N3.frac (144490086612815347746262479494938735206827055890959) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144490086612815347746262479494938735206827055890959 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144490086612815347746262479494938735206827055890959 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G013082F01AtanDown ^ 2)) * q11EdgeS002G013082F01AtanH4)) = q11EdgeS002G013082F01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G013082F01AtanDown ^ 2) 3 2 q11EdgeS002G013082F01AtanH4 q11EdgeS002G013082F01AtanH3 q11EdgeS002G013082F01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_999d248fd6e843b1 : q11EdgeS002G013082F01AtanH2 = N3.frac (1222881640148294769888274780332086717802952715930172071537681732404338489613) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G013082F01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G013082F01AtanH2_exact : hsum (-q11EdgeS002G013082F01AtanDown ^ 2) 2 4 = q11EdgeS002G013082F01AtanH2 := by
  have hBridge1 : q11EdgeS002G013082F01AtanDown = N3.frac (46220198603) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (46220198603 : Int) * (46220198603 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2136306758900763151609 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G013082F01AtanDown * q11EdgeS002G013082F01AtanDown) = N3.frac (2136306758900763151609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G013082F01AtanDown ^ 2) = (q11EdgeS002G013082F01AtanDown * q11EdgeS002G013082F01AtanDown) := pow_two q11EdgeS002G013082F01AtanDown
  have hBridge8 : (q11EdgeS002G013082F01AtanDown ^ 2) = N3.frac (2136306758900763151609) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G013082F01AtanDown ^ 2)) = N3.frac (-2136306758900763151609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2136306758900763151609) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G013082F01AtanH2 = N3.frac (1222881640148294769888274780332086717802952715930172071537681732404338489613) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_999d248fd6e843b1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G013082F01AtanH3 = N3.frac (144490086612815347746262479494938735206827055890959) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_f225958087122094
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-2136306758900763151609 : Int) * (144490086612815347746262479494938735206827055890959 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-308675148625114102590077536551162733098724920926373288118273018289403031 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G013082F01AtanDown ^ 2)) * q11EdgeS002G013082F01AtanH3) = N3.frac (-308675148625114102590077536551162733098724920926373288118273018289403031) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-308675148625114102590077536551162733098724920926373288118273018289403031 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1222881640148294769888274780332086717802952715930172071537681732404338489613 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G013082F01AtanDown ^ 2)) * q11EdgeS002G013082F01AtanH3)) = N3.frac (1222881640148294769888274780332086717802952715930172071537681732404338489613) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1222881640148294769888274780332086717802952715930172071537681732404338489613 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1222881640148294769888274780332086717802952715930172071537681732404338489613 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G013082F01AtanDown ^ 2)) * q11EdgeS002G013082F01AtanH3)) = q11EdgeS002G013082F01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G013082F01AtanDown ^ 2) 2 3 q11EdgeS002G013082F01AtanH3 q11EdgeS002G013082F01AtanH2 q11EdgeS002G013082F01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_cfff30a31c2ddb68 : q11EdgeS002G013082F01AtanH1 = N3.frac (2464452576175466692206936933284596596202691513922982192139656980202943292968677951652858581621007963) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G013082F01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G013082F01AtanH1_exact : hsum (-q11EdgeS002G013082F01AtanDown ^ 2) 1 5 = q11EdgeS002G013082F01AtanH1 := by
  have hBridge1 : q11EdgeS002G013082F01AtanDown = N3.frac (46220198603) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (46220198603 : Int) * (46220198603 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2136306758900763151609 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G013082F01AtanDown * q11EdgeS002G013082F01AtanDown) = N3.frac (2136306758900763151609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G013082F01AtanDown ^ 2) = (q11EdgeS002G013082F01AtanDown * q11EdgeS002G013082F01AtanDown) := pow_two q11EdgeS002G013082F01AtanDown
  have hBridge8 : (q11EdgeS002G013082F01AtanDown ^ 2) = N3.frac (2136306758900763151609) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G013082F01AtanDown ^ 2)) = N3.frac (-2136306758900763151609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2136306758900763151609) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G013082F01AtanH1 = N3.frac (2464452576175466692206936933284596596202691513922982192139656980202943292968677951652858581621007963) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_cfff30a31c2ddb68
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G013082F01AtanH2 = N3.frac (1222881640148294769888274780332086717802952715930172071537681732404338489613) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_999d248fd6e843b1
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-2136306758900763151609 : Int) * (1222881640148294769888274780332086717802952715930172071537681732404338489613 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-2612450313184452959313137341236096163432209398951757149176076831720490307961883623662628790737317 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G013082F01AtanDown ^ 2)) * q11EdgeS002G013082F01AtanH2) = N3.frac (-2612450313184452959313137341236096163432209398951757149176076831720490307961883623662628790737317) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-2612450313184452959313137341236096163432209398951757149176076831720490307961883623662628790737317 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2464452576175466692206936933284596596202691513922982192139656980202943292968677951652858581621007963 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G013082F01AtanDown ^ 2)) * q11EdgeS002G013082F01AtanH2)) = N3.frac (2464452576175466692206936933284596596202691513922982192139656980202943292968677951652858581621007963) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2464452576175466692206936933284596596202691513922982192139656980202943292968677951652858581621007963 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2464452576175466692206936933284596596202691513922982192139656980202943292968677951652858581621007963 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G013082F01AtanDown ^ 2)) * q11EdgeS002G013082F01AtanH2)) = q11EdgeS002G013082F01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G013082F01AtanDown ^ 2) 1 4 q11EdgeS002G013082F01AtanH2 q11EdgeS002G013082F01AtanH1 q11EdgeS002G013082F01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_33d4715e5bb3a62c : q11EdgeS002G013082F01AtanH0 = N3.frac (8942231000875664215799887613159921738835021230532146823639803401784046889311535179880287175096289352592580856234814899285373) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G013082F01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G013082F01AtanH0_exact : hsum (-q11EdgeS002G013082F01AtanDown ^ 2) 0 6 = q11EdgeS002G013082F01AtanH0 := by
  have hBridge1 : q11EdgeS002G013082F01AtanDown = N3.frac (46220198603) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (46220198603 : Int) * (46220198603 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2136306758900763151609 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G013082F01AtanDown * q11EdgeS002G013082F01AtanDown) = N3.frac (2136306758900763151609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G013082F01AtanDown ^ 2) = (q11EdgeS002G013082F01AtanDown * q11EdgeS002G013082F01AtanDown) := pow_two q11EdgeS002G013082F01AtanDown
  have hBridge8 : (q11EdgeS002G013082F01AtanDown ^ 2) = N3.frac (2136306758900763151609) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G013082F01AtanDown ^ 2)) = N3.frac (-2136306758900763151609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2136306758900763151609) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G013082F01AtanH0 = N3.frac (8942231000875664215799887613159921738835021230532146823639803401784046889311535179880287175096289352592580856234814899285373) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_33d4715e5bb3a62c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G013082F01AtanH1 = N3.frac (2464452576175466692206936933284596596202691513922982192139656980202943292968677951652858581621007963) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_cfff30a31c2ddb68
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-2136306758900763151609 : Int) * (2464452576175466692206936933284596596202691513922982192139656980202943292968677951652858581621007963 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-5264826695474047357872317830514405717409341621112648318431268629297120976819559511433974019388233332823634650755165262467 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G013082F01AtanDown ^ 2)) * q11EdgeS002G013082F01AtanH1) = N3.frac (-5264826695474047357872317830514405717409341621112648318431268629297120976819559511433974019388233332823634650755165262467) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-5264826695474047357872317830514405717409341621112648318431268629297120976819559511433974019388233332823634650755165262467 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8942231000875664215799887613159921738835021230532146823639803401784046889311535179880287175096289352592580856234814899285373 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G013082F01AtanDown ^ 2)) * q11EdgeS002G013082F01AtanH1)) = N3.frac (8942231000875664215799887613159921738835021230532146823639803401784046889311535179880287175096289352592580856234814899285373) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8942231000875664215799887613159921738835021230532146823639803401784046889311535179880287175096289352592580856234814899285373 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8942231000875664215799887613159921738835021230532146823639803401784046889311535179880287175096289352592580856234814899285373 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G013082F01AtanDown ^ 2)) * q11EdgeS002G013082F01AtanH1)) = q11EdgeS002G013082F01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G013082F01AtanDown ^ 2) 0 5 q11EdgeS002G013082F01AtanH1 q11EdgeS002G013082F01AtanH0 q11EdgeS002G013082F01AtanH1_exact hBridge33
theorem q11EdgeS002G013082F01AtanP0_exact : (q11EdgeS002G013082F01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G013082F01AtanP0 := by
  have hBridge1 : q11EdgeS002G013082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G013082F01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_773c2bd71c10c572 : q11EdgeS002G013082F01AtanP1 = N3.frac (2136306758900763151609) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G013082F01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G013082F01AtanP1_exact : (q11EdgeS002G013082F01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G013082F01AtanP1 := by
  have hBridge1 : q11EdgeS002G013082F01AtanP1 = N3.frac (2136306758900763151609) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_773c2bd71c10c572
  have hBridge2 : q11EdgeS002G013082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G013082F01AtanDown = N3.frac (46220198603) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (46220198603 : Int) * (46220198603 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2136306758900763151609 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G013082F01AtanDown * q11EdgeS002G013082F01AtanDown) = N3.frac (2136306758900763151609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G013082F01AtanDown ^ 2) = (q11EdgeS002G013082F01AtanDown * q11EdgeS002G013082F01AtanDown) := pow_two q11EdgeS002G013082F01AtanDown
  have hBridge10 : (q11EdgeS002G013082F01AtanDown ^ 2) = N3.frac (2136306758900763151609) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (2136306758900763151609 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2136306758900763151609 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G013082F01AtanP0 * (q11EdgeS002G013082F01AtanDown ^ 2)) = N3.frac (2136306758900763151609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2136306758900763151609 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (2136306758900763151609 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G013082F01AtanP0 * (q11EdgeS002G013082F01AtanDown ^ 2)) = q11EdgeS002G013082F01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G013082F01AtanDown ^ 2) 0 q11EdgeS002G013082F01AtanP0 q11EdgeS002G013082F01AtanP1 q11EdgeS002G013082F01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_e8370c4ea9aa7e1a : q11EdgeS002G013082F01AtanP2 = N3.frac (4563806568125083381090744802540578319288881) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G013082F01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G013082F01AtanP2_exact : (q11EdgeS002G013082F01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G013082F01AtanP2 := by
  have hBridge1 : q11EdgeS002G013082F01AtanP2 = N3.frac (4563806568125083381090744802540578319288881) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_e8370c4ea9aa7e1a
  have hBridge2 : q11EdgeS002G013082F01AtanP1 = N3.frac (2136306758900763151609) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_773c2bd71c10c572
  have hBridge3 : q11EdgeS002G013082F01AtanDown = N3.frac (46220198603) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (46220198603 : Int) * (46220198603 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2136306758900763151609 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G013082F01AtanDown * q11EdgeS002G013082F01AtanDown) = N3.frac (2136306758900763151609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G013082F01AtanDown ^ 2) = (q11EdgeS002G013082F01AtanDown * q11EdgeS002G013082F01AtanDown) := pow_two q11EdgeS002G013082F01AtanDown
  have hBridge10 : (q11EdgeS002G013082F01AtanDown ^ 2) = N3.frac (2136306758900763151609) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2136306758900763151609 : Int) * (2136306758900763151609 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (4563806568125083381090744802540578319288881 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G013082F01AtanP1 * (q11EdgeS002G013082F01AtanDown ^ 2)) = N3.frac (4563806568125083381090744802540578319288881) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4563806568125083381090744802540578319288881 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (4563806568125083381090744802540578319288881 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G013082F01AtanP1 * (q11EdgeS002G013082F01AtanDown ^ 2)) = q11EdgeS002G013082F01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G013082F01AtanDown ^ 2) 1 q11EdgeS002G013082F01AtanP1 q11EdgeS002G013082F01AtanP2 q11EdgeS002G013082F01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_49e09e0a8610c8dc : q11EdgeS002G013082F01AtanP3 = N3.frac (9749690817801311803975852001398021917082705951549946725270959529) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G013082F01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G013082F01AtanP3_exact : (q11EdgeS002G013082F01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G013082F01AtanP3 := by
  have hBridge1 : q11EdgeS002G013082F01AtanP3 = N3.frac (9749690817801311803975852001398021917082705951549946725270959529) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_49e09e0a8610c8dc
  have hBridge2 : q11EdgeS002G013082F01AtanP2 = N3.frac (4563806568125083381090744802540578319288881) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_e8370c4ea9aa7e1a
  have hBridge3 : q11EdgeS002G013082F01AtanDown = N3.frac (46220198603) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (46220198603 : Int) * (46220198603 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2136306758900763151609 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G013082F01AtanDown * q11EdgeS002G013082F01AtanDown) = N3.frac (2136306758900763151609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G013082F01AtanDown ^ 2) = (q11EdgeS002G013082F01AtanDown * q11EdgeS002G013082F01AtanDown) := pow_two q11EdgeS002G013082F01AtanDown
  have hBridge10 : (q11EdgeS002G013082F01AtanDown ^ 2) = N3.frac (2136306758900763151609) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4563806568125083381090744802540578319288881 : Int) * (2136306758900763151609 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (9749690817801311803975852001398021917082705951549946725270959529 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G013082F01AtanP2 * (q11EdgeS002G013082F01AtanDown ^ 2)) = N3.frac (9749690817801311803975852001398021917082705951549946725270959529) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9749690817801311803975852001398021917082705951549946725270959529 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (9749690817801311803975852001398021917082705951549946725270959529 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G013082F01AtanP2 * (q11EdgeS002G013082F01AtanDown ^ 2)) = q11EdgeS002G013082F01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G013082F01AtanDown ^ 2) 2 q11EdgeS002G013082F01AtanP2 q11EdgeS002G013082F01AtanP3 q11EdgeS002G013082F01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_749c82848c972395 : q11EdgeS002G013082F01AtanP4 = N3.frac (20828330391261651336354822119918201334606132865272846051764271493578315371825530232161) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G013082F01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G013082F01AtanP4_exact : (q11EdgeS002G013082F01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G013082F01AtanP4 := by
  have hBridge1 : q11EdgeS002G013082F01AtanP4 = N3.frac (20828330391261651336354822119918201334606132865272846051764271493578315371825530232161) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_749c82848c972395
  have hBridge2 : q11EdgeS002G013082F01AtanP3 = N3.frac (9749690817801311803975852001398021917082705951549946725270959529) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_49e09e0a8610c8dc
  have hBridge3 : q11EdgeS002G013082F01AtanDown = N3.frac (46220198603) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (46220198603 : Int) * (46220198603 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2136306758900763151609 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G013082F01AtanDown * q11EdgeS002G013082F01AtanDown) = N3.frac (2136306758900763151609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G013082F01AtanDown ^ 2) = (q11EdgeS002G013082F01AtanDown * q11EdgeS002G013082F01AtanDown) := pow_two q11EdgeS002G013082F01AtanDown
  have hBridge10 : (q11EdgeS002G013082F01AtanDown ^ 2) = N3.frac (2136306758900763151609) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (9749690817801311803975852001398021917082705951549946725270959529 : Int) * (2136306758900763151609 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (20828330391261651336354822119918201334606132865272846051764271493578315371825530232161 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G013082F01AtanP3 * (q11EdgeS002G013082F01AtanDown ^ 2)) = N3.frac (20828330391261651336354822119918201334606132865272846051764271493578315371825530232161) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (20828330391261651336354822119918201334606132865272846051764271493578315371825530232161 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (20828330391261651336354822119918201334606132865272846051764271493578315371825530232161 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G013082F01AtanP3 * (q11EdgeS002G013082F01AtanDown ^ 2)) = q11EdgeS002G013082F01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G013082F01AtanDown ^ 2) 3 q11EdgeS002G013082F01AtanP3 q11EdgeS002G013082F01AtanP4 q11EdgeS002G013082F01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_d1b9c0ea67163b52 : q11EdgeS002G013082F01AtanP5 = N3.frac (44495702991470442422080898712145816008945806475770694730700593213954366276385683991085348539646851810697049) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G013082F01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G013082F01AtanP5_exact : (q11EdgeS002G013082F01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G013082F01AtanP5 := by
  have hBridge1 : q11EdgeS002G013082F01AtanP5 = N3.frac (44495702991470442422080898712145816008945806475770694730700593213954366276385683991085348539646851810697049) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_d1b9c0ea67163b52
  have hBridge2 : q11EdgeS002G013082F01AtanP4 = N3.frac (20828330391261651336354822119918201334606132865272846051764271493578315371825530232161) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_749c82848c972395
  have hBridge3 : q11EdgeS002G013082F01AtanDown = N3.frac (46220198603) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (46220198603 : Int) * (46220198603 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2136306758900763151609 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G013082F01AtanDown * q11EdgeS002G013082F01AtanDown) = N3.frac (2136306758900763151609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G013082F01AtanDown ^ 2) = (q11EdgeS002G013082F01AtanDown * q11EdgeS002G013082F01AtanDown) := pow_two q11EdgeS002G013082F01AtanDown
  have hBridge10 : (q11EdgeS002G013082F01AtanDown ^ 2) = N3.frac (2136306758900763151609) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (20828330391261651336354822119918201334606132865272846051764271493578315371825530232161 : Int) * (2136306758900763151609 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (44495702991470442422080898712145816008945806475770694730700593213954366276385683991085348539646851810697049 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G013082F01AtanP4 * (q11EdgeS002G013082F01AtanDown ^ 2)) = N3.frac (44495702991470442422080898712145816008945806475770694730700593213954366276385683991085348539646851810697049) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (44495702991470442422080898712145816008945806475770694730700593213954366276385683991085348539646851810697049 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (44495702991470442422080898712145816008945806475770694730700593213954366276385683991085348539646851810697049 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G013082F01AtanP4 * (q11EdgeS002G013082F01AtanDown ^ 2)) = q11EdgeS002G013082F01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G013082F01AtanDown ^ 2) 4 q11EdgeS002G013082F01AtanP4 q11EdgeS002G013082F01AtanP5 q11EdgeS002G013082F01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_516af7fdf271f189 : q11EdgeS002G013082F01AtanP6 = N3.frac (95056471042719212163196237302753765157247089345330169190350079640408968451817445929231556505452176467693166394235604116355901841) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS002G013082F01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G013082F01AtanP6_exact : (q11EdgeS002G013082F01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G013082F01AtanP6 := by
  have hBridge1 : q11EdgeS002G013082F01AtanP6 = N3.frac (95056471042719212163196237302753765157247089345330169190350079640408968451817445929231556505452176467693166394235604116355901841) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_516af7fdf271f189
  have hBridge2 : q11EdgeS002G013082F01AtanP5 = N3.frac (44495702991470442422080898712145816008945806475770694730700593213954366276385683991085348539646851810697049) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_d1b9c0ea67163b52
  have hBridge3 : q11EdgeS002G013082F01AtanDown = N3.frac (46220198603) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (46220198603 : Int) * (46220198603 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2136306758900763151609 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G013082F01AtanDown * q11EdgeS002G013082F01AtanDown) = N3.frac (2136306758900763151609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G013082F01AtanDown ^ 2) = (q11EdgeS002G013082F01AtanDown * q11EdgeS002G013082F01AtanDown) := pow_two q11EdgeS002G013082F01AtanDown
  have hBridge10 : (q11EdgeS002G013082F01AtanDown ^ 2) = N3.frac (2136306758900763151609) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (44495702991470442422080898712145816008945806475770694730700593213954366276385683991085348539646851810697049 : Int) * (2136306758900763151609 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (95056471042719212163196237302753765157247089345330169190350079640408968451817445929231556505452176467693166394235604116355901841 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G013082F01AtanP5 * (q11EdgeS002G013082F01AtanDown ^ 2)) = N3.frac (95056471042719212163196237302753765157247089345330169190350079640408968451817445929231556505452176467693166394235604116355901841) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (95056471042719212163196237302753765157247089345330169190350079640408968451817445929231556505452176467693166394235604116355901841 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (95056471042719212163196237302753765157247089345330169190350079640408968451817445929231556505452176467693166394235604116355901841 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G013082F01AtanP5 * (q11EdgeS002G013082F01AtanDown ^ 2)) = q11EdgeS002G013082F01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G013082F01AtanDown ^ 2) 5 q11EdgeS002G013082F01AtanP5 q11EdgeS002G013082F01AtanP6 q11EdgeS002G013082F01AtanP5_exact hBridge19
def q11EdgeS002G013082F01AtanSeries : QI := ⟨((6495621300895091957326591167094126421992408612232062381968983640838846440075312752620006199577606539875540762400714459469582963034957722639958387273377157442477 : Rat) / (45045 * 2 ^ 520)), ((6495621301035711151222730799913677818800541502765988711417022486723277662479654299685768109614496773232659982499345466763738190935223641961794866879798762312787 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS002G013082F01AtanShifted : QI := ⟨((6495621300895091957326591167094126421992408612232062381968983640838846440075312752620006199577606539875540762400714459469582963034957722639958387273377157442477 : Rat) / (45045 * 2 ^ 520)), ((6495621301035711151222730799913677818800541502765988711417022486723277662479654299685768109614496773232659982499345466763738190935223641961794866879798762312787 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS002G013082F01AtanPositive : QI := ⟨((4508380451614117224449360365284198812578808363347031584019095800838611305011446435950688320017606239728780296563642551354966486117626510138973189948705342757972744597063968057 : Rat) / (859165191650390625 * 2 ^ 520)), ((4508380451616799322736355331015266654744498445787798485476458798439582893199995011606879075704886108341580340959711487862506922075856320042071141446356246372429941648320780999 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS002G013082F01AtanValue : QI := ⟨((52528619505 : Rat) / 34359738368), ((840457912081 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_bb60db634671a69a : q11EdgeS002G013082F01AtanSeries.lo = N3.frac (6495621300895091957326591167094126421992408612232062381968983640838846440075312752620006199577606539875540762400714459469582963034957722639958387273377157442477) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G013082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_15bb1df1f7c63166 : q11EdgeS002G013082F01AtanSeries.hi = N3.frac (6495621301035711151222730799913677818800541502765988711417022486723277662479654299685768109614496773232659982499345466763738190935223641961794866879798762312787) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G013082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G013082F01AtanSeries_exact : atser q11EdgeS002G013082F01AtanRatio = q11EdgeS002G013082F01AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G013082F01AtanRatio q11EdgeS002G013082F01AtanDown q11EdgeS002G013082F01AtanUp q11EdgeS002G013082F01AtanH0 q11EdgeS002G013082F01AtanP6 q11EdgeS002G013082F01AtanSeries
    q11EdgeS002G013082F01AtanDown_exact q11EdgeS002G013082F01AtanUp_exact q11EdgeS002G013082F01AtanH0_exact q11EdgeS002G013082F01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G013082F01AtanDown = N3.frac (46220198603) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G013082F01AtanUp = N3.frac (11555049651) (274877906944) := rfl
  have hBridge6 : q11EdgeS002G013082F01AtanH0 = N3.frac (8942231000875664215799887613159921738835021230532146823639803401784046889311535179880287175096289352592580856234814899285373) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_33d4715e5bb3a62c
  have hBridge7 : q11EdgeS002G013082F01AtanP6 = N3.frac (95056471042719212163196237302753765157247089345330169190350079640408968451817445929231556505452176467693166394235604116355901841) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_516af7fdf271f189
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (46220198603 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 46220198603 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G013082F01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (46220198603 : Int) * (8942231000875664215799887613159921738835021230532146823639803401784046889311535179880287175096289352592580856234814899285373 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (413311692814376666963811055985331219168891779126917273564587328566333651741043513952888202997624329525183380119508935447913382832933919 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G013082F01AtanDown * q11EdgeS002G013082F01AtanH0) = N3.frac (413311692814376666963811055985331219168891779126917273564587328566333651741043513952888202997624329525183380119508935447913382832933919) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (46220198603 : Int) * (95056471042719212163196237302753765157247089345330169190350079640408968451817445929231556505452176467693166394235604116355901841 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (4393528970094800483346623335395596064373981994284845670585572392076569345985363787149296424856816248655381164007495016631654103722193328123 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G013082F01AtanDown * q11EdgeS002G013082F01AtanP6) = N3.frac (4393528970094800483346623335395596064373981994284845670585572392076569345985363787149296424856816248655381164007495016631654103722193328123) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (4393528970094800483346623335395596064373981994284845670585572392076569345985363787149296424856816248655381164007495016631654103722193328123 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (4393528970094800483346623335395596064373981994284845670585572392076569345985363787149296424856816248655381164007495016631654103722193328123 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G013082F01AtanDown * q11EdgeS002G013082F01AtanP6) / (13 : Rat)) = N3.frac (4393528970094800483346623335395596064373981994284845670585572392076569345985363787149296424856816248655381164007495016631654103722193328123) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((413311692814376666963811055985331219168891779126917273564587328566333651741043513952888202997624329525183380119508935447913382832933919 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (4393528970094800483346623335395596064373981994284845670585572392076569345985363787149296424856816248655381164007495016631654103722193328123 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (6495621300895091957326591167094126421992408612232062381968983640838846440075312752620006199577606539875540762400714459469582963034957722639958387273377157442477 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G013082F01AtanDown * q11EdgeS002G013082F01AtanH0) - ((q11EdgeS002G013082F01AtanDown * q11EdgeS002G013082F01AtanP6) / (13 : Rat))) = N3.frac (6495621300895091957326591167094126421992408612232062381968983640838846440075312752620006199577606539875540762400714459469582963034957722639958387273377157442477) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((413311692814376666963811055985331219168891779126917273564587328566333651741043513952888202997624329525183380119508935447913382832933919 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (4393528970094800483346623335395596064373981994284845670585572392076569345985363787149296424856816248655381164007495016631654103722193328123 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (6495621300895091987773746929851093771584508326523543108080678861232826937233329429710631767256177584820164986658451062651374429606898187897321326068176921334867 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G013082F01AtanDown * q11EdgeS002G013082F01AtanH0) + ((q11EdgeS002G013082F01AtanDown * q11EdgeS002G013082F01AtanP6) / (13 : Rat))) = N3.frac (6495621300895091987773746929851093771584508326523543108080678861232826937233329429710631767256177584820164986658451062651374429606898187897321326068176921334867) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((11555049651 : Int) * 1099511627776 - (46220198603 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS002G013082F01AtanUp - q11EdgeS002G013082F01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((6495621300895091987773746929851093771584508326523543108080678861232826937233329429710631767256177584820164986658451062651374429606898187897321326068176921334867 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (6495621301035711151222730799913677818800541502765988711417022486723277662479654299685768109614496773232659982499345466763738190935223641961794866879798762312787 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G013082F01AtanDown * q11EdgeS002G013082F01AtanH0) + ((q11EdgeS002G013082F01AtanDown * q11EdgeS002G013082F01AtanP6) / (13 : Rat))) + (q11EdgeS002G013082F01AtanUp - q11EdgeS002G013082F01AtanDown)) = N3.frac (6495621301035711151222730799913677818800541502765988711417022486723277662479654299685768109614496773232659982499345466763738190935223641961794866879798762312787) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G013082F01AtanSeries.lo = N3.frac (6495621300895091957326591167094126421992408612232062381968983640838846440075312752620006199577606539875540762400714459469582963034957722639958387273377157442477) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bb60db634671a69a
  have hBridge52 : q11EdgeS002G013082F01AtanSeries.hi = N3.frac (6495621301035711151222730799913677818800541502765988711417022486723277662479654299685768109614496773232659982499345466763738190935223641961794866879798762312787) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_15bb1df1f7c63166
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (6495621300895091957326591167094126421992408612232062381968983640838846440075312752620006199577606539875540762400714459469582963034957722639958387273377157442477 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (6495621300895091957326591167094126421992408612232062381968983640838846440075312752620006199577606539875540762400714459469582963034957722639958387273377157442477 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G013082F01AtanDown * q11EdgeS002G013082F01AtanH0) - ((q11EdgeS002G013082F01AtanDown * q11EdgeS002G013082F01AtanP6) / (13 : Rat))) = q11EdgeS002G013082F01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (6495621301035711151222730799913677818800541502765988711417022486723277662479654299685768109614496773232659982499345466763738190935223641961794866879798762312787 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (6495621301035711151222730799913677818800541502765988711417022486723277662479654299685768109614496773232659982499345466763738190935223641961794866879798762312787 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G013082F01AtanDown * q11EdgeS002G013082F01AtanH0) + ((q11EdgeS002G013082F01AtanDown * q11EdgeS002G013082F01AtanP6) / (13 : Rat))) + (q11EdgeS002G013082F01AtanUp - q11EdgeS002G013082F01AtanDown)) = q11EdgeS002G013082F01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_22632bbb87eb0e40 : q11EdgeS002G013082F01AtanShifted.lo = N3.frac (6495621300895091957326591167094126421992408612232062381968983640838846440075312752620006199577606539875540762400714459469582963034957722639958387273377157442477) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G013082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_29f0bd3430a4b824 : q11EdgeS002G013082F01AtanShifted.hi = N3.frac (6495621301035711151222730799913677818800541502765988711417022486723277662479654299685768109614496773232659982499345466763738190935223641961794866879798762312787) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G013082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G013082F01AtanShifted_exact : atanS q11EdgeS002G013082F01AtanReduced = q11EdgeS002G013082F01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G013082F01AtanReduced q11EdgeS002G013082F01AtanRatio q11EdgeS002G013082F01AtanIndex q11EdgeS002G013082F01AtanSeries q11EdgeS002G013082F01AtanShifted
    q11EdgeS002G013082F01AtanIndex_exact q11EdgeS002G013082F01AtanRatio_exact q11EdgeS002G013082F01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G013082F01AtanSeries.lo = N3.frac (6495621300895091957326591167094126421992408612232062381968983640838846440075312752620006199577606539875540762400714459469582963034957722639958387273377157442477) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bb60db634671a69a
  have hBridge5 : q11EdgeS002G013082F01AtanSeries.hi = N3.frac (6495621301035711151222730799913677818800541502765988711417022486723277662479654299685768109614496773232659982499345466763738190935223641961794866879798762312787) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_15bb1df1f7c63166
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (6495621300895091957326591167094126421992408612232062381968983640838846440075312752620006199577606539875540762400714459469582963034957722639958387273377157442477 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (6495621300895091957326591167094126421992408612232062381968983640838846440075312752620006199577606539875540762400714459469582963034957722639958387273377157442477 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G013082F01AtanSeries.lo) = N3.frac (6495621300895091957326591167094126421992408612232062381968983640838846440075312752620006199577606539875540762400714459469582963034957722639958387273377157442477) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (6495621301035711151222730799913677818800541502765988711417022486723277662479654299685768109614496773232659982499345466763738190935223641961794866879798762312787 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (6495621301035711151222730799913677818800541502765988711417022486723277662479654299685768109614496773232659982499345466763738190935223641961794866879798762312787 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G013082F01AtanSeries.hi) = N3.frac (6495621301035711151222730799913677818800541502765988711417022486723277662479654299685768109614496773232659982499345466763738190935223641961794866879798762312787) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G013082F01AtanShifted.lo = N3.frac (6495621300895091957326591167094126421992408612232062381968983640838846440075312752620006199577606539875540762400714459469582963034957722639958387273377157442477) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_22632bbb87eb0e40
  have hBridge17 : q11EdgeS002G013082F01AtanShifted.hi = N3.frac (6495621301035711151222730799913677818800541502765988711417022486723277662479654299685768109614496773232659982499345466763738190935223641961794866879798762312787) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_29f0bd3430a4b824
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (6495621300895091957326591167094126421992408612232062381968983640838846440075312752620006199577606539875540762400714459469582963034957722639958387273377157442477 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (6495621300895091957326591167094126421992408612232062381968983640838846440075312752620006199577606539875540762400714459469582963034957722639958387273377157442477 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G013082F01AtanSeries.lo) = q11EdgeS002G013082F01AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (6495621301035711151222730799913677818800541502765988711417022486723277662479654299685768109614496773232659982499345466763738190935223641961794866879798762312787 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (6495621301035711151222730799913677818800541502765988711417022486723277662479654299685768109614496773232659982499345466763738190935223641961794866879798762312787 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G013082F01AtanSeries.hi) = q11EdgeS002G013082F01AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G013082F01AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_be05a5cea837900b : q11EdgeS002G013082F01AtanPositive.lo = N3.frac (4508380451614117224449360365284198812578808363347031584019095800838611305011446435950688320017606239728780296563642551354966486117626510138973189948705342757972744597063968057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G013082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d66e743013ed4b0c : q11EdgeS002G013082F01AtanPositive.hi = N3.frac (4508380451616799322736355331015266654744498445787798485476458798439582893199995011606879075704886108341580340959711487862506922075856320042071141446356246372429941648320780999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G013082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G013082F01AtanPositive_exact : atanP q11EdgeS002G013082F01AtanMagnitude = q11EdgeS002G013082F01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G013082F01AtanMagnitude q11EdgeS002G013082F01AtanReduced q11EdgeS002G013082F01AtanShifted q11EdgeS002G013082F01AtanPositive
    q11EdgeS002G013082F01AtanReduced_exact q11EdgeS002G013082F01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G013082F01AtanMagnitude = N3.frac (305731693454657205949) (12852051068750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (12852051068750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12852051068749999999 rfl
  have hInt7 : (1 : Int) * 12852051068750000000 < (305731693454657205949 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 292879642385907205948 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G013082F01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G013082F01AtanShifted.lo = N3.frac (6495621300895091957326591167094126421992408612232062381968983640838846440075312752620006199577606539875540762400714459469582963034957722639958387273377157442477) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_22632bbb87eb0e40
  have hBridge24 : q11EdgeS002G013082F01AtanShifted.hi = N3.frac (6495621301035711151222730799913677818800541502765988711417022486723277662479654299685768109614496773232659982499345466763738190935223641961794866879798762312787) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_29f0bd3430a4b824
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (6495621301035711151222730799913677818800541502765988711417022486723277662479654299685768109614496773232659982499345466763738190935223641961794866879798762312787 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4508380451614117224449360365284198812578808363347031584019095800838611305011446435950688320017606239728780296563642551354966486117626510138973189948705342757972744597063968057 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G013082F01AtanShifted.hi) = N3.frac (4508380451614117224449360365284198812578808363347031584019095800838611305011446435950688320017606239728780296563642551354966486117626510138973189948705342757972744597063968057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (6495621300895091957326591167094126421992408612232062381968983640838846440075312752620006199577606539875540762400714459469582963034957722639958387273377157442477 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4508380451616799322736355331015266654744498445787798485476458798439582893199995011606879075704886108341580340959711487862506922075856320042071141446356246372429941648320780999 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G013082F01AtanShifted.lo) = N3.frac (4508380451616799322736355331015266654744498445787798485476458798439582893199995011606879075704886108341580340959711487862506922075856320042071141446356246372429941648320780999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G013082F01AtanPositive.lo = N3.frac (4508380451614117224449360365284198812578808363347031584019095800838611305011446435950688320017606239728780296563642551354966486117626510138973189948705342757972744597063968057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_be05a5cea837900b
  have hBridge46 : q11EdgeS002G013082F01AtanPositive.hi = N3.frac (4508380451616799322736355331015266654744498445787798485476458798439582893199995011606879075704886108341580340959711487862506922075856320042071141446356246372429941648320780999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d66e743013ed4b0c
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4508380451614117224449360365284198812578808363347031584019095800838611305011446435950688320017606239728780296563642551354966486117626510138973189948705342757972744597063968057 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4508380451614117224449360365284198812578808363347031584019095800838611305011446435950688320017606239728780296563642551354966486117626510138973189948705342757972744597063968057 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G013082F01AtanShifted.hi) = q11EdgeS002G013082F01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4508380451616799322736355331015266654744498445787798485476458798439582893199995011606879075704886108341580340959711487862506922075856320042071141446356246372429941648320780999 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4508380451616799322736355331015266654744498445787798485476458798439582893199995011606879075704886108341580340959711487862506922075856320042071141446356246372429941648320780999 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G013082F01AtanShifted.lo) = q11EdgeS002G013082F01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G013082F01AtanValue_exact : atanI q11EdgeS002G013082F01AtanArgument = q11EdgeS002G013082F01AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G013082F01AtanArgument q11EdgeS002G013082F01AtanMagnitude q11EdgeS002G013082F01AtanPositive q11EdgeS002G013082F01AtanValue
    q11EdgeS002G013082F01AtanMagnitude_exact q11EdgeS002G013082F01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G013082F01AtanArgument = N3.frac (305731693454657205949) (12852051068750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (12852051068750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12852051068749999999 rfl
  have hInt7 : (0 : Int) * 12852051068750000000 ≤ (305731693454657205949 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 305731693454657205949 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G013082F01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G013082F01AtanPositive.lo = N3.frac (4508380451614117224449360365284198812578808363347031584019095800838611305011446435950688320017606239728780296563642551354966486117626510138973189948705342757972744597063968057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_be05a5cea837900b
  have hBridge10 : q11EdgeS002G013082F01AtanPositive.hi = N3.frac (4508380451616799322736355331015266654744498445787798485476458798439582893199995011606879075704886108341580340959711487862506922075856320042071141446356246372429941648320780999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d66e743013ed4b0c
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1680915824160 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4508380451614117224449360365284198812578808363347031584019095800838611305011446435950688320017606239728780296563642551354966486117626510138973189948705342757972744597063968057 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1001580426235692219219421596669069002965958576874557500796364397173366379132877166246122922327133753911593718189652671160451489196418217296800238104769869760112748749737951232 rfl
  have hInt13 : (4508380451614117224449360365284198812578808363347031584019095800838611305011446435950688320017606239728780296563642551354966486117626510138973189948705342757972744597063968057 : Int) * 1099511627776 < ((1680915824160 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1947417172417941991475461001202915073266014242405639568049132796344440558048094140248215103849273301265640095540866196811752337225769933304943432400498968639887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS002G013082F01AtanPositive.lo) = N3.frac (1680915824160) 1099511627776 := root129_rdn_cert (1680915824160 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1680915824162 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4508380451616799322736355331015266654744498445787798485476458798439582893199995011606879075704886108341580340959711487862506922075856320042071141446356246372429941648320780999 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1001581080971113991008279993082836569521236680763336584705921051974539064536490977036402852285914581861183139374111041762188292816503543048298640928615687865878453218101428223 rfl
  have hInt17 : (4508380451616799322736355331015266654744498445787798485476458798439582893199995011606879075704886108341580340959711487862506922075856320042071141446356246372429941648320780999 : Int) * 1099511627776 ≤ (1680915824162 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1947416517682520219686602604789147506710736138516860484139576141543267872644480329457935173890492473316050674356407826210015533605684607553445029576653150534121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS002G013082F01AtanPositive.hi) = N3.frac (1680915824162) 1099511627776 := root129_rup_cert (1680915824162 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G013082F01AtanValue.lo = N3.frac (52528619505) (34359738368) := rfl
  have hBridge20 : q11EdgeS002G013082F01AtanValue.hi = N3.frac (840457912081) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1680915824160 : Int) * 34359738368 = (52528619505 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G013082F01AtanPositive.lo) = q11EdgeS002G013082F01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1680915824162 : Int) * 549755813888 = (840457912081 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G013082F01AtanPositive.hi) = q11EdgeS002G013082F01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G013082F01 : EV := ⟨⟨((1816724310005 : Rat) / 1099511627776), ((1816724310011 : Rat) / 1099511627776)⟩, ⟨((373870597883 : Rat) / 274877906944), ((1495482391533 : Rat) / 1099511627776)⟩, ⟨((52528619505 : Rat) / 34359738368), ((840457912081 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS002G013082F01AtU_exact : edge q11EdgeS002G013082F01U q11EdgeS002G013082Y = q11EdgeS002G013082F01 := by
  refine q11Edge082_exact q11EdgeS002G013082F01U q11EdgeS002G013082Y q11EdgeS002G013082F01LogArgument q11EdgeS002G013082F01AtanArgument q11EdgeS002G013082F01LogValue q11EdgeS002G013082F01AtanValue q11EdgeS002G013082F01
    q11EdgeS002G013082F01LogArgument_exact q11EdgeS002G013082F01AtanArgument_exact q11EdgeS002G013082F01LogValue_exact q11EdgeS002G013082F01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G013082F01U = N3.frac (305731693454657205949) (78528165991004005000) := rfl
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
  have hInt18 : (0 : Int) * 78528165991004005000 ≤ (305731693454657205949 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 305731693454657205949 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G013082F01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (15705633198200801 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15705633198200800 rfl
  have hInt22 : (0 : Int) * 15705633198200801 ≤ (2570410213750000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2570410213750000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G013082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G013082F01LogValue.lo = N3.frac (373870597883) (137438953472) := rfl
  have hBridge25 : q11EdgeS002G013082F01LogValue.hi = N3.frac (1495482391533) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (373870597883 : Int) * (274877906944 : Int) = (373870597883 : Int) * 2 * 137438953472 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G013082F01LogValue.lo) = N3.frac (373870597883) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1495482391533 : Int) * (1099511627776 : Int) = (1495482391533 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G013082F01LogValue.hi) = N3.frac (1495482391533) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G013082F01AtanValue.lo = N3.frac (52528619505) (34359738368) := rfl
  have hBridge37 : q11EdgeS002G013082F01AtanValue.hi = N3.frac (840457912081) (549755813888) := rfl
  have hInt38 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((373870597883 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (98992690939 : Int) * 274877906944 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G013082F01LogValue.lo) - (1 : Rat)) = N3.frac (98992690939) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (78528165991004005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1269744582574010848677724160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (305731693454657205949 : Int) * (98992690939 : Int) * (1269744582574010848677724160000 : Int) = (1780306061200821764629331129183 : Int) * 78528165991004005000 * 274877906944 := rfl
  have hBridge47 : (q11EdgeS002G013082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G013082F01LogValue.lo) - (1 : Rat))) = N3.frac (1780306061200821764629331129183) (1269744582574010848677724160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (15705633198200801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (33727590474622163168002048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (2570410213750000 : Int) * (52528619505 : Int) * (33727590474622163168002048 : Int) = (8438756255614966824609375 : Int) * 15705633198200801 * 34359738368 := rfl
  have hBridge52 : (q11EdgeS002G013082Y * q11EdgeS002G013082F01AtanValue.lo) = N3.frac (8438756255614966824609375) (33727590474622163168002048) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1269744582574010848677724160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (33727590474622163168002048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (21585657903758184427521310720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((1780306061200821764629331129183 : Int) * 33727590474622163168002048 + (8438756255614966824609375 : Int) * 1269744582574010848677724160000) * (21585657903758184427521310720000 : Int) = (35666007044007548766448629196111 : Int) * 1269744582574010848677724160000 * 33727590474622163168002048 := rfl
  have hBridge57 : ((q11EdgeS002G013082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G013082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS002G013082Y * q11EdgeS002G013082F01AtanValue.lo)) = N3.frac (35666007044007548766448629196111) (21585657903758184427521310720000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1495482391533 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (395970763757 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G013082F01LogValue.hi) - (1 : Rat)) = N3.frac (395970763757) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (78528165991004005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (86342631615032737710085242880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (305731693454657205949 : Int) * (395970763757 : Int) * (86342631615032737710085242880000 : Int) = (121060812161961611688249173990393 : Int) * 78528165991004005000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS002G013082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G013082F01LogValue.hi) - (1 : Rat))) = N3.frac (121060812161961611688249173990393) (86342631615032737710085242880000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (15705633198200801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (539641447593954610688032768 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (2570410213750000 : Int) * (840457912081 : Int) * (539641447593954610688032768 : Int) = (135020100090000119832109375 : Int) * 15705633198200801 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS002G013082Y * q11EdgeS002G013082F01AtanValue.hi) = N3.frac (135020100090000119832109375) (539641447593954610688032768) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (86342631615032737710085242880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (539641447593954610688032768 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (86342631615032737710085242880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((121060812161961611688249173990393 : Int) * 539641447593954610688032768 + (135020100090000119832109375 : Int) * 86342631615032737710085242880000) * (86342631615032737710085242880000 : Int) = (142664028176361630861386673990393 : Int) * 86342631615032737710085242880000 * 539641447593954610688032768 := rfl
  have hBridge77 : ((q11EdgeS002G013082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G013082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS002G013082Y * q11EdgeS002G013082F01AtanValue.hi)) = N3.frac (142664028176361630861386673990393) (86342631615032737710085242880000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (21585657903758184427521310720000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (1816724310005 : Int) * 21585657903758184427521310720000 ≤ (35666007044007548766448629196111 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 17959710169443991874634185179136 rfl
  have hInt80 : (35666007044007548766448629196111 : Int) * 1099511627776 < ((1816724310005 : Int)+1) * 21585657903758184427521310720000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3625947734314192552887125540863 rfl
  have hBridge81 : (rdn ((q11EdgeS002G013082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G013082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS002G013082Y * q11EdgeS002G013082F01AtanValue.lo))) = N3.frac (1816724310005) 1099511627776 := root129_rdn_cert (1816724310005 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (86342631615032737710085242880000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((1816724310011 : Int)-1) * 86342631615032737710085242880000 < (142664028176361630861386673990393 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4543193717378654280383587155967 rfl
  have hInt84 : (142664028176361630861386673990393 : Int) * 1099511627776 ≤ (1816724310011 : Int) * 86342631615032737710085242880000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 81799437897654083429701655724032 rfl
  have hBridge85 : (rup ((q11EdgeS002G013082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G013082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS002G013082Y * q11EdgeS002G013082F01AtanValue.hi))) = N3.frac (1816724310011) 1099511627776 := root129_rup_cert (1816724310011 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G013082F01.g.lo = N3.frac (1816724310005) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1816724310005 : Int) * 1099511627776 = (1816724310005 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G013082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G013082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS002G013082Y * q11EdgeS002G013082F01AtanValue.lo))) = q11EdgeS002G013082F01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G013082F01.g.hi = N3.frac (1816724310011) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1816724310011 : Int) * 1099511627776 = (1816724310011 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G013082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G013082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS002G013082Y * q11EdgeS002G013082F01AtanValue.hi))) = q11EdgeS002G013082F01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G013082F01.l.lo = N3.frac (373870597883) (274877906944) := rfl
  have hInt97 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (373870597883 : Int) * 274877906944 = (373870597883 : Int) * 274877906944 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G013082F01LogValue.lo) = q11EdgeS002G013082F01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G013082F01.l.hi = N3.frac (1495482391533) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1495482391533 : Int) * 1099511627776 = (1495482391533 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G013082F01LogValue.hi) = q11EdgeS002G013082F01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G013082F01.a.lo = N3.frac (52528619505) (34359738368) := rfl
  have hInt107 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (52528619505 : Int) * 34359738368 = (52528619505 : Int) * 34359738368 := rfl
  have hBridge110 : q11EdgeS002G013082F01AtanValue.lo = q11EdgeS002G013082F01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G013082F01.a.hi = N3.frac (840457912081) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (840457912081 : Int) * 549755813888 = (840457912081 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS002G013082F01AtanValue.hi = q11EdgeS002G013082F01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G013082F01_exact : edge (q11EdgeS002G013082X + frequencyEdge 1) q11EdgeS002G013082Y = q11EdgeS002G013082F01 := by
  rw [q11EdgeS002G013082F01U_exact]
  exact q11EdgeS002G013082F01AtU_exact

end Li2Lean.P0.Q11Data
end
