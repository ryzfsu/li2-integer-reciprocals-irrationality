/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S002G023.Coordinates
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
def q11EdgeS002G023082P01U : Rat := ((5070190928274948953167 : Rat) / 2515820776323402602500)
def q11EdgeS002G023082P01LogArgument : Rat := ((25914250381955477529522062464799629159329889 : Rat) / 6329354178580488148868528323303773006250000)
def q11EdgeS002G023082P01AtanArgument : Rat := ((5070190928274948953167 : Rat) / 455427637275000000000)
theorem q11EdgeS002G023082P01U_exact : q11EdgeS002G023082X - pinnedEdge 1 = q11EdgeS002G023082P01U := by
  have hBridge1 : q11EdgeS002G023082X = N3.frac (12027247438792449858209) (5031641552646805205000) := rfl
  have hBridge2 : pinnedEdge 1 = N3.frac (12) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5031641552646805205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2515820776323402602500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12027247438792449858209 : Int) * 32 - (12 : Int) * 5031641552646805205000) * (2515820776323402602500 : Int) = (5070190928274948953167 : Int) * 5031641552646805205000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G023082X - pinnedEdge 1) = N3.frac (5070190928274948953167) (2515820776323402602500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G023082P01U = N3.frac (5070190928274948953167) (2515820776323402602500) := rfl
  have hInt9 : (2515820776323402602500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2515820776323402602500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (5070190928274948953167 : Int) * 2515820776323402602500 = (5070190928274948953167 : Int) * 2515820776323402602500 := rfl
  have hBridge12 : (q11EdgeS002G023082X - pinnedEdge 1) = q11EdgeS002G023082P01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G023082P01LogArgument_exact : q11EdgeS002G023082P01U ^ 2 + q11EdgeS002G023082Y ^ 2 = q11EdgeS002G023082P01LogArgument := by
  have hBridge1 : q11EdgeS002G023082P01U = N3.frac (5070190928274948953167) (2515820776323402602500) := rfl
  have hInt2 : (2515820776323402602500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2515820776323402602500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6329354178580488148868528323303773006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5070190928274948953167 : Int) * (5070190928274948953167 : Int) * (6329354178580488148868528323303773006250000 : Int) = (25706836049161588560096437464799629159329889 : Int) * 2515820776323402602500 * 2515820776323402602500 := rfl
  have hBridge6 : (q11EdgeS002G023082P01U * q11EdgeS002G023082P01U) = N3.frac (25706836049161588560096437464799629159329889) (6329354178580488148868528323303773006250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G023082P01U ^ 2) = (q11EdgeS002G023082P01U * q11EdgeS002G023082P01U) := pow_two q11EdgeS002G023082P01U
  have hBridge8 : (q11EdgeS002G023082P01U ^ 2) = N3.frac (25706836049161588560096437464799629159329889) (6329354178580488148868528323303773006250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G023082Y = N3.frac (182171054910000000) (1006328310529361041) := rfl
  have hInt10 : (1006328310529361041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1006328310529361041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1012696668572878103818964531728603681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (182171054910000000 : Int) * (182171054910000000 : Int) * (1012696668572878103818964531728603681 : Int) = (33186293247022235108100000000000000 : Int) * 1006328310529361041 * 1006328310529361041 := rfl
  have hBridge14 : (q11EdgeS002G023082Y * q11EdgeS002G023082Y) = N3.frac (33186293247022235108100000000000000) (1012696668572878103818964531728603681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G023082Y ^ 2) = (q11EdgeS002G023082Y * q11EdgeS002G023082Y) := pow_two q11EdgeS002G023082Y
  have hBridge16 : (q11EdgeS002G023082Y ^ 2) = N3.frac (33186293247022235108100000000000000) (1012696668572878103818964531728603681) := hBridge15.trans hBridge14
  have hInt17 : (6329354178580488148868528323303773006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1012696668572878103818964531728603681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6329354178580488148868528323303773006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((25706836049161588560096437464799629159329889 : Int) * 1012696668572878103818964531728603681 + (33186293247022235108100000000000000 : Int) * 6329354178580488148868528323303773006250000) * (6329354178580488148868528323303773006250000 : Int) = (25914250381955477529522062464799629159329889 : Int) * 6329354178580488148868528323303773006250000 * 1012696668572878103818964531728603681 := rfl
  have hBridge21 : ((q11EdgeS002G023082P01U ^ 2) + (q11EdgeS002G023082Y ^ 2)) = N3.frac (25914250381955477529522062464799629159329889) (6329354178580488148868528323303773006250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G023082P01LogArgument = N3.frac (25914250381955477529522062464799629159329889) (6329354178580488148868528323303773006250000) := rfl
  have hInt23 : (6329354178580488148868528323303773006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6329354178580488148868528323303773006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (25914250381955477529522062464799629159329889 : Int) * 6329354178580488148868528323303773006250000 = (25914250381955477529522062464799629159329889 : Int) * 6329354178580488148868528323303773006250000 := rfl
  have hBridge26 : ((q11EdgeS002G023082P01U ^ 2) + (q11EdgeS002G023082Y ^ 2)) = q11EdgeS002G023082P01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G023082P01AtanArgument_exact : q11EdgeS002G023082P01U / q11EdgeS002G023082Y = q11EdgeS002G023082P01AtanArgument := by
  have hBridge1 : q11EdgeS002G023082P01U = N3.frac (5070190928274948953167) (2515820776323402602500) := rfl
  have hBridge2 : q11EdgeS002G023082Y = N3.frac (182171054910000000) (1006328310529361041) := rfl
  have hInt3 : (2515820776323402602500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1006328310529361041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (455427637275000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (182171054910000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (5070190928274948953167 : Int) * 1006328310529361041 * (455427637275000000000 : Int) = (5070190928274948953167 : Int) * 2515820776323402602500 * (182171054910000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G023082P01U / q11EdgeS002G023082Y) = N3.frac (5070190928274948953167) (455427637275000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G023082P01AtanArgument = N3.frac (5070190928274948953167) (455427637275000000000) := rfl
  have hInt10 : (455427637275000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (455427637275000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5070190928274948953167 : Int) * 455427637275000000000 = (5070190928274948953167 : Int) * 455427637275000000000 := rfl
  have hBridge13 : (q11EdgeS002G023082P01U / q11EdgeS002G023082Y) = q11EdgeS002G023082P01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G023082P01LogK : Int := 2
def q11EdgeS002G023082P01LogDown : Rat := ((1125431553367 : Rat) / 1099511627776)
def q11EdgeS002G023082P01LogUp : Rat := ((140678944171 : Rat) / 137438953472)
def q11EdgeS002G023082P01LogY : Rat := ((25919925591 : Rat) / 2224943181143)
theorem q11EdgeS002G023082P01LogK_exact : logRed q11EdgeS002G023082P01LogArgument = q11EdgeS002G023082P01LogK := by
  have hBridge1 : q11EdgeS002G023082P01LogArgument = N3.frac (25914250381955477529522062464799629159329889) (6329354178580488148868528323303773006250000) := rfl
  have hInt2 : (6329354178580488148868528323303773006250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (1060618980825420643502839580930149068279009 : Int) * 25914250381955477529522062464799629159329889 + (-4342488199187582779746944572686047736077588 : Int) * 6329354178580488148868528323303773006250000 = 1 := rfl
  have hBridge4 : q11EdgeS002G023082P01LogArgument.num = (25914250381955477529522062464799629159329889 : Int) ∧ q11EdgeS002G023082P01LogArgument.den = (6329354178580488148868528323303773006250000 : Nat) := N3.canonical hInt2 (1060618980825420643502839580930149068279009) (-4342488199187582779746944572686047736077588) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 144 ≤ 25914250381955477529522062464799629159329889 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (25914250381955477529522062464799629159329889 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 25914250381955477529522062464799629159329889 = 144 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 142 ≤ 6329354178580488148868528323303773006250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (6329354178580488148868528323303773006250000 : Nat) < 2 ^ (142 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 6329354178580488148868528323303773006250000 = 142 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (6329354178580488148868528323303773006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25317416714321952595474113293215092025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (25914250381955477529522062464799629159329889 : Int) * 1 * (25317416714321952595474113293215092025000000 : Int) = (25914250381955477529522062464799629159329889 : Int) * 6329354178580488148868528323303773006250000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS002G023082P01LogArgument / pow2z (2 : Int)) = N3.frac (25914250381955477529522062464799629159329889) (25317416714321952595474113293215092025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (25317416714321952595474113293215092025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25317416714321952595474113293215092024999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (25914250381955477529522062464799629159329889 : Int) * 3 ≤ (4 : Int) * 25317416714321952595474113293215092025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 23526915711421377793330265778461480622010333 rfl
  have hBridge42 : (q11EdgeS002G023082P01LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (25317416714321952595474113293215092025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25317416714321952595474113293215092024999999 rfl
  have hInt45 : (2 : Int) * 25317416714321952595474113293215092025000000 ≤ (25914250381955477529522062464799629159329889 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 27107917717222527397617960807968703427989667 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G023082P01LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (144 : Int) - 142 = 2 := rfl
  have he : (Nat.log2 q11EdgeS002G023082P01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G023082P01LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 25914250381955477529522062464799629159329889 : Int) - (Nat.log2 6329354178580488148868528323303773006250000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G023082P01LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS002G023082P01LogDown_exact : rdn (q11EdgeS002G023082P01LogArgument / pow2z q11EdgeS002G023082P01LogK) = q11EdgeS002G023082P01LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G023082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G023082P01LogK]
  have hBridge8 : pow2z q11EdgeS002G023082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G023082P01LogArgument = N3.frac (25914250381955477529522062464799629159329889) (6329354178580488148868528323303773006250000) := rfl
  have hInt10 : (6329354178580488148868528323303773006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (25317416714321952595474113293215092025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (25914250381955477529522062464799629159329889 : Int) * 1 * (25317416714321952595474113293215092025000000 : Int) = (25914250381955477529522062464799629159329889 : Int) * 6329354178580488148868528323303773006250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G023082P01LogArgument / pow2z q11EdgeS002G023082P01LogK) = N3.frac (25914250381955477529522062464799629159329889) (25317416714321952595474113293215092025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (25317416714321952595474113293215092025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1125431553367 : Int) * 25317416714321952595474113293215092025000000 ≤ (25914250381955477529522062464799629159329889 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19692450771225298556585999312357113584396864 rfl
  have hInt18 : (25914250381955477529522062464799629159329889 : Int) * 1099511627776 < ((1125431553367 : Int)+1) * 25317416714321952595474113293215092025000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5624965943096654038888113980857978440603135 rfl
  have hBridge19 : (rdn (q11EdgeS002G023082P01LogArgument / pow2z q11EdgeS002G023082P01LogK)) = N3.frac (1125431553367) 1099511627776 := root129_rdn_cert (1125431553367 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G023082P01LogDown = N3.frac (1125431553367) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1125431553367 : Int) * 1099511627776 = (1125431553367 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G023082P01LogArgument / pow2z q11EdgeS002G023082P01LogK)) = q11EdgeS002G023082P01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G023082P01LogUp_exact : rup (q11EdgeS002G023082P01LogArgument / pow2z q11EdgeS002G023082P01LogK) = q11EdgeS002G023082P01LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G023082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G023082P01LogK]
  have hBridge8 : pow2z q11EdgeS002G023082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G023082P01LogArgument = N3.frac (25914250381955477529522062464799629159329889) (6329354178580488148868528323303773006250000) := rfl
  have hInt10 : (6329354178580488148868528323303773006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (25317416714321952595474113293215092025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (25914250381955477529522062464799629159329889 : Int) * 1 * (25317416714321952595474113293215092025000000 : Int) = (25914250381955477529522062464799629159329889 : Int) * 6329354178580488148868528323303773006250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G023082P01LogArgument / pow2z q11EdgeS002G023082P01LogK) = N3.frac (25914250381955477529522062464799629159329889) (25317416714321952595474113293215092025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (25317416714321952595474113293215092025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1125431553368 : Int)-1) * 25317416714321952595474113293215092025000000 < (25914250381955477529522062464799629159329889 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19692450771225298556585999312357113584396863 rfl
  have hInt18 : (25914250381955477529522062464799629159329889 : Int) * 1099511627776 ≤ (1125431553368 : Int) * 25317416714321952595474113293215092025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5624965943096654038888113980857978440603136 rfl
  have hBridge19 : (rup (q11EdgeS002G023082P01LogArgument / pow2z q11EdgeS002G023082P01LogK)) = N3.frac (1125431553368) 1099511627776 := root129_rup_cert (1125431553368 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G023082P01LogUp = N3.frac (140678944171) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1125431553368 : Int) * 137438953472 = (140678944171 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G023082P01LogArgument / pow2z q11EdgeS002G023082P01LogK)) = q11EdgeS002G023082P01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G023082P01LogY_exact : logCoordinate q11EdgeS002G023082P01LogDown = q11EdgeS002G023082P01LogY := by
  have hBridge1 : q11EdgeS002G023082P01LogDown = N3.frac (1125431553367) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1125431553367 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (25919925591 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS002G023082P01LogDown - (1 : Rat)) = N3.frac (25919925591) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1125431553367 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2224943181143 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS002G023082P01LogDown + (1 : Rat)) = N3.frac (2224943181143) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2224943181143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2224943181143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (25919925591 : Int) * 1099511627776 * (2224943181143 : Int) = (25919925591 : Int) * 1099511627776 * (2224943181143 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G023082P01LogDown - (1 : Rat)) / (q11EdgeS002G023082P01LogDown + (1 : Rat))) = N3.frac (25919925591) (2224943181143) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G023082P01LogDown = ((q11EdgeS002G023082P01LogDown - (1 : Rat)) / (q11EdgeS002G023082P01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G023082P01LogDown = N3.frac (25919925591) (2224943181143) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G023082P01LogY = N3.frac (25919925591) (2224943181143) := rfl
  have hInt23 : (2224943181143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2224943181143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (25919925591 : Int) * 2224943181143 = (25919925591 : Int) * 2224943181143 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G023082P01LogDown = q11EdgeS002G023082P01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G023082P01LogH0 : Rat := ((163520266159843649549828065506746707117717725202081249226062912430632601848467821683146684099481814967235955404218278615420884 : Rat) / 163512868477133747969832186902648796494641560776879613110777416450716297606545150996623197836664010374520490024885456322398695)
def q11EdgeS002G023082P01LogH1 : Rat := ((33033109279443665263088612419078571436840971929776325720344730591099612478969280070467646457415963607 : Rat) / 99091258120542044573225036918126628549357063998920704740838856401060450193977457091793468039636168165)
def q11EdgeS002G023082P01LogH2 : Rat := ((1334591445126672622499108817697256582802861374691410047574935602724435439264 : Rat) / 6672310345670320716972677104519282235857389071768104048767605426351422226695)
def q11EdgeS002G023082P01LogH3 : Rat := ((269596487503356830788628105798297227031758974735895 : Rat) / 1886976207710317369719755620514939766182201116279277)
def q11EdgeS002G023082P01LogH4 : Rat := ((54460140335345844408944468 : Rat) / 490086843772158518567858451)
def q11EdgeS002G023082P01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G023082P01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G023082P01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G023082P01LogP1 : Rat := ((671842542642976699281 : Rat) / 4950372159314732510786449)
def q11EdgeS002G023082P01LogP2 : Rat := ((451372402104979964596852260422289505916961 : Rat) / 24506184515718407398957865201492724236132482029601)
def q11EdgeS002G023082P01LogP3 : Rat := ((303251182309077827525815541929677277363902656870353903054405041 : Rat) / 121314733557642194854048674627623313379225255850329164523047371388207676849)
def q11EdgeS002G023082P01LogP4 : Rat := ((203737045382019721574933125818633051231397573249321197678779517171311039429427475521 : Rat) / 600553079518436633777121435867434112420345842417701240853568826673093637539257315707839200240219201)
def q11EdgeS002G023082P01LogP5 : Rat := ((136879214600023663798029659013493384251690936152552937423477696031193631050289218718401938132065005800401 : Rat) / 2972961245038795417633312489139069027175301105034174783832316662740296320119002745393149051575709279536736182270644660407249)
def q11EdgeS002G023082P01LogP6 : Rat := ((91961279571853557149920500676368169959676713190373329538469586968069069889295953046269415464351644401414480557409954486211681 : Rat) / 14717264578161717267470595344548783508031212910560186017569511575948629717476481303709071107673392626014846329482102332898299178479228322497610568801)
theorem q11EdgeS002G023082P01LogH6_exact : hsum (q11EdgeS002G023082P01LogY ^ 2) 6 0 = q11EdgeS002G023082P01LogH6 := by
  have hBridge1 : q11EdgeS002G023082P01LogY = N3.frac (25919925591) (2224943181143) := rfl
  have hInt2 : (2224943181143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2224943181143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4950372159314732510786449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (25919925591 : Int) * (25919925591 : Int) * (4950372159314732510786449 : Int) = (671842542642976699281 : Int) * 2224943181143 * 2224943181143 := rfl
  have hBridge6 : (q11EdgeS002G023082P01LogY * q11EdgeS002G023082P01LogY) = N3.frac (671842542642976699281) (4950372159314732510786449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G023082P01LogY ^ 2) = (q11EdgeS002G023082P01LogY * q11EdgeS002G023082P01LogY) := pow_two q11EdgeS002G023082P01LogY
  have hBridge8 : (q11EdgeS002G023082P01LogY ^ 2) = N3.frac (671842542642976699281) (4950372159314732510786449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G023082P01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G023082P01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G023082P01LogH5_exact : hsum (q11EdgeS002G023082P01LogY ^ 2) 5 1 = q11EdgeS002G023082P01LogH5 := by
  have hBridge1 : q11EdgeS002G023082P01LogY = N3.frac (25919925591) (2224943181143) := rfl
  have hInt2 : (2224943181143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2224943181143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4950372159314732510786449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (25919925591 : Int) * (25919925591 : Int) * (4950372159314732510786449 : Int) = (671842542642976699281 : Int) * 2224943181143 * 2224943181143 := rfl
  have hBridge6 : (q11EdgeS002G023082P01LogY * q11EdgeS002G023082P01LogY) = N3.frac (671842542642976699281) (4950372159314732510786449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G023082P01LogY ^ 2) = (q11EdgeS002G023082P01LogY * q11EdgeS002G023082P01LogY) := pow_two q11EdgeS002G023082P01LogY
  have hBridge8 : (q11EdgeS002G023082P01LogY ^ 2) = N3.frac (671842542642976699281) (4950372159314732510786449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G023082P01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G023082P01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4950372159314732510786449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (671842542642976699281 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4950372159314732510786449 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G023082P01LogY ^ 2) * q11EdgeS002G023082P01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G023082P01LogY ^ 2) * q11EdgeS002G023082P01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G023082P01LogY ^ 2) * q11EdgeS002G023082P01LogH6)) = q11EdgeS002G023082P01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G023082P01LogY ^ 2) 5 0 q11EdgeS002G023082P01LogH6 q11EdgeS002G023082P01LogH5 q11EdgeS002G023082P01LogH6_exact hBridge32
theorem q11EdgeS002G023082P01LogH4_exact : hsum (q11EdgeS002G023082P01LogY ^ 2) 4 2 = q11EdgeS002G023082P01LogH4 := by
  have hBridge1 : q11EdgeS002G023082P01LogY = N3.frac (25919925591) (2224943181143) := rfl
  have hInt2 : (2224943181143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2224943181143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4950372159314732510786449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (25919925591 : Int) * (25919925591 : Int) * (4950372159314732510786449 : Int) = (671842542642976699281 : Int) * 2224943181143 * 2224943181143 := rfl
  have hBridge6 : (q11EdgeS002G023082P01LogY * q11EdgeS002G023082P01LogY) = N3.frac (671842542642976699281) (4950372159314732510786449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G023082P01LogY ^ 2) = (q11EdgeS002G023082P01LogY * q11EdgeS002G023082P01LogY) := pow_two q11EdgeS002G023082P01LogY
  have hBridge8 : (q11EdgeS002G023082P01LogY ^ 2) = N3.frac (671842542642976699281) (4950372159314732510786449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G023082P01LogH4 = N3.frac (54460140335345844408944468) (490086843772158518567858451) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G023082P01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4950372159314732510786449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (54454093752462057618650939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (671842542642976699281 : Int) * (1 : Int) * (54454093752462057618650939 : Int) = (671842542642976699281 : Int) * 4950372159314732510786449 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G023082P01LogY ^ 2) * q11EdgeS002G023082P01LogH5) = N3.frac (671842542642976699281) (54454093752462057618650939) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (54454093752462057618650939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (490086843772158518567858451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 54454093752462057618650939 + (671842542642976699281 : Int) * 9) * (490086843772158518567858451 : Int) = (54460140335345844408944468 : Int) * 9 * 54454093752462057618650939 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G023082P01LogY ^ 2) * q11EdgeS002G023082P01LogH5)) = N3.frac (54460140335345844408944468) (490086843772158518567858451) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (490086843772158518567858451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (490086843772158518567858451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (54460140335345844408944468 : Int) * 490086843772158518567858451 = (54460140335345844408944468 : Int) * 490086843772158518567858451 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G023082P01LogY ^ 2) * q11EdgeS002G023082P01LogH5)) = q11EdgeS002G023082P01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G023082P01LogY ^ 2) 4 1 q11EdgeS002G023082P01LogH5 q11EdgeS002G023082P01LogH4 q11EdgeS002G023082P01LogH5_exact hBridge32
theorem q11EdgeS002G023082P01LogH3_exact : hsum (q11EdgeS002G023082P01LogY ^ 2) 3 3 = q11EdgeS002G023082P01LogH3 := by
  have hBridge1 : q11EdgeS002G023082P01LogY = N3.frac (25919925591) (2224943181143) := rfl
  have hInt2 : (2224943181143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2224943181143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4950372159314732510786449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (25919925591 : Int) * (25919925591 : Int) * (4950372159314732510786449 : Int) = (671842542642976699281 : Int) * 2224943181143 * 2224943181143 := rfl
  have hBridge6 : (q11EdgeS002G023082P01LogY * q11EdgeS002G023082P01LogY) = N3.frac (671842542642976699281) (4950372159314732510786449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G023082P01LogY ^ 2) = (q11EdgeS002G023082P01LogY * q11EdgeS002G023082P01LogY) := pow_two q11EdgeS002G023082P01LogY
  have hBridge8 : (q11EdgeS002G023082P01LogY ^ 2) = N3.frac (671842542642976699281) (4950372159314732510786449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G023082P01LogH3 = N3.frac (269596487503356830788628105798297227031758974735895) (1886976207710317369719755620514939766182201116279277) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G023082P01LogH4 = N3.frac (54460140335345844408944468) (490086843772158518567858451) := rfl
  have hInt19 : (4950372159314732510786449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (490086843772158518567858451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (269568029672902481388536517216419966597457302325611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (671842542642976699281 : Int) * (54460140335345844408944468 : Int) * (269568029672902481388536517216419966597457302325611 : Int) = (4065404350621342870226940268180062043096058612 : Int) * 4950372159314732510786449 * 490086843772158518567858451 := rfl
  have hBridge23 : ((q11EdgeS002G023082P01LogY ^ 2) * q11EdgeS002G023082P01LogH4) = N3.frac (4065404350621342870226940268180062043096058612) (269568029672902481388536517216419966597457302325611) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (269568029672902481388536517216419966597457302325611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1886976207710317369719755620514939766182201116279277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 269568029672902481388536517216419966597457302325611 + (4065404350621342870226940268180062043096058612 : Int) * 7) * (1886976207710317369719755620514939766182201116279277 : Int) = (269596487503356830788628105798297227031758974735895 : Int) * 7 * 269568029672902481388536517216419966597457302325611 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G023082P01LogY ^ 2) * q11EdgeS002G023082P01LogH4)) = N3.frac (269596487503356830788628105798297227031758974735895) (1886976207710317369719755620514939766182201116279277) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1886976207710317369719755620514939766182201116279277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1886976207710317369719755620514939766182201116279277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (269596487503356830788628105798297227031758974735895 : Int) * 1886976207710317369719755620514939766182201116279277 = (269596487503356830788628105798297227031758974735895 : Int) * 1886976207710317369719755620514939766182201116279277 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G023082P01LogY ^ 2) * q11EdgeS002G023082P01LogH4)) = q11EdgeS002G023082P01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G023082P01LogY ^ 2) 3 2 q11EdgeS002G023082P01LogH4 q11EdgeS002G023082P01LogH3 q11EdgeS002G023082P01LogH4_exact hBridge32
theorem q11EdgeS002G023082P01LogH2_exact : hsum (q11EdgeS002G023082P01LogY ^ 2) 2 4 = q11EdgeS002G023082P01LogH2 := by
  have hBridge1 : q11EdgeS002G023082P01LogY = N3.frac (25919925591) (2224943181143) := rfl
  have hInt2 : (2224943181143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2224943181143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4950372159314732510786449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (25919925591 : Int) * (25919925591 : Int) * (4950372159314732510786449 : Int) = (671842542642976699281 : Int) * 2224943181143 * 2224943181143 := rfl
  have hBridge6 : (q11EdgeS002G023082P01LogY * q11EdgeS002G023082P01LogY) = N3.frac (671842542642976699281) (4950372159314732510786449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G023082P01LogY ^ 2) = (q11EdgeS002G023082P01LogY * q11EdgeS002G023082P01LogY) := pow_two q11EdgeS002G023082P01LogY
  have hBridge8 : (q11EdgeS002G023082P01LogY ^ 2) = N3.frac (671842542642976699281) (4950372159314732510786449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G023082P01LogH2 = N3.frac (1334591445126672622499108817697256582802861374691410047574935602724435439264) (6672310345670320716972677104519282235857389071768104048767605426351422226695) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G023082P01LogH3 = N3.frac (269596487503356830788628105798297227031758974735895) (1886976207710317369719755620514939766182201116279277) := rfl
  have hInt19 : (4950372159314732510786449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1886976207710317369719755620514939766182201116279277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1334462069134064143394535420903856447171477814353620809753521085270284445339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (671842542642976699281 : Int) * (269596487503356830788628105798297227031758974735895 : Int) * (1334462069134064143394535420903856447171477814353620809753521085270284445339 : Int) = (25875198521695820914679358680027126276712067557847564282903490830198785 : Int) * 4950372159314732510786449 * 1886976207710317369719755620514939766182201116279277 := rfl
  have hBridge23 : ((q11EdgeS002G023082P01LogY ^ 2) * q11EdgeS002G023082P01LogH3) = N3.frac (25875198521695820914679358680027126276712067557847564282903490830198785) (1334462069134064143394535420903856447171477814353620809753521085270284445339) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1334462069134064143394535420903856447171477814353620809753521085270284445339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (6672310345670320716972677104519282235857389071768104048767605426351422226695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1334462069134064143394535420903856447171477814353620809753521085270284445339 + (25875198521695820914679358680027126276712067557847564282903490830198785 : Int) * 5) * (6672310345670320716972677104519282235857389071768104048767605426351422226695 : Int) = (1334591445126672622499108817697256582802861374691410047574935602724435439264 : Int) * 5 * 1334462069134064143394535420903856447171477814353620809753521085270284445339 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G023082P01LogY ^ 2) * q11EdgeS002G023082P01LogH3)) = N3.frac (1334591445126672622499108817697256582802861374691410047574935602724435439264) (6672310345670320716972677104519282235857389071768104048767605426351422226695) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (6672310345670320716972677104519282235857389071768104048767605426351422226695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6672310345670320716972677104519282235857389071768104048767605426351422226695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1334591445126672622499108817697256582802861374691410047574935602724435439264 : Int) * 6672310345670320716972677104519282235857389071768104048767605426351422226695 = (1334591445126672622499108817697256582802861374691410047574935602724435439264 : Int) * 6672310345670320716972677104519282235857389071768104048767605426351422226695 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G023082P01LogY ^ 2) * q11EdgeS002G023082P01LogH3)) = q11EdgeS002G023082P01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G023082P01LogY ^ 2) 2 3 q11EdgeS002G023082P01LogH3 q11EdgeS002G023082P01LogH2 q11EdgeS002G023082P01LogH3_exact hBridge32
theorem q11EdgeS002G023082P01LogH1_exact : hsum (q11EdgeS002G023082P01LogY ^ 2) 1 5 = q11EdgeS002G023082P01LogH1 := by
  have hBridge1 : q11EdgeS002G023082P01LogY = N3.frac (25919925591) (2224943181143) := rfl
  have hInt2 : (2224943181143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2224943181143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4950372159314732510786449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (25919925591 : Int) * (25919925591 : Int) * (4950372159314732510786449 : Int) = (671842542642976699281 : Int) * 2224943181143 * 2224943181143 := rfl
  have hBridge6 : (q11EdgeS002G023082P01LogY * q11EdgeS002G023082P01LogY) = N3.frac (671842542642976699281) (4950372159314732510786449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G023082P01LogY ^ 2) = (q11EdgeS002G023082P01LogY * q11EdgeS002G023082P01LogY) := pow_two q11EdgeS002G023082P01LogY
  have hBridge8 : (q11EdgeS002G023082P01LogY ^ 2) = N3.frac (671842542642976699281) (4950372159314732510786449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G023082P01LogH1 = N3.frac (33033109279443665263088612419078571436840971929776325720344730591099612478969280070467646457415963607) (99091258120542044573225036918126628549357063998920704740838856401060450193977457091793468039636168165) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G023082P01LogH2 = N3.frac (1334591445126672622499108817697256582802861374691410047574935602724435439264) (6672310345670320716972677104519282235857389071768104048767605426351422226695) := rfl
  have hInt19 : (4950372159314732510786449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (6672310345670320716972677104519282235857389071768104048767605426351422226695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (33030419373514014857741678972708876183119021332973568246946285467020150064659152363931156013212056055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (671842542642976699281 : Int) * (1334591445126672622499108817697256582802861374691410047574935602724435439264 : Int) * (33030419373514014857741678972708876183119021332973568246946285467020150064659152363931156013212056055 : Int) = (896635309883468448977815456565084573983532267585824466148374693154138103375902178830148067969184 : Int) * 4950372159314732510786449 * 6672310345670320716972677104519282235857389071768104048767605426351422226695 := rfl
  have hBridge23 : ((q11EdgeS002G023082P01LogY ^ 2) * q11EdgeS002G023082P01LogH2) = N3.frac (896635309883468448977815456565084573983532267585824466148374693154138103375902178830148067969184) (33030419373514014857741678972708876183119021332973568246946285467020150064659152363931156013212056055) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (33030419373514014857741678972708876183119021332973568246946285467020150064659152363931156013212056055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (99091258120542044573225036918126628549357063998920704740838856401060450193977457091793468039636168165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 33030419373514014857741678972708876183119021332973568246946285467020150064659152363931156013212056055 + (896635309883468448977815456565084573983532267585824466148374693154138103375902178830148067969184 : Int) * 3) * (99091258120542044573225036918126628549357063998920704740838856401060450193977457091793468039636168165 : Int) = (33033109279443665263088612419078571436840971929776325720344730591099612478969280070467646457415963607 : Int) * 3 * 33030419373514014857741678972708876183119021332973568246946285467020150064659152363931156013212056055 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G023082P01LogY ^ 2) * q11EdgeS002G023082P01LogH2)) = N3.frac (33033109279443665263088612419078571436840971929776325720344730591099612478969280070467646457415963607) (99091258120542044573225036918126628549357063998920704740838856401060450193977457091793468039636168165) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (99091258120542044573225036918126628549357063998920704740838856401060450193977457091793468039636168165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (99091258120542044573225036918126628549357063998920704740838856401060450193977457091793468039636168165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (33033109279443665263088612419078571436840971929776325720344730591099612478969280070467646457415963607 : Int) * 99091258120542044573225036918126628549357063998920704740838856401060450193977457091793468039636168165 = (33033109279443665263088612419078571436840971929776325720344730591099612478969280070467646457415963607 : Int) * 99091258120542044573225036918126628549357063998920704740838856401060450193977457091793468039636168165 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G023082P01LogY ^ 2) * q11EdgeS002G023082P01LogH2)) = q11EdgeS002G023082P01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G023082P01LogY ^ 2) 1 4 q11EdgeS002G023082P01LogH2 q11EdgeS002G023082P01LogH1 q11EdgeS002G023082P01LogH2_exact hBridge32
theorem q11EdgeS002G023082P01LogH0_exact : hsum (q11EdgeS002G023082P01LogY ^ 2) 0 6 = q11EdgeS002G023082P01LogH0 := by
  have hBridge1 : q11EdgeS002G023082P01LogY = N3.frac (25919925591) (2224943181143) := rfl
  have hInt2 : (2224943181143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2224943181143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4950372159314732510786449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (25919925591 : Int) * (25919925591 : Int) * (4950372159314732510786449 : Int) = (671842542642976699281 : Int) * 2224943181143 * 2224943181143 := rfl
  have hBridge6 : (q11EdgeS002G023082P01LogY * q11EdgeS002G023082P01LogY) = N3.frac (671842542642976699281) (4950372159314732510786449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G023082P01LogY ^ 2) = (q11EdgeS002G023082P01LogY * q11EdgeS002G023082P01LogY) := pow_two q11EdgeS002G023082P01LogY
  have hBridge8 : (q11EdgeS002G023082P01LogY ^ 2) = N3.frac (671842542642976699281) (4950372159314732510786449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G023082P01LogH0 = N3.frac (163520266159843649549828065506746707117717725202081249226062912430632601848467821683146684099481814967235955404218278615420884) (163512868477133747969832186902648796494641560776879613110777416450716297606545150996623197836664010374520490024885456322398695) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G023082P01LogH1 = N3.frac (33033109279443665263088612419078571436840971929776325720344730591099612478969280070467646457415963607) (99091258120542044573225036918126628549357063998920704740838856401060450193977457091793468039636168165) := rfl
  have hInt19 : (4950372159314732510786449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (99091258120542044573225036918126628549357063998920704740838856401060450193977457091793468039636168165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (163512868477133747969832186902648796494641560776879613110777416450716297606545150996623197836664010374520490024885456322398695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (671842542642976699281 : Int) * (33033109279443665263088612419078571436840971929776325720344730591099612478969280070467646457415963607 : Int) * (163512868477133747969832186902648796494641560776879613110777416450716297606545150996623197836664010374520490024885456322398695 : Int) = (7397682709901579995878604097910623076164425201636115285495979916304241922670686523486262817804592715465379332822293022189 : Int) * 4950372159314732510786449 * 99091258120542044573225036918126628549357063998920704740838856401060450193977457091793468039636168165 := rfl
  have hBridge23 : ((q11EdgeS002G023082P01LogY ^ 2) * q11EdgeS002G023082P01LogH1) = N3.frac (7397682709901579995878604097910623076164425201636115285495979916304241922670686523486262817804592715465379332822293022189) (163512868477133747969832186902648796494641560776879613110777416450716297606545150996623197836664010374520490024885456322398695) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (163512868477133747969832186902648796494641560776879613110777416450716297606545150996623197836664010374520490024885456322398695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (163512868477133747969832186902648796494641560776879613110777416450716297606545150996623197836664010374520490024885456322398695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 163512868477133747969832186902648796494641560776879613110777416450716297606545150996623197836664010374520490024885456322398695 + (7397682709901579995878604097910623076164425201636115285495979916304241922670686523486262817804592715465379332822293022189 : Int) * 1) * (163512868477133747969832186902648796494641560776879613110777416450716297606545150996623197836664010374520490024885456322398695 : Int) = (163520266159843649549828065506746707117717725202081249226062912430632601848467821683146684099481814967235955404218278615420884 : Int) * 1 * 163512868477133747969832186902648796494641560776879613110777416450716297606545150996623197836664010374520490024885456322398695 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G023082P01LogY ^ 2) * q11EdgeS002G023082P01LogH1)) = N3.frac (163520266159843649549828065506746707117717725202081249226062912430632601848467821683146684099481814967235955404218278615420884) (163512868477133747969832186902648796494641560776879613110777416450716297606545150996623197836664010374520490024885456322398695) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (163512868477133747969832186902648796494641560776879613110777416450716297606545150996623197836664010374520490024885456322398695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (163512868477133747969832186902648796494641560776879613110777416450716297606545150996623197836664010374520490024885456322398695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (163520266159843649549828065506746707117717725202081249226062912430632601848467821683146684099481814967235955404218278615420884 : Int) * 163512868477133747969832186902648796494641560776879613110777416450716297606545150996623197836664010374520490024885456322398695 = (163520266159843649549828065506746707117717725202081249226062912430632601848467821683146684099481814967235955404218278615420884 : Int) * 163512868477133747969832186902648796494641560776879613110777416450716297606545150996623197836664010374520490024885456322398695 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G023082P01LogY ^ 2) * q11EdgeS002G023082P01LogH1)) = q11EdgeS002G023082P01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G023082P01LogY ^ 2) 0 5 q11EdgeS002G023082P01LogH1 q11EdgeS002G023082P01LogH0 q11EdgeS002G023082P01LogH1_exact hBridge32
theorem q11EdgeS002G023082P01LogP0_exact : (q11EdgeS002G023082P01LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G023082P01LogP0 := by
  have hBridge1 : q11EdgeS002G023082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G023082P01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G023082P01LogP1_exact : (q11EdgeS002G023082P01LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G023082P01LogP1 := by
  have hBridge1 : q11EdgeS002G023082P01LogP1 = N3.frac (671842542642976699281) (4950372159314732510786449) := rfl
  have hBridge2 : q11EdgeS002G023082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G023082P01LogY = N3.frac (25919925591) (2224943181143) := rfl
  have hInt4 : (2224943181143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2224943181143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4950372159314732510786449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (25919925591 : Int) * (25919925591 : Int) * (4950372159314732510786449 : Int) = (671842542642976699281 : Int) * 2224943181143 * 2224943181143 := rfl
  have hBridge8 : (q11EdgeS002G023082P01LogY * q11EdgeS002G023082P01LogY) = N3.frac (671842542642976699281) (4950372159314732510786449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G023082P01LogY ^ 2) = (q11EdgeS002G023082P01LogY * q11EdgeS002G023082P01LogY) := pow_two q11EdgeS002G023082P01LogY
  have hBridge10 : (q11EdgeS002G023082P01LogY ^ 2) = N3.frac (671842542642976699281) (4950372159314732510786449) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4950372159314732510786449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4950372159314732510786449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (671842542642976699281 : Int) * (4950372159314732510786449 : Int) = (671842542642976699281 : Int) * 1 * 4950372159314732510786449 := rfl
  have hBridge15 : (q11EdgeS002G023082P01LogP0 * (q11EdgeS002G023082P01LogY ^ 2)) = N3.frac (671842542642976699281) (4950372159314732510786449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4950372159314732510786449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4950372159314732510786449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (671842542642976699281 : Int) * 4950372159314732510786449 = (671842542642976699281 : Int) * 4950372159314732510786449 := rfl
  have hBridge19 : (q11EdgeS002G023082P01LogP0 * (q11EdgeS002G023082P01LogY ^ 2)) = q11EdgeS002G023082P01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G023082P01LogY ^ 2) 0 q11EdgeS002G023082P01LogP0 q11EdgeS002G023082P01LogP1 q11EdgeS002G023082P01LogP0_exact hBridge19
theorem q11EdgeS002G023082P01LogP2_exact : (q11EdgeS002G023082P01LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G023082P01LogP2 := by
  have hBridge1 : q11EdgeS002G023082P01LogP2 = N3.frac (451372402104979964596852260422289505916961) (24506184515718407398957865201492724236132482029601) := rfl
  have hBridge2 : q11EdgeS002G023082P01LogP1 = N3.frac (671842542642976699281) (4950372159314732510786449) := rfl
  have hBridge3 : q11EdgeS002G023082P01LogY = N3.frac (25919925591) (2224943181143) := rfl
  have hInt4 : (2224943181143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2224943181143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4950372159314732510786449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (25919925591 : Int) * (25919925591 : Int) * (4950372159314732510786449 : Int) = (671842542642976699281 : Int) * 2224943181143 * 2224943181143 := rfl
  have hBridge8 : (q11EdgeS002G023082P01LogY * q11EdgeS002G023082P01LogY) = N3.frac (671842542642976699281) (4950372159314732510786449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G023082P01LogY ^ 2) = (q11EdgeS002G023082P01LogY * q11EdgeS002G023082P01LogY) := pow_two q11EdgeS002G023082P01LogY
  have hBridge10 : (q11EdgeS002G023082P01LogY ^ 2) = N3.frac (671842542642976699281) (4950372159314732510786449) := hBridge9.trans hBridge8
  have hInt11 : (4950372159314732510786449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4950372159314732510786449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (24506184515718407398957865201492724236132482029601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (671842542642976699281 : Int) * (671842542642976699281 : Int) * (24506184515718407398957865201492724236132482029601 : Int) = (451372402104979964596852260422289505916961 : Int) * 4950372159314732510786449 * 4950372159314732510786449 := rfl
  have hBridge15 : (q11EdgeS002G023082P01LogP1 * (q11EdgeS002G023082P01LogY ^ 2)) = N3.frac (451372402104979964596852260422289505916961) (24506184515718407398957865201492724236132482029601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (24506184515718407398957865201492724236132482029601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (24506184515718407398957865201492724236132482029601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (451372402104979964596852260422289505916961 : Int) * 24506184515718407398957865201492724236132482029601 = (451372402104979964596852260422289505916961 : Int) * 24506184515718407398957865201492724236132482029601 := rfl
  have hBridge19 : (q11EdgeS002G023082P01LogP1 * (q11EdgeS002G023082P01LogY ^ 2)) = q11EdgeS002G023082P01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G023082P01LogY ^ 2) 1 q11EdgeS002G023082P01LogP1 q11EdgeS002G023082P01LogP2 q11EdgeS002G023082P01LogP1_exact hBridge19
theorem q11EdgeS002G023082P01LogP3_exact : (q11EdgeS002G023082P01LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G023082P01LogP3 := by
  have hBridge1 : q11EdgeS002G023082P01LogP3 = N3.frac (303251182309077827525815541929677277363902656870353903054405041) (121314733557642194854048674627623313379225255850329164523047371388207676849) := rfl
  have hBridge2 : q11EdgeS002G023082P01LogP2 = N3.frac (451372402104979964596852260422289505916961) (24506184515718407398957865201492724236132482029601) := rfl
  have hBridge3 : q11EdgeS002G023082P01LogY = N3.frac (25919925591) (2224943181143) := rfl
  have hInt4 : (2224943181143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2224943181143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4950372159314732510786449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (25919925591 : Int) * (25919925591 : Int) * (4950372159314732510786449 : Int) = (671842542642976699281 : Int) * 2224943181143 * 2224943181143 := rfl
  have hBridge8 : (q11EdgeS002G023082P01LogY * q11EdgeS002G023082P01LogY) = N3.frac (671842542642976699281) (4950372159314732510786449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G023082P01LogY ^ 2) = (q11EdgeS002G023082P01LogY * q11EdgeS002G023082P01LogY) := pow_two q11EdgeS002G023082P01LogY
  have hBridge10 : (q11EdgeS002G023082P01LogY ^ 2) = N3.frac (671842542642976699281) (4950372159314732510786449) := hBridge9.trans hBridge8
  have hInt11 : (24506184515718407398957865201492724236132482029601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4950372159314732510786449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (121314733557642194854048674627623313379225255850329164523047371388207676849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (451372402104979964596852260422289505916961 : Int) * (671842542642976699281 : Int) * (121314733557642194854048674627623313379225255850329164523047371388207676849 : Int) = (303251182309077827525815541929677277363902656870353903054405041 : Int) * 24506184515718407398957865201492724236132482029601 * 4950372159314732510786449 := rfl
  have hBridge15 : (q11EdgeS002G023082P01LogP2 * (q11EdgeS002G023082P01LogY ^ 2)) = N3.frac (303251182309077827525815541929677277363902656870353903054405041) (121314733557642194854048674627623313379225255850329164523047371388207676849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (121314733557642194854048674627623313379225255850329164523047371388207676849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (121314733557642194854048674627623313379225255850329164523047371388207676849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (303251182309077827525815541929677277363902656870353903054405041 : Int) * 121314733557642194854048674627623313379225255850329164523047371388207676849 = (303251182309077827525815541929677277363902656870353903054405041 : Int) * 121314733557642194854048674627623313379225255850329164523047371388207676849 := rfl
  have hBridge19 : (q11EdgeS002G023082P01LogP2 * (q11EdgeS002G023082P01LogY ^ 2)) = q11EdgeS002G023082P01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G023082P01LogY ^ 2) 2 q11EdgeS002G023082P01LogP2 q11EdgeS002G023082P01LogP3 q11EdgeS002G023082P01LogP2_exact hBridge19
theorem q11EdgeS002G023082P01LogP4_exact : (q11EdgeS002G023082P01LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G023082P01LogP4 := by
  have hBridge1 : q11EdgeS002G023082P01LogP4 = N3.frac (203737045382019721574933125818633051231397573249321197678779517171311039429427475521) (600553079518436633777121435867434112420345842417701240853568826673093637539257315707839200240219201) := rfl
  have hBridge2 : q11EdgeS002G023082P01LogP3 = N3.frac (303251182309077827525815541929677277363902656870353903054405041) (121314733557642194854048674627623313379225255850329164523047371388207676849) := rfl
  have hBridge3 : q11EdgeS002G023082P01LogY = N3.frac (25919925591) (2224943181143) := rfl
  have hInt4 : (2224943181143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2224943181143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4950372159314732510786449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (25919925591 : Int) * (25919925591 : Int) * (4950372159314732510786449 : Int) = (671842542642976699281 : Int) * 2224943181143 * 2224943181143 := rfl
  have hBridge8 : (q11EdgeS002G023082P01LogY * q11EdgeS002G023082P01LogY) = N3.frac (671842542642976699281) (4950372159314732510786449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G023082P01LogY ^ 2) = (q11EdgeS002G023082P01LogY * q11EdgeS002G023082P01LogY) := pow_two q11EdgeS002G023082P01LogY
  have hBridge10 : (q11EdgeS002G023082P01LogY ^ 2) = N3.frac (671842542642976699281) (4950372159314732510786449) := hBridge9.trans hBridge8
  have hInt11 : (121314733557642194854048674627623313379225255850329164523047371388207676849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4950372159314732510786449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (600553079518436633777121435867434112420345842417701240853568826673093637539257315707839200240219201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (303251182309077827525815541929677277363902656870353903054405041 : Int) * (671842542642976699281 : Int) * (600553079518436633777121435867434112420345842417701240853568826673093637539257315707839200240219201 : Int) = (203737045382019721574933125818633051231397573249321197678779517171311039429427475521 : Int) * 121314733557642194854048674627623313379225255850329164523047371388207676849 * 4950372159314732510786449 := rfl
  have hBridge15 : (q11EdgeS002G023082P01LogP3 * (q11EdgeS002G023082P01LogY ^ 2)) = N3.frac (203737045382019721574933125818633051231397573249321197678779517171311039429427475521) (600553079518436633777121435867434112420345842417701240853568826673093637539257315707839200240219201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (600553079518436633777121435867434112420345842417701240853568826673093637539257315707839200240219201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (600553079518436633777121435867434112420345842417701240853568826673093637539257315707839200240219201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (203737045382019721574933125818633051231397573249321197678779517171311039429427475521 : Int) * 600553079518436633777121435867434112420345842417701240853568826673093637539257315707839200240219201 = (203737045382019721574933125818633051231397573249321197678779517171311039429427475521 : Int) * 600553079518436633777121435867434112420345842417701240853568826673093637539257315707839200240219201 := rfl
  have hBridge19 : (q11EdgeS002G023082P01LogP3 * (q11EdgeS002G023082P01LogY ^ 2)) = q11EdgeS002G023082P01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G023082P01LogY ^ 2) 3 q11EdgeS002G023082P01LogP3 q11EdgeS002G023082P01LogP4 q11EdgeS002G023082P01LogP3_exact hBridge19
theorem q11EdgeS002G023082P01LogP5_exact : (q11EdgeS002G023082P01LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G023082P01LogP5 := by
  have hBridge1 : q11EdgeS002G023082P01LogP5 = N3.frac (136879214600023663798029659013493384251690936152552937423477696031193631050289218718401938132065005800401) (2972961245038795417633312489139069027175301105034174783832316662740296320119002745393149051575709279536736182270644660407249) := rfl
  have hBridge2 : q11EdgeS002G023082P01LogP4 = N3.frac (203737045382019721574933125818633051231397573249321197678779517171311039429427475521) (600553079518436633777121435867434112420345842417701240853568826673093637539257315707839200240219201) := rfl
  have hBridge3 : q11EdgeS002G023082P01LogY = N3.frac (25919925591) (2224943181143) := rfl
  have hInt4 : (2224943181143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2224943181143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4950372159314732510786449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (25919925591 : Int) * (25919925591 : Int) * (4950372159314732510786449 : Int) = (671842542642976699281 : Int) * 2224943181143 * 2224943181143 := rfl
  have hBridge8 : (q11EdgeS002G023082P01LogY * q11EdgeS002G023082P01LogY) = N3.frac (671842542642976699281) (4950372159314732510786449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G023082P01LogY ^ 2) = (q11EdgeS002G023082P01LogY * q11EdgeS002G023082P01LogY) := pow_two q11EdgeS002G023082P01LogY
  have hBridge10 : (q11EdgeS002G023082P01LogY ^ 2) = N3.frac (671842542642976699281) (4950372159314732510786449) := hBridge9.trans hBridge8
  have hInt11 : (600553079518436633777121435867434112420345842417701240853568826673093637539257315707839200240219201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4950372159314732510786449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2972961245038795417633312489139069027175301105034174783832316662740296320119002745393149051575709279536736182270644660407249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (203737045382019721574933125818633051231397573249321197678779517171311039429427475521 : Int) * (671842542642976699281 : Int) * (2972961245038795417633312489139069027175301105034174783832316662740296320119002745393149051575709279536736182270644660407249 : Int) = (136879214600023663798029659013493384251690936152552937423477696031193631050289218718401938132065005800401 : Int) * 600553079518436633777121435867434112420345842417701240853568826673093637539257315707839200240219201 * 4950372159314732510786449 := rfl
  have hBridge15 : (q11EdgeS002G023082P01LogP4 * (q11EdgeS002G023082P01LogY ^ 2)) = N3.frac (136879214600023663798029659013493384251690936152552937423477696031193631050289218718401938132065005800401) (2972961245038795417633312489139069027175301105034174783832316662740296320119002745393149051575709279536736182270644660407249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2972961245038795417633312489139069027175301105034174783832316662740296320119002745393149051575709279536736182270644660407249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2972961245038795417633312489139069027175301105034174783832316662740296320119002745393149051575709279536736182270644660407249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (136879214600023663798029659013493384251690936152552937423477696031193631050289218718401938132065005800401 : Int) * 2972961245038795417633312489139069027175301105034174783832316662740296320119002745393149051575709279536736182270644660407249 = (136879214600023663798029659013493384251690936152552937423477696031193631050289218718401938132065005800401 : Int) * 2972961245038795417633312489139069027175301105034174783832316662740296320119002745393149051575709279536736182270644660407249 := rfl
  have hBridge19 : (q11EdgeS002G023082P01LogP4 * (q11EdgeS002G023082P01LogY ^ 2)) = q11EdgeS002G023082P01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G023082P01LogY ^ 2) 4 q11EdgeS002G023082P01LogP4 q11EdgeS002G023082P01LogP5 q11EdgeS002G023082P01LogP4_exact hBridge19
theorem q11EdgeS002G023082P01LogP6_exact : (q11EdgeS002G023082P01LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G023082P01LogP6 := by
  have hBridge1 : q11EdgeS002G023082P01LogP6 = N3.frac (91961279571853557149920500676368169959676713190373329538469586968069069889295953046269415464351644401414480557409954486211681) (14717264578161717267470595344548783508031212910560186017569511575948629717476481303709071107673392626014846329482102332898299178479228322497610568801) := rfl
  have hBridge2 : q11EdgeS002G023082P01LogP5 = N3.frac (136879214600023663798029659013493384251690936152552937423477696031193631050289218718401938132065005800401) (2972961245038795417633312489139069027175301105034174783832316662740296320119002745393149051575709279536736182270644660407249) := rfl
  have hBridge3 : q11EdgeS002G023082P01LogY = N3.frac (25919925591) (2224943181143) := rfl
  have hInt4 : (2224943181143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2224943181143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4950372159314732510786449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (25919925591 : Int) * (25919925591 : Int) * (4950372159314732510786449 : Int) = (671842542642976699281 : Int) * 2224943181143 * 2224943181143 := rfl
  have hBridge8 : (q11EdgeS002G023082P01LogY * q11EdgeS002G023082P01LogY) = N3.frac (671842542642976699281) (4950372159314732510786449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G023082P01LogY ^ 2) = (q11EdgeS002G023082P01LogY * q11EdgeS002G023082P01LogY) := pow_two q11EdgeS002G023082P01LogY
  have hBridge10 : (q11EdgeS002G023082P01LogY ^ 2) = N3.frac (671842542642976699281) (4950372159314732510786449) := hBridge9.trans hBridge8
  have hInt11 : (2972961245038795417633312489139069027175301105034174783832316662740296320119002745393149051575709279536736182270644660407249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4950372159314732510786449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (14717264578161717267470595344548783508031212910560186017569511575948629717476481303709071107673392626014846329482102332898299178479228322497610568801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (136879214600023663798029659013493384251690936152552937423477696031193631050289218718401938132065005800401 : Int) * (671842542642976699281 : Int) * (14717264578161717267470595344548783508031212910560186017569511575948629717476481303709071107673392626014846329482102332898299178479228322497610568801 : Int) = (91961279571853557149920500676368169959676713190373329538469586968069069889295953046269415464351644401414480557409954486211681 : Int) * 2972961245038795417633312489139069027175301105034174783832316662740296320119002745393149051575709279536736182270644660407249 * 4950372159314732510786449 := rfl
  have hBridge15 : (q11EdgeS002G023082P01LogP5 * (q11EdgeS002G023082P01LogY ^ 2)) = N3.frac (91961279571853557149920500676368169959676713190373329538469586968069069889295953046269415464351644401414480557409954486211681) (14717264578161717267470595344548783508031212910560186017569511575948629717476481303709071107673392626014846329482102332898299178479228322497610568801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (14717264578161717267470595344548783508031212910560186017569511575948629717476481303709071107673392626014846329482102332898299178479228322497610568801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (14717264578161717267470595344548783508031212910560186017569511575948629717476481303709071107673392626014846329482102332898299178479228322497610568801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (91961279571853557149920500676368169959676713190373329538469586968069069889295953046269415464351644401414480557409954486211681 : Int) * 14717264578161717267470595344548783508031212910560186017569511575948629717476481303709071107673392626014846329482102332898299178479228322497610568801 = (91961279571853557149920500676368169959676713190373329538469586968069069889295953046269415464351644401414480557409954486211681 : Int) * 14717264578161717267470595344548783508031212910560186017569511575948629717476481303709071107673392626014846329482102332898299178479228322497610568801 := rfl
  have hBridge19 : (q11EdgeS002G023082P01LogP5 * (q11EdgeS002G023082P01LogY ^ 2)) = q11EdgeS002G023082P01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G023082P01LogY ^ 2) 5 q11EdgeS002G023082P01LogP5 q11EdgeS002G023082P01LogP6 q11EdgeS002G023082P01LogP5_exact hBridge19
def q11EdgeS002G023082P01LogPositive : QI := ⟨((193733236845 : Rat) / 137438953472), ((774932947381 : Rat) / 549755813888)⟩
theorem q11EdgeS002G023082P01LogPositive_exact : logPos q11EdgeS002G023082P01LogArgument q11EdgeS002G023082P01LogK = q11EdgeS002G023082P01LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G023082P01LogArgument q11EdgeS002G023082P01LogK q11EdgeS002G023082P01LogDown q11EdgeS002G023082P01LogUp q11EdgeS002G023082P01LogY q11EdgeS002G023082P01LogH0 q11EdgeS002G023082P01LogP6 q11EdgeS002G023082P01LogPositive
    q11EdgeS002G023082P01LogDown_exact q11EdgeS002G023082P01LogUp_exact q11EdgeS002G023082P01LogY_exact q11EdgeS002G023082P01LogH0_exact q11EdgeS002G023082P01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G023082P01LogDown = N3.frac (1125431553367) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G023082P01LogUp = N3.frac (140678944171) (137438953472) := rfl
  have hBridge6 : q11EdgeS002G023082P01LogY = N3.frac (25919925591) (2224943181143) := rfl
  have hBridge7 : q11EdgeS002G023082P01LogH0 = N3.frac (163520266159843649549828065506746707117717725202081249226062912430632601848467821683146684099481814967235955404218278615420884) (163512868477133747969832186902648796494641560776879613110777416450716297606545150996623197836664010374520490024885456322398695) := rfl
  have hBridge8 : q11EdgeS002G023082P01LogP6 = N3.frac (91961279571853557149920500676368169959676713190373329538469586968069069889295953046269415464351644401414480557409954486211681) (14717264578161717267470595344548783508031212910560186017569511575948629717476481303709071107673392626014846329482102332898299178479228322497610568801) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1125431553367 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1125431553366 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G023082P01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2224943181143 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2224943181142 rfl
  have hInt15 : (0 : Int) * 2224943181143 ≤ (25919925591 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 25919925591 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS002G023082P01LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2224943181143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (163512868477133747969832186902648796494641560776879613110777416450716297606545150996623197836664010374520490024885456322398695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (363806841747330927162680843923051953325688221588449100839836195015659619477701685236288094645616658961545573909203846424152934257651808385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (25919925591 : Int) * (163520266159843649549828065506746707117717725202081249226062912430632601848467821683146684099481814967235955404218278615420884 : Int) * (363806841747330927162680843923051953325688221588449100839836195015659619477701685236288094645616658961545573909203846424152934257651808385 : Int) = (4238433131483662708525424104778348356975513514979731418275877028086745988971014995385018430596951485608386067017132109233815818427442444 : Int) * 2224943181143 * 163512868477133747969832186902648796494641560776879613110777416450716297606545150996623197836664010374520490024885456322398695 := rfl
  have hBridge21 : (q11EdgeS002G023082P01LogY * q11EdgeS002G023082P01LogH0) = N3.frac (4238433131483662708525424104778348356975513514979731418275877028086745988971014995385018430596951485608386067017132109233815818427442444) (363806841747330927162680843923051953325688221588449100839836195015659619477701685236288094645616658961545573909203846424152934257651808385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (363806841747330927162680843923051953325688221588449100839836195015659619477701685236288094645616658961545573909203846424152934257651808385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (363806841747330927162680843923051953325688221588449100839836195015659619477701685236288094645616658961545573909203846424152934257651808385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (4238433131483662708525424104778348356975513514979731418275877028086745988971014995385018430596951485608386067017132109233815818427442444 : Int) * (363806841747330927162680843923051953325688221588449100839836195015659619477701685236288094645616658961545573909203846424152934257651808385 : Int) = (8476866262967325417050848209556696713951027029959462836551754056173491977942029990770036861193902971216772134034264218467631636854884888 : Int) * 1 * 363806841747330927162680843923051953325688221588449100839836195015659619477701685236288094645616658961545573909203846424152934257651808385 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS002G023082P01LogY * q11EdgeS002G023082P01LogH0)) = N3.frac (8476866262967325417050848209556696713951027029959462836551754056173491977942029990770036861193902971216772134034264218467631636854884888) (363806841747330927162680843923051953325688221588449100839836195015659619477701685236288094645616658961545573909203846424152934257651808385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2224943181143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (14717264578161717267470595344548783508031212910560186017569511575948629717476481303709071107673392626014846329482102332898299178479228322497610568801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (32745077468258323184185779799112456522309781942158512216092937574919907451553907654160624595292428866784710691064205872242203357259717788805657173964474607319543 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (25919925591 : Int) * (91961279571853557149920500676368169959676713190373329538469586968069069889295953046269415464351644401414480557409954486211681 : Int) * (32745077468258323184185779799112456522309781942158512216092937574919907451553907654160624595292428866784710691064205872242203357259717788805657173964474607319543 : Int) = (2383629523755592539274605409096928137475661876309924919148054066228853584479129710336733028975059335943155071197982223965303406995028471 : Int) * 2224943181143 * 14717264578161717267470595344548783508031212910560186017569511575948629717476481303709071107673392626014846329482102332898299178479228322497610568801 := rfl
  have hBridge31 : (q11EdgeS002G023082P01LogY * q11EdgeS002G023082P01LogP6) = N3.frac (2383629523755592539274605409096928137475661876309924919148054066228853584479129710336733028975059335943155071197982223965303406995028471) (32745077468258323184185779799112456522309781942158512216092937574919907451553907654160624595292428866784710691064205872242203357259717788805657173964474607319543) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2224943181143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2224943181143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (4950372159314732510786449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (25919925591 : Int) * (25919925591 : Int) * (4950372159314732510786449 : Int) = (671842542642976699281 : Int) * 2224943181143 * 2224943181143 := rfl
  have hBridge36 : (q11EdgeS002G023082P01LogY * q11EdgeS002G023082P01LogY) = N3.frac (671842542642976699281) (4950372159314732510786449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS002G023082P01LogY ^ 2) = (q11EdgeS002G023082P01LogY * q11EdgeS002G023082P01LogY) := pow_two q11EdgeS002G023082P01LogY
  have hBridge38 : (q11EdgeS002G023082P01LogY ^ 2) = N3.frac (671842542642976699281) (4950372159314732510786449) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (4950372159314732510786449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4950372159314732510786449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 4950372159314732510786449 - (671842542642976699281 : Int) * 1) * (4950372159314732510786449 : Int) = (4949700316772089534087168 : Int) * 1 * 4950372159314732510786449 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS002G023082P01LogY ^ 2)) = N3.frac (4949700316772089534087168) (4950372159314732510786449) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (32745077468258323184185779799112456522309781942158512216092937574919907451553907654160624595292428866784710691064205872242203357259717788805657173964474607319543 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (4950372159314732510786449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (32740633451647587950474820957296917641723067629416899968724746851033056566276370656728522763457806186548821473111152599304091080192284865855082423701871553150976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (4949700316772089534087168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (2383629523755592539274605409096928137475661876309924919148054066228853584479129710336733028975059335943155071197982223965303406995028471 : Int) * 4950372159314732510786449 * (32740633451647587950474820957296917641723067629416899968724746851033056566276370656728522763457806186548821473111152599304091080192284865855082423701871553150976 : Int) = (2383629523755592539274605409096928137475661876309924919148054066228853584479129710336733028975059335943155071197982223965303406995028471 : Int) * 32745077468258323184185779799112456522309781942158512216092937574919907451553907654160624595292428866784710691064205872242203357259717788805657173964474607319543 * (4949700316772089534087168 : Int) := rfl
  have hBridge49 : ((q11EdgeS002G023082P01LogY * q11EdgeS002G023082P01LogP6) / ((1 : Rat) - (q11EdgeS002G023082P01LogY ^ 2))) = N3.frac (2383629523755592539274605409096928137475661876309924919148054066228853584479129710336733028975059335943155071197982223965303406995028471) (32740633451647587950474820957296917641723067629416899968724746851033056566276370656728522763457806186548821473111152599304091080192284865855082423701871553150976) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (32740633451647587950474820957296917641723067629416899968724746851033056566276370656728522763457806186548821473111152599304091080192284865855082423701871553150976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (16370316725823793975237410478648458820861533814708449984362373425516528283138185328364261381728903093274410736555576299652045540096142432927541211850935776575488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (2383629523755592539274605409096928137475661876309924919148054066228853584479129710336733028975059335943155071197982223965303406995028471 : Int) * (16370316725823793975237410478648458820861533814708449984362373425516528283138185328364261381728903093274410736555576299652045540096142432927541211850935776575488 : Int) = (2383629523755592539274605409096928137475661876309924919148054066228853584479129710336733028975059335943155071197982223965303406995028471 : Int) * 1 * 32740633451647587950474820957296917641723067629416899968724746851033056566276370656728522763457806186548821473111152599304091080192284865855082423701871553150976 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS002G023082P01LogY * q11EdgeS002G023082P01LogP6) / ((1 : Rat) - (q11EdgeS002G023082P01LogY ^ 2)))) = N3.frac (2383629523755592539274605409096928137475661876309924919148054066228853584479129710336733028975059335943155071197982223965303406995028471) (16370316725823793975237410478648458820861533814708449984362373425516528283138185328364261381728903093274410736555576299652045540096142432927541211850935776575488) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS002G023082P01LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS002G023082P01LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS002G023082P01LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS002G023082P01LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((140678944171 : Int) * 1099511627776 - (1125431553367 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS002G023082P01LogUp - q11EdgeS002G023082P01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1125431553367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1125431553367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1125431553367 : Int) = (1 : Int) * 1099511627776 * (1125431553367 : Int) := rfl
  have hBridge76 : ((q11EdgeS002G023082P01LogUp - q11EdgeS002G023082P01LogDown) / q11EdgeS002G023082P01LogDown) = N3.frac (1) (1125431553367) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (363806841747330927162680843923051953325688221588449100839836195015659619477701685236288094645616658961545573909203846424152934257651808385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (16370316725823793975237410478648458820861533814708449984362373425516528283138185328364261381728903093274410736555576299652045540096142432927541211850935776575488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (81851583629118969876187052393242294104307669073542249921811867127582641415690926641821306908644515466372053682777881498260227700480712164637706059254678882877440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((8476866262967325417050848209556696713951027029959462836551754056173491977942029990770036861193902971216772134034264218467631636854884888 : Int) * 16370316725823793975237410478648458820861533814708449984362373425516528283138185328364261381728903093274410736555576299652045540096142432927541211850935776575488 - (2383629523755592539274605409096928137475661876309924919148054066228853584479129710336733028975059335943155071197982223965303406995028471 : Int) * 363806841747330927162680843923051953325688221588449100839836195015659619477701685236288094645616658961545573909203846424152934257651808385) * (81851583629118969876187052393242294104307669073542249921811867127582641415690926641821306908644515466372053682777881498260227700480712164637706059254678882877440 : Int) = (1907179437592909519906583099479576531825231479150195995669083631995494968861462233228144296573169540963378395340942174754340899795610720282314556270279970217517 : Int) * 363806841747330927162680843923051953325688221588449100839836195015659619477701685236288094645616658961545573909203846424152934257651808385 * 16370316725823793975237410478648458820861533814708449984362373425516528283138185328364261381728903093274410736555576299652045540096142432927541211850935776575488 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS002G023082P01LogY * q11EdgeS002G023082P01LogH0)) - ((2 : Rat) * ((q11EdgeS002G023082P01LogY * q11EdgeS002G023082P01LogP6) / ((1 : Rat) - (q11EdgeS002G023082P01LogY ^ 2))))) = N3.frac (1907179437592909519906583099479576531825231479150195995669083631995494968861462233228144296573169540963378395340942174754340899795610720282314556270279970217517) (81851583629118969876187052393242294104307669073542249921811867127582641415690926641821306908644515466372053682777881498260227700480712164637706059254678882877440) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS002G023082P01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (81851583629118969876187052393242294104307669073542249921811867127582641415690926641821306908644515466372053682777881498260227700480712164637706059254678882877440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (7805975306426903712862687339138249788695113093713974945241152489431633130616276420766955080856753870618062370565212392641089220092841354812403303075282944000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((1907179437592909519906583099479576531825231479150195995669083631995494968861462233228144296573169540963378395340942174754340899795610720282314556270279970217517 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 81851583629118969876187052393242294104307669073542249921811867127582641415690926641821306908644515466372053682777881498260227700480712164637706059254678882877440) * (7805975306426903712862687339138249788695113093713974945241152489431633130616276420766955080856753870618062370565212392641089220092841354812403303075282944000000000000000000000 : Int) = (11003262354981774317858842740450629561147184208366698031224120114652184599816295210404700457233834975785853577341902899191897851232715299297719140519144004752209324855229195421 : Int) * 81851583629118969876187052393242294104307669073542249921811867127582641415690926641821306908644515466372053682777881498260227700480712164637706059254678882877440 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS002G023082P01LogY * q11EdgeS002G023082P01LogH0)) - ((2 : Rat) * ((q11EdgeS002G023082P01LogY * q11EdgeS002G023082P01LogP6) / ((1 : Rat) - (q11EdgeS002G023082P01LogY ^ 2))))) + ((q11EdgeS002G023082P01LogK : Rat) * L2.lo)) = N3.frac (11003262354981774317858842740450629561147184208366698031224120114652184599816295210404700457233834975785853577341902899191897851232715299297719140519144004752209324855229195421) (7805975306426903712862687339138249788695113093713974945241152489431633130616276420766955080856753870618062370565212392641089220092841354812403303075282944000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (363806841747330927162680843923051953325688221588449100839836195015659619477701685236288094645616658961545573909203846424152934257651808385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (16370316725823793975237410478648458820861533814708449984362373425516528283138185328364261381728903093274410736555576299652045540096142432927541211850935776575488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (81851583629118969876187052393242294104307669073542249921811867127582641415690926641821306908644515466372053682777881498260227700480712164637706059254678882877440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((8476866262967325417050848209556696713951027029959462836551754056173491977942029990770036861193902971216772134034264218467631636854884888 : Int) * 16370316725823793975237410478648458820861533814708449984362373425516528283138185328364261381728903093274410736555576299652045540096142432927541211850935776575488 + (2383629523755592539274605409096928137475661876309924919148054066228853584479129710336733028975059335943155071197982223965303406995028471 : Int) * 363806841747330927162680843923051953325688221588449100839836195015659619477701685236288094645616658961545573909203846424152934257651808385) * (81851583629118969876187052393242294104307669073542249921811867127582641415690926641821306908644515466372053682777881498260227700480712164637706059254678882877440 : Int) = (1907179437592909519906606935774814087750624225204286964950458388614258068110653713768806585109014332260481762671231925347700331346322700104554209304349920502227 : Int) * 363806841747330927162680843923051953325688221588449100839836195015659619477701685236288094645616658961545573909203846424152934257651808385 * 16370316725823793975237410478648458820861533814708449984362373425516528283138185328364261381728903093274410736555576299652045540096142432927541211850935776575488 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS002G023082P01LogY * q11EdgeS002G023082P01LogH0)) + ((2 : Rat) * ((q11EdgeS002G023082P01LogY * q11EdgeS002G023082P01LogP6) / ((1 : Rat) - (q11EdgeS002G023082P01LogY ^ 2))))) = N3.frac (1907179437592909519906606935774814087750624225204286964950458388614258068110653713768806585109014332260481762671231925347700331346322700104554209304349920502227) (81851583629118969876187052393242294104307669073542249921811867127582641415690926641821306908644515466372053682777881498260227700480712164637706059254678882877440) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (81851583629118969876187052393242294104307669073542249921811867127582641415690926641821306908644515466372053682777881498260227700480712164637706059254678882877440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1125431553367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (81851583629118969876187052393242294104307669073542249921811867127582641415690926641821306908644515466372053682777881498260227700480712164637706059254678882877440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((1907179437592909519906606935774814087750624225204286964950458388614258068110653713768806585109014332260481762671231925347700331346322700104554209304349920502227 : Int) * 1125431553367 + (1 : Int) * 81851583629118969876187052393242294104307669073542249921811867127582641415690926641821306908644515466372053682777881498260227700480712164637706059254678882877440) * (81851583629118969876187052393242294104307669073542249921811867127582641415690926641821306908644515466372053682777881498260227700480712164637706059254678882877440 : Int) = (1907179437665638584045816655743538907361862089002640389167583162291300225100993729409221227812557879556462039499979494758194301675417374589571928217226537902547 : Int) * 81851583629118969876187052393242294104307669073542249921811867127582641415690926641821306908644515466372053682777881498260227700480712164637706059254678882877440 * 1125431553367 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS002G023082P01LogY * q11EdgeS002G023082P01LogH0)) + ((2 : Rat) * ((q11EdgeS002G023082P01LogY * q11EdgeS002G023082P01LogP6) / ((1 : Rat) - (q11EdgeS002G023082P01LogY ^ 2))))) + ((q11EdgeS002G023082P01LogUp - q11EdgeS002G023082P01LogDown) / q11EdgeS002G023082P01LogDown)) = N3.frac (1907179437665638584045816655743538907361862089002640389167583162291300225100993729409221227812557879556462039499979494758194301675417374589571928217226537902547) (81851583629118969876187052393242294104307669073542249921811867127582641415690926641821306908644515466372053682777881498260227700480712164637706059254678882877440) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS002G023082P01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (81851583629118969876187052393242294104307669073542249921811867127582641415690926641821306908644515466372053682777881498260227700480712164637706059254678882877440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (7805975306426903712862687339138249788695113093713974945241152489431633130616276420766955080856753870618062370565212392641089220092841354812403303075282944000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((1907179437665638584045816655743538907361862089002640389167583162291300225100993729409221227812557879556462039499979494758194301675417374589571928217226537902547 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 81851583629118969876187052393242294104307669073542249921811867127582641415690926641821306908644515466372053682777881498260227700480712164637706059254678882877440) * (7805975306426903712862687339138249788695113093713974945241152489431633130616276420766955080856753870618062370565212392641089220092841354812403303075282944000000000000000000000 : Int) = (11003262354988710301927039678347567915190096187530719426116537532983606428666388597096389205981734049565601183426376161114409668139202041060240677093308203819735704642532105059 : Int) * 81851583629118969876187052393242294104307669073542249921811867127582641415690926641821306908644515466372053682777881498260227700480712164637706059254678882877440 * 250000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS002G023082P01LogY * q11EdgeS002G023082P01LogH0)) + ((2 : Rat) * ((q11EdgeS002G023082P01LogY * q11EdgeS002G023082P01LogP6) / ((1 : Rat) - (q11EdgeS002G023082P01LogY ^ 2))))) + ((q11EdgeS002G023082P01LogUp - q11EdgeS002G023082P01LogDown) / q11EdgeS002G023082P01LogDown)) + ((q11EdgeS002G023082P01LogK : Rat) * L2.hi)) = N3.frac (11003262354988710301927039678347567915190096187530719426116537532983606428666388597096389205981734049565601183426376161114409668139202041060240677093308203819735704642532105059) (7805975306426903712862687339138249788695113093713974945241152489431633130616276420766955080856753870618062370565212392641089220092841354812403303075282944000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (7805975306426903712862687339138249788695113093713974945241152489431633130616276420766955080856753870618062370565212392641089220092841354812403303075282944000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1549865894760 : Int) * 7805975306426903712862687339138249788695113093713974945241152489431633130616276420766955080856753870618062370565212392641089220092841354812403303075282944000000000000000000000 ≤ (11003262354981774317858842740450629561147184208366698031224120114652184599816295210404700457233834975785853577341902899191897851232715299297719140519144004752209324855229195421 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2595521569353174656845312444592647031788600599085974128007711587798692270357529622084383414708901443248776133695057759417350268158124569522842712526180863859028202902515613696 rfl
  have hInt114 : (11003262354981774317858842740450629561147184208366698031224120114652184599816295210404700457233834975785853577341902899191897851232715299297719140519144004752209324855229195421 : Int) * 1099511627776 < ((1549865894760 : Int)+1) * 7805975306426903712862687339138249788695113093713974945241152489431633130616276420766955080856753870618062370565212392641089220092841354812403303075282944000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5210453737073729056017374894545602756906512494628000817233440901632940860258746798682571666147852427369286236870154633223738951934716785289560590549102080140971797097484386303 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS002G023082P01LogY * q11EdgeS002G023082P01LogH0)) - ((2 : Rat) * ((q11EdgeS002G023082P01LogY * q11EdgeS002G023082P01LogP6) / ((1 : Rat) - (q11EdgeS002G023082P01LogY ^ 2))))) + ((q11EdgeS002G023082P01LogK : Rat) * L2.lo))) = N3.frac (1549865894760) 1099511627776 := root129_rdn_cert (1549865894760 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (7805975306426903712862687339138249788695113093713974945241152489431633130616276420766955080856753870618062370565212392641089220092841354812403303075282944000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1549865894762 : Int)-1) * 7805975306426903712862687339138249788695113093713974945241152489431633130616276420766955080856753870618062370565212392641089220092841354812403303075282944000000000000000000000 < (11003262354988710301927039678347567915190096187530719426116537532983606428666388597096389205981734049565601183426376161114409668139202041060240677093308203819735704642532105059 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2415741395977888724384096885902738008816447097623967212003715985832117030732564787464620805585158841009151739099212352222775256737897123626436472890129101616835035760934518783 rfl
  have hInt118 : (11003262354988710301927039678347567915190096187530719426116537532983606428666388597096389205981734049565601183426376161114409668139202041060240677093308203819735704642532105059 : Int) * 1099511627776 ≤ (1549865894762 : Int) * 7805975306426903712862687339138249788695113093713974945241152489431633130616276420766955080856753870618062370565212392641089220092841354812403303075282944000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5390233910449014988478590453235511779878665996090007733237436503599516099883711633302334275271595029608910631466000040418313963354944231185966830185153842383164964239065481216 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS002G023082P01LogY * q11EdgeS002G023082P01LogH0)) + ((2 : Rat) * ((q11EdgeS002G023082P01LogY * q11EdgeS002G023082P01LogP6) / ((1 : Rat) - (q11EdgeS002G023082P01LogY ^ 2))))) + ((q11EdgeS002G023082P01LogUp - q11EdgeS002G023082P01LogDown) / q11EdgeS002G023082P01LogDown)) + ((q11EdgeS002G023082P01LogK : Rat) * L2.hi))) = N3.frac (1549865894762) 1099511627776 := root129_rup_cert (1549865894762 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS002G023082P01LogPositive.lo = N3.frac (193733236845) (137438953472) := rfl
  have hBridge121 : q11EdgeS002G023082P01LogPositive.hi = N3.frac (774932947381) (549755813888) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1549865894760 : Int) * 137438953472 = (193733236845 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS002G023082P01LogY * q11EdgeS002G023082P01LogH0)) - ((2 : Rat) * ((q11EdgeS002G023082P01LogY * q11EdgeS002G023082P01LogP6) / ((1 : Rat) - (q11EdgeS002G023082P01LogY ^ 2))))) + ((q11EdgeS002G023082P01LogK : Rat) * L2.lo))) = q11EdgeS002G023082P01LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1549865894762 : Int) * 549755813888 = (774932947381 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS002G023082P01LogY * q11EdgeS002G023082P01LogH0)) + ((2 : Rat) * ((q11EdgeS002G023082P01LogY * q11EdgeS002G023082P01LogP6) / ((1 : Rat) - (q11EdgeS002G023082P01LogY ^ 2))))) + ((q11EdgeS002G023082P01LogUp - q11EdgeS002G023082P01LogDown) / q11EdgeS002G023082P01LogDown)) + ((q11EdgeS002G023082P01LogK : Rat) * L2.hi))) = q11EdgeS002G023082P01LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS002G023082P01LogValue : QI := ⟨((193733236845 : Rat) / 137438953472), ((774932947381 : Rat) / 549755813888)⟩
theorem q11EdgeS002G023082P01LogValue_exact : logI q11EdgeS002G023082P01LogArgument = q11EdgeS002G023082P01LogValue := by
  refine q11LogI082_exact q11EdgeS002G023082P01LogArgument q11EdgeS002G023082P01LogK q11EdgeS002G023082P01LogPositive q11EdgeS002G023082P01LogValue q11EdgeS002G023082P01LogK_exact q11EdgeS002G023082P01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G023082P01LogArgument = N3.frac (25914250381955477529522062464799629159329889) (6329354178580488148868528323303773006250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6329354178580488148868528323303773006250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6329354178580488148868528323303773006249999 rfl
  have hInt7 : (0 : Int) * 6329354178580488148868528323303773006250000 < (25914250381955477529522062464799629159329889 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25914250381955477529522062464799629159329888 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G023082P01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G023082P01LogPositive.lo = N3.frac (193733236845) (137438953472) := rfl
  have hBridge10 : q11EdgeS002G023082P01LogPositive.hi = N3.frac (774932947381) (549755813888) := rfl
  have hBridge11 : q11EdgeS002G023082P01LogValue.lo = N3.frac (193733236845) (137438953472) := rfl
  have hBridge12 : q11EdgeS002G023082P01LogValue.hi = N3.frac (774932947381) (549755813888) := rfl
  have hInt13 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (193733236845 : Int) * 137438953472 = (193733236845 : Int) * 137438953472 := rfl
  have hBridge16 : q11EdgeS002G023082P01LogPositive.lo = q11EdgeS002G023082P01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (774932947381 : Int) * 549755813888 = (774932947381 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS002G023082P01LogPositive.hi = q11EdgeS002G023082P01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G023082P01AtanMagnitude : Rat := ((5070190928274948953167 : Rat) / 455427637275000000000)
def q11EdgeS002G023082P01AtanReduced : Rat := ((455427637275000000000 : Rat) / 5070190928274948953167)
def q11EdgeS002G023082P01AtanRatio : Rat := ((455427637275000000000 : Rat) / 5070190928274948953167)
def q11EdgeS002G023082P01AtanDown : Rat := ((49381570623 : Rat) / 549755813888)
def q11EdgeS002G023082P01AtanUp : Rat := ((98763141247 : Rat) / 1099511627776)
def q11EdgeS002G023082P01AtanIndex : Nat := 0
theorem q11EdgeS002G023082P01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G023082P01AtanArgument = q11EdgeS002G023082P01AtanMagnitude := by
  have hBridge1 : q11EdgeS002G023082P01AtanArgument = N3.frac (5070190928274948953167) (455427637275000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (455427637275000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 455427637274999999999 rfl
  have hInt5 : (0 : Int) * 455427637275000000000 ≤ (5070190928274948953167 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5070190928274948953167 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G023082P01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G023082P01AtanMagnitude = N3.frac (5070190928274948953167) (455427637275000000000) := rfl
  have hInt8 : (455427637275000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (455427637275000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5070190928274948953167 : Int) * 455427637275000000000 = (5070190928274948953167 : Int) * 455427637275000000000 := rfl
  have hBridge11 : q11EdgeS002G023082P01AtanArgument = q11EdgeS002G023082P01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G023082P01AtanReduced_exact : q11AtanPArg082 q11EdgeS002G023082P01AtanMagnitude = q11EdgeS002G023082P01AtanReduced := by
  have hBridge1 : q11EdgeS002G023082P01AtanMagnitude = N3.frac (5070190928274948953167) (455427637275000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (455427637275000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 455427637274999999999 rfl
  have hInt5 : (1 : Int) * 455427637275000000000 < (5070190928274948953167 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4614763290999948953166 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G023082P01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (455427637275000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (5070190928274948953167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5070190928274948953167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 455427637275000000000 * (5070190928274948953167 : Int) = (455427637275000000000 : Int) * 1 * (5070190928274948953167 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G023082P01AtanMagnitude) = N3.frac (455427637275000000000) (5070190928274948953167) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G023082P01AtanReduced = N3.frac (455427637275000000000) (5070190928274948953167) := rfl
  have hInt14 : (5070190928274948953167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5070190928274948953167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (455427637275000000000 : Int) * 5070190928274948953167 = (455427637275000000000 : Int) * 5070190928274948953167 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G023082P01AtanMagnitude) = q11EdgeS002G023082P01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G023082P01AtanIndex_exact : atIdx q11EdgeS002G023082P01AtanReduced = q11EdgeS002G023082P01AtanIndex := by
  have hBridge1 : q11EdgeS002G023082P01AtanReduced = N3.frac (455427637275000000000) (5070190928274948953167) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (5070190928274948953167 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5070190928274948953166 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (455427637275000000000 : Int) * 8 < (1 : Int) * 5070190928274948953167 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1426769830074948953166 rfl
  have hBridge13 : q11EdgeS002G023082P01AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G023082P01AtanIndex]
theorem q11EdgeS002G023082P01AtanRatio_exact : (q11EdgeS002G023082P01AtanReduced - (q11EdgeS002G023082P01AtanIndex : Rat) / 4) / (1 + q11EdgeS002G023082P01AtanReduced * ((q11EdgeS002G023082P01AtanIndex : Rat) / 4)) = q11EdgeS002G023082P01AtanRatio := by
  have hBridge1 : q11EdgeS002G023082P01AtanReduced = N3.frac (455427637275000000000) (5070190928274948953167) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G023082P01AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G023082P01AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G023082P01AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G023082P01AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (5070190928274948953167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5070190928274948953167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((455427637275000000000 : Int) * 1 - (0 : Int) * 5070190928274948953167) * (5070190928274948953167 : Int) = (455427637275000000000 : Int) * 5070190928274948953167 * 1 := rfl
  have hBridge16 : (q11EdgeS002G023082P01AtanReduced - ((q11EdgeS002G023082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (455427637275000000000) (5070190928274948953167) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (5070190928274948953167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (455427637275000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5070190928274948953167 * 1 := rfl
  have hBridge22 : (q11EdgeS002G023082P01AtanReduced * ((q11EdgeS002G023082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G023082P01AtanReduced * ((q11EdgeS002G023082P01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (5070190928274948953167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5070190928274948953167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (455427637275000000000 : Int) * 1 * (5070190928274948953167 : Int) = (455427637275000000000 : Int) * 5070190928274948953167 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G023082P01AtanReduced - ((q11EdgeS002G023082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G023082P01AtanReduced * ((q11EdgeS002G023082P01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (455427637275000000000) (5070190928274948953167) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G023082P01AtanRatio = N3.frac (455427637275000000000) (5070190928274948953167) := rfl
  have hInt35 : (5070190928274948953167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (5070190928274948953167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (455427637275000000000 : Int) * 5070190928274948953167 = (455427637275000000000 : Int) * 5070190928274948953167 := rfl
  have hBridge38 : ((q11EdgeS002G023082P01AtanReduced - ((q11EdgeS002G023082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G023082P01AtanReduced * ((q11EdgeS002G023082P01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G023082P01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G023082P01AtanDown_exact : rdn q11EdgeS002G023082P01AtanRatio = q11EdgeS002G023082P01AtanDown := by
  have hBridge1 : q11EdgeS002G023082P01AtanRatio = N3.frac (455427637275000000000) (5070190928274948953167) := rfl
  have hInt2 : 0 < (5070190928274948953167 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (98763141246 : Int) * 5070190928274948953167 ≤ (455427637275000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1006304365327739973918 rfl
  have hInt4 : (455427637275000000000 : Int) * 1099511627776 < ((98763141246 : Int)+1) * 5070190928274948953167 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4063886562947208979248 rfl
  have hBridge5 : (rdn q11EdgeS002G023082P01AtanRatio) = N3.frac (98763141246) 1099511627776 := root129_rdn_cert (98763141246 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G023082P01AtanDown = N3.frac (49381570623) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (98763141246 : Int) * 549755813888 = (49381570623 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G023082P01AtanRatio) = q11EdgeS002G023082P01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G023082P01AtanUp_exact : rup q11EdgeS002G023082P01AtanRatio = q11EdgeS002G023082P01AtanUp := by
  have hBridge1 : q11EdgeS002G023082P01AtanRatio = N3.frac (455427637275000000000) (5070190928274948953167) := rfl
  have hInt2 : 0 < (5070190928274948953167 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((98763141247 : Int)-1) * 5070190928274948953167 < (455427637275000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1006304365327739973917 rfl
  have hInt4 : (455427637275000000000 : Int) * 1099511627776 ≤ (98763141247 : Int) * 5070190928274948953167 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4063886562947208979249 rfl
  have hBridge5 : (rup q11EdgeS002G023082P01AtanRatio) = N3.frac (98763141247) 1099511627776 := root129_rup_cert (98763141247 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G023082P01AtanUp = N3.frac (98763141247) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (98763141247 : Int) * 1099511627776 = (98763141247 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G023082P01AtanRatio) = q11EdgeS002G023082P01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G023082P01AtanH0 : Rat := ((12574894472539715359960449981379906851298873814263861704194716562477762441214961581051370338786150168859711688260967249 : Rat) / (5 * 2 ^ 390))
def q11EdgeS002G023082P01AtanH1 : Rat := ((41517691308951445874887606257017122876848368822346447981646867756263302199022029200435442553997 : Rat) / (15 * 2 ^ 312))
def q11EdgeS002G023082P01AtanH2 : Rat := ((27448873251514369330350153116102151992624663499456089149947504296701009 : Rat) / (5 * 2 ^ 234))
def q11EdgeS002G023082P01AtanH3 : Rat := ((90774411628859962363923490650323652787551526005 : Rat) / (7 * 2 ^ 156))
def q11EdgeS002G023082P01AtanH4 : Rat := ((300236286207771018269893 : Rat) / (9 * 2 ^ 78))
def q11EdgeS002G023082P01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G023082P01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G023082P01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G023082P01AtanP1 : Rat := ((2438539517194336608129 : Rat) / (1 * 2 ^ 78))
def q11EdgeS002G023082P01AtanP2 : Rat := ((5946474976918388286082386584645084508880641 : Rat) / (1 * 2 ^ 156))
def q11EdgeS002G023082P01AtanP3 : Rat := ((14500714219222770496900093948694360701019238991538822550451330689 : Rat) / (1 * 2 ^ 234))
def q11EdgeS002G023082P01AtanP4 : Rat := ((35360564651116546499724318843913545291457936664880801007714773375038465797194784570881 : Rat) / (1 * 2 ^ 312))
def q11EdgeS002G023082P01AtanP5 : Rat := ((86228134252052869007969987006215666682490538068656173480655738161662654460701283000326018441110876321291649 : Rat) / (1 * 2 ^ 390))
def q11EdgeS002G023082P01AtanP6 : Rat := ((210270712867569442584995402182825460172373624962346583280985243863366153474614668259918558916881496113002266403684173290833214721 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS002G023082P01AtanH6_exact : hsum (-q11EdgeS002G023082P01AtanDown ^ 2) 6 0 = q11EdgeS002G023082P01AtanH6 := by
  have hBridge1 : q11EdgeS002G023082P01AtanDown = N3.frac (49381570623) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (49381570623 : Int) * (49381570623 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2438539517194336608129 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G023082P01AtanDown * q11EdgeS002G023082P01AtanDown) = N3.frac (2438539517194336608129) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G023082P01AtanDown ^ 2) = (q11EdgeS002G023082P01AtanDown * q11EdgeS002G023082P01AtanDown) := pow_two q11EdgeS002G023082P01AtanDown
  have hBridge8 : (q11EdgeS002G023082P01AtanDown ^ 2) = N3.frac (2438539517194336608129) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G023082P01AtanDown ^ 2)) = N3.frac (-2438539517194336608129) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2438539517194336608129) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G023082P01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G023082P01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G023082P01AtanH5_exact : hsum (-q11EdgeS002G023082P01AtanDown ^ 2) 5 1 = q11EdgeS002G023082P01AtanH5 := by
  have hBridge1 : q11EdgeS002G023082P01AtanDown = N3.frac (49381570623) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (49381570623 : Int) * (49381570623 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2438539517194336608129 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G023082P01AtanDown * q11EdgeS002G023082P01AtanDown) = N3.frac (2438539517194336608129) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G023082P01AtanDown ^ 2) = (q11EdgeS002G023082P01AtanDown * q11EdgeS002G023082P01AtanDown) := pow_two q11EdgeS002G023082P01AtanDown
  have hBridge8 : (q11EdgeS002G023082P01AtanDown ^ 2) = N3.frac (2438539517194336608129) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G023082P01AtanDown ^ 2)) = N3.frac (-2438539517194336608129) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2438539517194336608129) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G023082P01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G023082P01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-2438539517194336608129 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G023082P01AtanDown ^ 2)) * q11EdgeS002G023082P01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G023082P01AtanDown ^ 2)) * q11EdgeS002G023082P01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G023082P01AtanDown ^ 2)) * q11EdgeS002G023082P01AtanH6)) = q11EdgeS002G023082P01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G023082P01AtanDown ^ 2) 5 0 q11EdgeS002G023082P01AtanH6 q11EdgeS002G023082P01AtanH5 q11EdgeS002G023082P01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_4b37d70469b2139f : q11EdgeS002G023082P01AtanH4 = N3.frac (300236286207771018269893) (((9 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS002G023082P01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G023082P01AtanH4_exact : hsum (-q11EdgeS002G023082P01AtanDown ^ 2) 4 2 = q11EdgeS002G023082P01AtanH4 := by
  have hBridge1 : q11EdgeS002G023082P01AtanDown = N3.frac (49381570623) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (49381570623 : Int) * (49381570623 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2438539517194336608129 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G023082P01AtanDown * q11EdgeS002G023082P01AtanDown) = N3.frac (2438539517194336608129) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G023082P01AtanDown ^ 2) = (q11EdgeS002G023082P01AtanDown * q11EdgeS002G023082P01AtanDown) := pow_two q11EdgeS002G023082P01AtanDown
  have hBridge8 : (q11EdgeS002G023082P01AtanDown ^ 2) = N3.frac (2438539517194336608129) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G023082P01AtanDown ^ 2)) = N3.frac (-2438539517194336608129) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2438539517194336608129) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G023082P01AtanH4 = N3.frac (300236286207771018269893) (((9 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_4b37d70469b2139f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G023082P01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-2438539517194336608129 : Int) * (1 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (-221685410654030600739 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G023082P01AtanDown ^ 2)) * q11EdgeS002G023082P01AtanH5) = N3.frac (-221685410654030600739) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 78 : Nat) : Int) + (-221685410654030600739 : Int) * 9) * (((9 * 2 ^ 78 : Nat) : Int) : Int) = (300236286207771018269893 : Int) * 9 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G023082P01AtanDown ^ 2)) * q11EdgeS002G023082P01AtanH5)) = N3.frac (300236286207771018269893) (((9 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (300236286207771018269893 : Int) * ((9 * 2 ^ 78 : Nat) : Int) = (300236286207771018269893 : Int) * ((9 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G023082P01AtanDown ^ 2)) * q11EdgeS002G023082P01AtanH5)) = q11EdgeS002G023082P01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G023082P01AtanDown ^ 2) 4 1 q11EdgeS002G023082P01AtanH5 q11EdgeS002G023082P01AtanH4 q11EdgeS002G023082P01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_c43855c238983ac0 : q11EdgeS002G023082P01AtanH3 = N3.frac (90774411628859962363923490650323652787551526005) (((7 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS002G023082P01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G023082P01AtanH3_exact : hsum (-q11EdgeS002G023082P01AtanDown ^ 2) 3 3 = q11EdgeS002G023082P01AtanH3 := by
  have hBridge1 : q11EdgeS002G023082P01AtanDown = N3.frac (49381570623) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (49381570623 : Int) * (49381570623 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2438539517194336608129 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G023082P01AtanDown * q11EdgeS002G023082P01AtanDown) = N3.frac (2438539517194336608129) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G023082P01AtanDown ^ 2) = (q11EdgeS002G023082P01AtanDown * q11EdgeS002G023082P01AtanDown) := pow_two q11EdgeS002G023082P01AtanDown
  have hBridge8 : (q11EdgeS002G023082P01AtanDown ^ 2) = N3.frac (2438539517194336608129) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G023082P01AtanDown ^ 2)) = N3.frac (-2438539517194336608129) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2438539517194336608129) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G023082P01AtanH3 = N3.frac (90774411628859962363923490650323652787551526005) (((7 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_c43855c238983ac0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G023082P01AtanH4 = N3.frac (300236286207771018269893) (((9 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_4b37d70469b2139f
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt22 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-2438539517194336608129 : Int) * (300236286207771018269893 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (-81348672045924289115258770634862277277751133 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((9 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G023082P01AtanDown ^ 2)) * q11EdgeS002G023082P01AtanH4) = N3.frac (-81348672045924289115258770634862277277751133) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((7 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 156 : Nat) : Int) + (-81348672045924289115258770634862277277751133 : Int) * 7) * (((7 * 2 ^ 156 : Nat) : Int) : Int) = (90774411628859962363923490650323652787551526005 : Int) * 7 * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G023082P01AtanDown ^ 2)) * q11EdgeS002G023082P01AtanH4)) = N3.frac (90774411628859962363923490650323652787551526005) (((7 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((7 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt31 : (((7 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt32 : (90774411628859962363923490650323652787551526005 : Int) * ((7 * 2 ^ 156 : Nat) : Int) = (90774411628859962363923490650323652787551526005 : Int) * ((7 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G023082P01AtanDown ^ 2)) * q11EdgeS002G023082P01AtanH4)) = q11EdgeS002G023082P01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G023082P01AtanDown ^ 2) 3 2 q11EdgeS002G023082P01AtanH4 q11EdgeS002G023082P01AtanH3 q11EdgeS002G023082P01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_38e41bc4ce80d340 : q11EdgeS002G023082P01AtanH2 = N3.frac (27448873251514369330350153116102151992624663499456089149947504296701009) (((5 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS002G023082P01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G023082P01AtanH2_exact : hsum (-q11EdgeS002G023082P01AtanDown ^ 2) 2 4 = q11EdgeS002G023082P01AtanH2 := by
  have hBridge1 : q11EdgeS002G023082P01AtanDown = N3.frac (49381570623) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (49381570623 : Int) * (49381570623 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2438539517194336608129 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G023082P01AtanDown * q11EdgeS002G023082P01AtanDown) = N3.frac (2438539517194336608129) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G023082P01AtanDown ^ 2) = (q11EdgeS002G023082P01AtanDown * q11EdgeS002G023082P01AtanDown) := pow_two q11EdgeS002G023082P01AtanDown
  have hBridge8 : (q11EdgeS002G023082P01AtanDown ^ 2) = N3.frac (2438539517194336608129) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G023082P01AtanDown ^ 2)) = N3.frac (-2438539517194336608129) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2438539517194336608129) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G023082P01AtanH2 = N3.frac (27448873251514369330350153116102151992624663499456089149947504296701009) (((5 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_38e41bc4ce80d340
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G023082P01AtanH3 = N3.frac (90774411628859962363923490650323652787551526005) (((7 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_c43855c238983ac0
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((7 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt22 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-2438539517194336608129 : Int) * (90774411628859962363923490650323652787551526005 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (-31622427129577163877774066601189963435954477845091414140518519699235 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((7 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G023082P01AtanDown ^ 2)) * q11EdgeS002G023082P01AtanH3) = N3.frac (-31622427129577163877774066601189963435954477845091414140518519699235) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((5 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 234 : Nat) : Int) + (-31622427129577163877774066601189963435954477845091414140518519699235 : Int) * 5) * (((5 * 2 ^ 234 : Nat) : Int) : Int) = (27448873251514369330350153116102151992624663499456089149947504296701009 : Int) * 5 * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G023082P01AtanDown ^ 2)) * q11EdgeS002G023082P01AtanH3)) = N3.frac (27448873251514369330350153116102151992624663499456089149947504296701009) (((5 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((5 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4)
  have hInt31 : (((5 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4)
  have hInt32 : (27448873251514369330350153116102151992624663499456089149947504296701009 : Int) * ((5 * 2 ^ 234 : Nat) : Int) = (27448873251514369330350153116102151992624663499456089149947504296701009 : Int) * ((5 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G023082P01AtanDown ^ 2)) * q11EdgeS002G023082P01AtanH3)) = q11EdgeS002G023082P01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G023082P01AtanDown ^ 2) 2 3 q11EdgeS002G023082P01AtanH3 q11EdgeS002G023082P01AtanH2 q11EdgeS002G023082P01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_bf45cb0d446c0ff8 : q11EdgeS002G023082P01AtanH1 = N3.frac (41517691308951445874887606257017122876848368822346447981646867756263302199022029200435442553997) (((15 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS002G023082P01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G023082P01AtanH1_exact : hsum (-q11EdgeS002G023082P01AtanDown ^ 2) 1 5 = q11EdgeS002G023082P01AtanH1 := by
  have hBridge1 : q11EdgeS002G023082P01AtanDown = N3.frac (49381570623) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (49381570623 : Int) * (49381570623 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2438539517194336608129 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G023082P01AtanDown * q11EdgeS002G023082P01AtanDown) = N3.frac (2438539517194336608129) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G023082P01AtanDown ^ 2) = (q11EdgeS002G023082P01AtanDown * q11EdgeS002G023082P01AtanDown) := pow_two q11EdgeS002G023082P01AtanDown
  have hBridge8 : (q11EdgeS002G023082P01AtanDown ^ 2) = N3.frac (2438539517194336608129) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G023082P01AtanDown ^ 2)) = N3.frac (-2438539517194336608129) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2438539517194336608129) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G023082P01AtanH1 = N3.frac (41517691308951445874887606257017122876848368822346447981646867756263302199022029200435442553997) (((15 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_bf45cb0d446c0ff8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G023082P01AtanH2 = N3.frac (27448873251514369330350153116102151992624663499456089149947504296701009) (((5 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_38e41bc4ce80d340
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((5 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4)
  have hInt22 : (((5 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4)
  have hInt23 : (-2438539517194336608129 : Int) * (27448873251514369330350153116102151992624663499456089149947504296701009 : Int) * (((5 * 2 ^ 312 : Nat) : Int) : Int) = (-66935162126276390630053813868980620495234626643975477127096215504808940043702180733511902161 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((5 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G023082P01AtanDown ^ 2)) * q11EdgeS002G023082P01AtanH2) = N3.frac (-66935162126276390630053813868980620495234626643975477127096215504808940043702180733511902161) (((5 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((5 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4)
  have hInt27 : (((15 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 15 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 14)
  have hInt28 : ((1 : Int) * ((5 * 2 ^ 312 : Nat) : Int) + (-66935162126276390630053813868980620495234626643975477127096215504808940043702180733511902161 : Int) * 3) * (((15 * 2 ^ 312 : Nat) : Int) : Int) = (41517691308951445874887606257017122876848368822346447981646867756263302199022029200435442553997 : Int) * 3 * ((5 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G023082P01AtanDown ^ 2)) * q11EdgeS002G023082P01AtanH2)) = N3.frac (41517691308951445874887606257017122876848368822346447981646867756263302199022029200435442553997) (((15 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((15 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 15 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 14)
  have hInt31 : (((15 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 15 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 14)
  have hInt32 : (41517691308951445874887606257017122876848368822346447981646867756263302199022029200435442553997 : Int) * ((15 * 2 ^ 312 : Nat) : Int) = (41517691308951445874887606257017122876848368822346447981646867756263302199022029200435442553997 : Int) * ((15 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G023082P01AtanDown ^ 2)) * q11EdgeS002G023082P01AtanH2)) = q11EdgeS002G023082P01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G023082P01AtanDown ^ 2) 1 4 q11EdgeS002G023082P01AtanH2 q11EdgeS002G023082P01AtanH1 q11EdgeS002G023082P01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_5f7b728a5d14e129 : q11EdgeS002G023082P01AtanH0 = N3.frac (12574894472539715359960449981379906851298873814263861704194716562477762441214961581051370338786150168859711688260967249) (((5 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS002G023082P01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G023082P01AtanH0_exact : hsum (-q11EdgeS002G023082P01AtanDown ^ 2) 0 6 = q11EdgeS002G023082P01AtanH0 := by
  have hBridge1 : q11EdgeS002G023082P01AtanDown = N3.frac (49381570623) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (49381570623 : Int) * (49381570623 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2438539517194336608129 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G023082P01AtanDown * q11EdgeS002G023082P01AtanDown) = N3.frac (2438539517194336608129) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G023082P01AtanDown ^ 2) = (q11EdgeS002G023082P01AtanDown * q11EdgeS002G023082P01AtanDown) := pow_two q11EdgeS002G023082P01AtanDown
  have hBridge8 : (q11EdgeS002G023082P01AtanDown ^ 2) = N3.frac (2438539517194336608129) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G023082P01AtanDown ^ 2)) = N3.frac (-2438539517194336608129) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2438539517194336608129) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G023082P01AtanH0 = N3.frac (12574894472539715359960449981379906851298873814263861704194716562477762441214961581051370338786150168859711688260967249) (((5 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_5f7b728a5d14e129
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G023082P01AtanH1 = N3.frac (41517691308951445874887606257017122876848368822346447981646867756263302199022029200435442553997) (((15 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_bf45cb0d446c0ff8
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((15 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 15 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 14)
  have hInt22 : (((5 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4)
  have hInt23 : (-2438539517194336608129 : Int) * (41517691308951445874887606257017122876848368822346447981646867756263302199022029200435442553997 : Int) * (((5 * 2 ^ 390 : Nat) : Int) : Int) = (-33747510306517987968842850666049566326642752285081229548737326880868525664145814601194862777022836198409268637213871 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((15 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G023082P01AtanDown ^ 2)) * q11EdgeS002G023082P01AtanH1) = N3.frac (-33747510306517987968842850666049566326642752285081229548737326880868525664145814601194862777022836198409268637213871) (((5 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((5 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4)
  have hInt27 : (((5 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4)
  have hInt28 : ((1 : Int) * ((5 * 2 ^ 390 : Nat) : Int) + (-33747510306517987968842850666049566326642752285081229548737326880868525664145814601194862777022836198409268637213871 : Int) * 1) * (((5 * 2 ^ 390 : Nat) : Int) : Int) = (12574894472539715359960449981379906851298873814263861704194716562477762441214961581051370338786150168859711688260967249 : Int) * 1 * ((5 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G023082P01AtanDown ^ 2)) * q11EdgeS002G023082P01AtanH1)) = N3.frac (12574894472539715359960449981379906851298873814263861704194716562477762441214961581051370338786150168859711688260967249) (((5 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((5 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4)
  have hInt31 : (((5 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4)
  have hInt32 : (12574894472539715359960449981379906851298873814263861704194716562477762441214961581051370338786150168859711688260967249 : Int) * ((5 * 2 ^ 390 : Nat) : Int) = (12574894472539715359960449981379906851298873814263861704194716562477762441214961581051370338786150168859711688260967249 : Int) * ((5 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G023082P01AtanDown ^ 2)) * q11EdgeS002G023082P01AtanH1)) = q11EdgeS002G023082P01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G023082P01AtanDown ^ 2) 0 5 q11EdgeS002G023082P01AtanH1 q11EdgeS002G023082P01AtanH0 q11EdgeS002G023082P01AtanH1_exact hBridge33
theorem q11EdgeS002G023082P01AtanP0_exact : (q11EdgeS002G023082P01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G023082P01AtanP0 := by
  have hBridge1 : q11EdgeS002G023082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G023082P01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_b07192ee4a735d58 : q11EdgeS002G023082P01AtanP1 = N3.frac (2438539517194336608129) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS002G023082P01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G023082P01AtanP1_exact : (q11EdgeS002G023082P01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G023082P01AtanP1 := by
  have hBridge1 : q11EdgeS002G023082P01AtanP1 = N3.frac (2438539517194336608129) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_b07192ee4a735d58
  have hBridge2 : q11EdgeS002G023082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G023082P01AtanDown = N3.frac (49381570623) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (49381570623 : Int) * (49381570623 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2438539517194336608129 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G023082P01AtanDown * q11EdgeS002G023082P01AtanDown) = N3.frac (2438539517194336608129) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G023082P01AtanDown ^ 2) = (q11EdgeS002G023082P01AtanDown * q11EdgeS002G023082P01AtanDown) := pow_two q11EdgeS002G023082P01AtanDown
  have hBridge10 : (q11EdgeS002G023082P01AtanDown ^ 2) = N3.frac (2438539517194336608129) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (2438539517194336608129 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2438539517194336608129 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G023082P01AtanP0 * (q11EdgeS002G023082P01AtanDown ^ 2)) = N3.frac (2438539517194336608129) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2438539517194336608129 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (2438539517194336608129 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G023082P01AtanP0 * (q11EdgeS002G023082P01AtanDown ^ 2)) = q11EdgeS002G023082P01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G023082P01AtanDown ^ 2) 0 q11EdgeS002G023082P01AtanP0 q11EdgeS002G023082P01AtanP1 q11EdgeS002G023082P01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_625b1edbdb3c608a : q11EdgeS002G023082P01AtanP2 = N3.frac (5946474976918388286082386584645084508880641) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS002G023082P01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G023082P01AtanP2_exact : (q11EdgeS002G023082P01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G023082P01AtanP2 := by
  have hBridge1 : q11EdgeS002G023082P01AtanP2 = N3.frac (5946474976918388286082386584645084508880641) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_625b1edbdb3c608a
  have hBridge2 : q11EdgeS002G023082P01AtanP1 = N3.frac (2438539517194336608129) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_b07192ee4a735d58
  have hBridge3 : q11EdgeS002G023082P01AtanDown = N3.frac (49381570623) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (49381570623 : Int) * (49381570623 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2438539517194336608129 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G023082P01AtanDown * q11EdgeS002G023082P01AtanDown) = N3.frac (2438539517194336608129) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G023082P01AtanDown ^ 2) = (q11EdgeS002G023082P01AtanDown * q11EdgeS002G023082P01AtanDown) := pow_two q11EdgeS002G023082P01AtanDown
  have hBridge10 : (q11EdgeS002G023082P01AtanDown ^ 2) = N3.frac (2438539517194336608129) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2438539517194336608129 : Int) * (2438539517194336608129 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (5946474976918388286082386584645084508880641 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G023082P01AtanP1 * (q11EdgeS002G023082P01AtanDown ^ 2)) = N3.frac (5946474976918388286082386584645084508880641) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5946474976918388286082386584645084508880641 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (5946474976918388286082386584645084508880641 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G023082P01AtanP1 * (q11EdgeS002G023082P01AtanDown ^ 2)) = q11EdgeS002G023082P01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G023082P01AtanDown ^ 2) 1 q11EdgeS002G023082P01AtanP1 q11EdgeS002G023082P01AtanP2 q11EdgeS002G023082P01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_3f99242483a488e9 : q11EdgeS002G023082P01AtanP3 = N3.frac (14500714219222770496900093948694360701019238991538822550451330689) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS002G023082P01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G023082P01AtanP3_exact : (q11EdgeS002G023082P01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G023082P01AtanP3 := by
  have hBridge1 : q11EdgeS002G023082P01AtanP3 = N3.frac (14500714219222770496900093948694360701019238991538822550451330689) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_3f99242483a488e9
  have hBridge2 : q11EdgeS002G023082P01AtanP2 = N3.frac (5946474976918388286082386584645084508880641) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_625b1edbdb3c608a
  have hBridge3 : q11EdgeS002G023082P01AtanDown = N3.frac (49381570623) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (49381570623 : Int) * (49381570623 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2438539517194336608129 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G023082P01AtanDown * q11EdgeS002G023082P01AtanDown) = N3.frac (2438539517194336608129) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G023082P01AtanDown ^ 2) = (q11EdgeS002G023082P01AtanDown * q11EdgeS002G023082P01AtanDown) := pow_two q11EdgeS002G023082P01AtanDown
  have hBridge10 : (q11EdgeS002G023082P01AtanDown ^ 2) = N3.frac (2438539517194336608129) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5946474976918388286082386584645084508880641 : Int) * (2438539517194336608129 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (14500714219222770496900093948694360701019238991538822550451330689 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G023082P01AtanP2 * (q11EdgeS002G023082P01AtanDown ^ 2)) = N3.frac (14500714219222770496900093948694360701019238991538822550451330689) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (14500714219222770496900093948694360701019238991538822550451330689 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (14500714219222770496900093948694360701019238991538822550451330689 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G023082P01AtanP2 * (q11EdgeS002G023082P01AtanDown ^ 2)) = q11EdgeS002G023082P01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G023082P01AtanDown ^ 2) 2 q11EdgeS002G023082P01AtanP2 q11EdgeS002G023082P01AtanP3 q11EdgeS002G023082P01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_781b237c6233ce92 : q11EdgeS002G023082P01AtanP4 = N3.frac (35360564651116546499724318843913545291457936664880801007714773375038465797194784570881) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS002G023082P01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G023082P01AtanP4_exact : (q11EdgeS002G023082P01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G023082P01AtanP4 := by
  have hBridge1 : q11EdgeS002G023082P01AtanP4 = N3.frac (35360564651116546499724318843913545291457936664880801007714773375038465797194784570881) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_781b237c6233ce92
  have hBridge2 : q11EdgeS002G023082P01AtanP3 = N3.frac (14500714219222770496900093948694360701019238991538822550451330689) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_3f99242483a488e9
  have hBridge3 : q11EdgeS002G023082P01AtanDown = N3.frac (49381570623) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (49381570623 : Int) * (49381570623 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2438539517194336608129 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G023082P01AtanDown * q11EdgeS002G023082P01AtanDown) = N3.frac (2438539517194336608129) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G023082P01AtanDown ^ 2) = (q11EdgeS002G023082P01AtanDown * q11EdgeS002G023082P01AtanDown) := pow_two q11EdgeS002G023082P01AtanDown
  have hBridge10 : (q11EdgeS002G023082P01AtanDown ^ 2) = N3.frac (2438539517194336608129) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (14500714219222770496900093948694360701019238991538822550451330689 : Int) * (2438539517194336608129 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (35360564651116546499724318843913545291457936664880801007714773375038465797194784570881 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G023082P01AtanP3 * (q11EdgeS002G023082P01AtanDown ^ 2)) = N3.frac (35360564651116546499724318843913545291457936664880801007714773375038465797194784570881) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (35360564651116546499724318843913545291457936664880801007714773375038465797194784570881 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (35360564651116546499724318843913545291457936664880801007714773375038465797194784570881 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G023082P01AtanP3 * (q11EdgeS002G023082P01AtanDown ^ 2)) = q11EdgeS002G023082P01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G023082P01AtanDown ^ 2) 3 q11EdgeS002G023082P01AtanP3 q11EdgeS002G023082P01AtanP4 q11EdgeS002G023082P01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_47678699c8e8b9e7 : q11EdgeS002G023082P01AtanP5 = N3.frac (86228134252052869007969987006215666682490538068656173480655738161662654460701283000326018441110876321291649) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS002G023082P01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G023082P01AtanP5_exact : (q11EdgeS002G023082P01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G023082P01AtanP5 := by
  have hBridge1 : q11EdgeS002G023082P01AtanP5 = N3.frac (86228134252052869007969987006215666682490538068656173480655738161662654460701283000326018441110876321291649) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_47678699c8e8b9e7
  have hBridge2 : q11EdgeS002G023082P01AtanP4 = N3.frac (35360564651116546499724318843913545291457936664880801007714773375038465797194784570881) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_781b237c6233ce92
  have hBridge3 : q11EdgeS002G023082P01AtanDown = N3.frac (49381570623) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (49381570623 : Int) * (49381570623 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2438539517194336608129 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G023082P01AtanDown * q11EdgeS002G023082P01AtanDown) = N3.frac (2438539517194336608129) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G023082P01AtanDown ^ 2) = (q11EdgeS002G023082P01AtanDown * q11EdgeS002G023082P01AtanDown) := pow_two q11EdgeS002G023082P01AtanDown
  have hBridge10 : (q11EdgeS002G023082P01AtanDown ^ 2) = N3.frac (2438539517194336608129) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (35360564651116546499724318843913545291457936664880801007714773375038465797194784570881 : Int) * (2438539517194336608129 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (86228134252052869007969987006215666682490538068656173480655738161662654460701283000326018441110876321291649 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G023082P01AtanP4 * (q11EdgeS002G023082P01AtanDown ^ 2)) = N3.frac (86228134252052869007969987006215666682490538068656173480655738161662654460701283000326018441110876321291649) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (86228134252052869007969987006215666682490538068656173480655738161662654460701283000326018441110876321291649 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (86228134252052869007969987006215666682490538068656173480655738161662654460701283000326018441110876321291649 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G023082P01AtanP4 * (q11EdgeS002G023082P01AtanDown ^ 2)) = q11EdgeS002G023082P01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G023082P01AtanDown ^ 2) 4 q11EdgeS002G023082P01AtanP4 q11EdgeS002G023082P01AtanP5 q11EdgeS002G023082P01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_a0ef3ffb2e681199 : q11EdgeS002G023082P01AtanP6 = N3.frac (210270712867569442584995402182825460172373624962346583280985243863366153474614668259918558916881496113002266403684173290833214721) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS002G023082P01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G023082P01AtanP6_exact : (q11EdgeS002G023082P01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G023082P01AtanP6 := by
  have hBridge1 : q11EdgeS002G023082P01AtanP6 = N3.frac (210270712867569442584995402182825460172373624962346583280985243863366153474614668259918558916881496113002266403684173290833214721) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_a0ef3ffb2e681199
  have hBridge2 : q11EdgeS002G023082P01AtanP5 = N3.frac (86228134252052869007969987006215666682490538068656173480655738161662654460701283000326018441110876321291649) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_47678699c8e8b9e7
  have hBridge3 : q11EdgeS002G023082P01AtanDown = N3.frac (49381570623) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (49381570623 : Int) * (49381570623 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2438539517194336608129 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G023082P01AtanDown * q11EdgeS002G023082P01AtanDown) = N3.frac (2438539517194336608129) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G023082P01AtanDown ^ 2) = (q11EdgeS002G023082P01AtanDown * q11EdgeS002G023082P01AtanDown) := pow_two q11EdgeS002G023082P01AtanDown
  have hBridge10 : (q11EdgeS002G023082P01AtanDown ^ 2) = N3.frac (2438539517194336608129) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (86228134252052869007969987006215666682490538068656173480655738161662654460701283000326018441110876321291649 : Int) * (2438539517194336608129 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (210270712867569442584995402182825460172373624962346583280985243863366153474614668259918558916881496113002266403684173290833214721 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G023082P01AtanP5 * (q11EdgeS002G023082P01AtanDown ^ 2)) = N3.frac (210270712867569442584995402182825460172373624962346583280985243863366153474614668259918558916881496113002266403684173290833214721) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (210270712867569442584995402182825460172373624962346583280985243863366153474614668259918558916881496113002266403684173290833214721 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (210270712867569442584995402182825460172373624962346583280985243863366153474614668259918558916881496113002266403684173290833214721 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G023082P01AtanP5 * (q11EdgeS002G023082P01AtanDown ^ 2)) = q11EdgeS002G023082P01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G023082P01AtanDown ^ 2) 5 q11EdgeS002G023082P01AtanP5 q11EdgeS002G023082P01AtanP6 q11EdgeS002G023082P01AtanP5_exact hBridge19
def q11EdgeS002G023082P01AtanSeries : QI := ⟨((2439788962239707541174689905955481321059638769793337624242612504214954550811873496990384405431265855405253372814885636577401112288169717831016317520140229 : Rat) / (65 * 2 ^ 507)), ((2439788962264581109525691274761336050239318082516497594573040830277411503731223329641703366919664477737407345211704766751784733513744308637342012217272379 : Rat) / (65 * 2 ^ 507))⟩
def q11EdgeS002G023082P01AtanShifted : QI := ⟨((2439788962239707541174689905955481321059638769793337624242612504214954550811873496990384405431265855405253372814885636577401112288169717831016317520140229 : Rat) / (65 * 2 ^ 507)), ((2439788962264581109525691274761336050239318082516497594573040830277411503731223329641703366919664477737407345211704766751784733513744308637342012217272379 : Rat) / (65 * 2 ^ 507))⟩
def q11EdgeS002G023082P01AtanPositive : QI := ⟨((769428942945408273712425061022443458756776470350811372375962891317444722484425696057772813380862818874312975968682660890997755247818815449730206049635843655603050938097 : Rat) / (1239776611328125 * 2 ^ 507)), ((769428942945882699380896863125377995327749447113796374799490430287969480788294080487020061599758408394105494741524624527622291901056751274321063222972654384649271083279 : Rat) / (1239776611328125 * 2 ^ 507))⟩
def q11EdgeS002G023082P01AtanValue : QI := ⟨((1628610028239 : Rat) / 1099511627776), ((1628610028241 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_7e8ac3e21e31fda8 : q11EdgeS002G023082P01AtanSeries.lo = N3.frac (2439788962239707541174689905955481321059638769793337624242612504214954550811873496990384405431265855405253372814885636577401112288169717831016317520140229) (((65 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G023082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_6d8a1096df1a390f : q11EdgeS002G023082P01AtanSeries.hi = N3.frac (2439788962264581109525691274761336050239318082516497594573040830277411503731223329641703366919664477737407345211704766751784733513744308637342012217272379) (((65 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G023082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G023082P01AtanSeries_exact : atser q11EdgeS002G023082P01AtanRatio = q11EdgeS002G023082P01AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G023082P01AtanRatio q11EdgeS002G023082P01AtanDown q11EdgeS002G023082P01AtanUp q11EdgeS002G023082P01AtanH0 q11EdgeS002G023082P01AtanP6 q11EdgeS002G023082P01AtanSeries
    q11EdgeS002G023082P01AtanDown_exact q11EdgeS002G023082P01AtanUp_exact q11EdgeS002G023082P01AtanH0_exact q11EdgeS002G023082P01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G023082P01AtanDown = N3.frac (49381570623) (549755813888) := rfl
  have hBridge5 : q11EdgeS002G023082P01AtanUp = N3.frac (98763141247) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G023082P01AtanH0 = N3.frac (12574894472539715359960449981379906851298873814263861704194716562477762441214961581051370338786150168859711688260967249) (((5 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_5f7b728a5d14e129
  have hBridge7 : q11EdgeS002G023082P01AtanP6 = N3.frac (210270712867569442584995402182825460172373624962346583280985243863366153474614668259918558916881496113002266403684173290833214721) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_a0ef3ffb2e681199
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (49381570623 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 49381570623 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G023082P01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((5 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4)
  have hInt14 : (((5 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4)
  have hInt15 : (49381570623 : Int) * (12574894472539715359960449981379906851298873814263861704194716562477762441214961581051370338786150168859711688260967249 : Int) * (((5 * 2 ^ 429 : Nat) : Int) : Int) = (620968039472492288220204827242370905170576896539436271502396531273463417857873511238919982975695710657829228113277514260783526127 : Int) * 549755813888 * ((5 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G023082P01AtanDown * q11EdgeS002G023082P01AtanH0) = N3.frac (620968039472492288220204827242370905170576896539436271502396531273463417857873511238919982975695710657829228113277514260783526127) (((5 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (49381570623 : Int) * (210270712867569442584995402182825460172373624962346583280985243863366153474614668259918558916881496113002266403684173290833214721 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (10383498057418435275367694133021483819184541914620633518092723872859693070314541078388884837382369987226121406972590230748650711259184741183 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G023082P01AtanDown * q11EdgeS002G023082P01AtanP6) = N3.frac (10383498057418435275367694133021483819184541914620633518092723872859693070314541078388884837382369987226121406972590230748650711259184741183) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (10383498057418435275367694133021483819184541914620633518092723872859693070314541078388884837382369987226121406972590230748650711259184741183 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (10383498057418435275367694133021483819184541914620633518092723872859693070314541078388884837382369987226121406972590230748650711259184741183 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G023082P01AtanDown * q11EdgeS002G023082P01AtanP6) / (13 : Rat)) = N3.frac (10383498057418435275367694133021483819184541914620633518092723872859693070314541078388884837382369987226121406972590230748650711259184741183) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((5 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((65 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 65 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 64)
  have hInt32 : ((620968039472492288220204827242370905170576896539436271502396531273463417857873511238919982975695710657829228113277514260783526127 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (10383498057418435275367694133021483819184541914620633518092723872859693070314541078388884837382369987226121406972590230748650711259184741183 : Int) * ((5 * 2 ^ 429 : Nat) : Int)) * (((65 * 2 ^ 507 : Nat) : Int) : Int) = (2439788962239707541174689905955481321059638769793337624242612504214954550811873496990384405431265855405253372814885636577401112288169717831016317520140229 : Int) * ((5 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G023082P01AtanDown * q11EdgeS002G023082P01AtanH0) - ((q11EdgeS002G023082P01AtanDown * q11EdgeS002G023082P01AtanP6) / (13 : Rat))) = N3.frac (2439788962239707541174689905955481321059638769793337624242612504214954550811873496990384405431265855405253372814885636577401112288169717831016317520140229) (((65 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((5 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((65 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 65 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 64)
  have hInt37 : ((620968039472492288220204827242370905170576896539436271502396531273463417857873511238919982975695710657829228113277514260783526127 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (10383498057418435275367694133021483819184541914620633518092723872859693070314541078388884837382369987226121406972590230748650711259184741183 : Int) * ((5 * 2 ^ 429 : Nat) : Int)) * (((65 * 2 ^ 507 : Nat) : Int) : Int) = (2439788962239811376155264090308234998000968984631529469661758710550135478050602093921087550842049744253627196514757897791470838190477204338128909367552059 : Int) * ((5 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G023082P01AtanDown * q11EdgeS002G023082P01AtanH0) + ((q11EdgeS002G023082P01AtanDown * q11EdgeS002G023082P01AtanP6) / (13 : Rat))) = N3.frac (2439788962239811376155264090308234998000968984631529469661758710550135478050602093921087550842049744253627196514757897791470838190477204338128909367552059) (((65 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((98763141247 : Int) * 549755813888 - (49381570623 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS002G023082P01AtanUp - q11EdgeS002G023082P01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((65 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 65 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 64)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((65 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 65 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 64)
  have hInt47 : ((2439788962239811376155264090308234998000968984631529469661758710550135478050602093921087550842049744253627196514757897791470838190477204338128909367552059 : Int) * 1099511627776 + (1 : Int) * ((65 * 2 ^ 507 : Nat) : Int)) * (((65 * 2 ^ 507 : Nat) : Int) : Int) = (2439788962264581109525691274761336050239318082516497594573040830277411503731223329641703366919664477737407345211704766751784733513744308637342012217272379 : Int) * ((65 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G023082P01AtanDown * q11EdgeS002G023082P01AtanH0) + ((q11EdgeS002G023082P01AtanDown * q11EdgeS002G023082P01AtanP6) / (13 : Rat))) + (q11EdgeS002G023082P01AtanUp - q11EdgeS002G023082P01AtanDown)) = N3.frac (2439788962264581109525691274761336050239318082516497594573040830277411503731223329641703366919664477737407345211704766751784733513744308637342012217272379) (((65 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G023082P01AtanSeries.lo = N3.frac (2439788962239707541174689905955481321059638769793337624242612504214954550811873496990384405431265855405253372814885636577401112288169717831016317520140229) (((65 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_7e8ac3e21e31fda8
  have hBridge52 : q11EdgeS002G023082P01AtanSeries.hi = N3.frac (2439788962264581109525691274761336050239318082516497594573040830277411503731223329641703366919664477737407345211704766751784733513744308637342012217272379) (((65 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_6d8a1096df1a390f
  have hInt53 : (((65 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 65 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 64)
  have hInt54 : (((65 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 65 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 64)
  have hInt55 : (2439788962239707541174689905955481321059638769793337624242612504214954550811873496990384405431265855405253372814885636577401112288169717831016317520140229 : Int) * ((65 * 2 ^ 507 : Nat) : Int) = (2439788962239707541174689905955481321059638769793337624242612504214954550811873496990384405431265855405253372814885636577401112288169717831016317520140229 : Int) * ((65 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G023082P01AtanDown * q11EdgeS002G023082P01AtanH0) - ((q11EdgeS002G023082P01AtanDown * q11EdgeS002G023082P01AtanP6) / (13 : Rat))) = q11EdgeS002G023082P01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((65 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 65 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 64)
  have hInt58 : (((65 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 65 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 64)
  have hInt59 : (2439788962264581109525691274761336050239318082516497594573040830277411503731223329641703366919664477737407345211704766751784733513744308637342012217272379 : Int) * ((65 * 2 ^ 507 : Nat) : Int) = (2439788962264581109525691274761336050239318082516497594573040830277411503731223329641703366919664477737407345211704766751784733513744308637342012217272379 : Int) * ((65 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G023082P01AtanDown * q11EdgeS002G023082P01AtanH0) + ((q11EdgeS002G023082P01AtanDown * q11EdgeS002G023082P01AtanP6) / (13 : Rat))) + (q11EdgeS002G023082P01AtanUp - q11EdgeS002G023082P01AtanDown)) = q11EdgeS002G023082P01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_1e3d3b89f6614d41 : q11EdgeS002G023082P01AtanShifted.lo = N3.frac (2439788962239707541174689905955481321059638769793337624242612504214954550811873496990384405431265855405253372814885636577401112288169717831016317520140229) (((65 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G023082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8563e15b3c812077 : q11EdgeS002G023082P01AtanShifted.hi = N3.frac (2439788962264581109525691274761336050239318082516497594573040830277411503731223329641703366919664477737407345211704766751784733513744308637342012217272379) (((65 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G023082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G023082P01AtanShifted_exact : atanS q11EdgeS002G023082P01AtanReduced = q11EdgeS002G023082P01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G023082P01AtanReduced q11EdgeS002G023082P01AtanRatio q11EdgeS002G023082P01AtanIndex q11EdgeS002G023082P01AtanSeries q11EdgeS002G023082P01AtanShifted
    q11EdgeS002G023082P01AtanIndex_exact q11EdgeS002G023082P01AtanRatio_exact q11EdgeS002G023082P01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G023082P01AtanSeries.lo = N3.frac (2439788962239707541174689905955481321059638769793337624242612504214954550811873496990384405431265855405253372814885636577401112288169717831016317520140229) (((65 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_7e8ac3e21e31fda8
  have hBridge5 : q11EdgeS002G023082P01AtanSeries.hi = N3.frac (2439788962264581109525691274761336050239318082516497594573040830277411503731223329641703366919664477737407345211704766751784733513744308637342012217272379) (((65 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_6d8a1096df1a390f
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((65 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 65 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 64)
  have hInt8 : (((65 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 65 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 64)
  have hInt9 : ((0 : Int) * ((65 * 2 ^ 507 : Nat) : Int) + (2439788962239707541174689905955481321059638769793337624242612504214954550811873496990384405431265855405253372814885636577401112288169717831016317520140229 : Int) * 1) * (((65 * 2 ^ 507 : Nat) : Int) : Int) = (2439788962239707541174689905955481321059638769793337624242612504214954550811873496990384405431265855405253372814885636577401112288169717831016317520140229 : Int) * 1 * ((65 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G023082P01AtanSeries.lo) = N3.frac (2439788962239707541174689905955481321059638769793337624242612504214954550811873496990384405431265855405253372814885636577401112288169717831016317520140229) (((65 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((65 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 65 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 64)
  have hInt13 : (((65 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 65 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 64)
  have hInt14 : ((0 : Int) * ((65 * 2 ^ 507 : Nat) : Int) + (2439788962264581109525691274761336050239318082516497594573040830277411503731223329641703366919664477737407345211704766751784733513744308637342012217272379 : Int) * 1) * (((65 * 2 ^ 507 : Nat) : Int) : Int) = (2439788962264581109525691274761336050239318082516497594573040830277411503731223329641703366919664477737407345211704766751784733513744308637342012217272379 : Int) * 1 * ((65 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G023082P01AtanSeries.hi) = N3.frac (2439788962264581109525691274761336050239318082516497594573040830277411503731223329641703366919664477737407345211704766751784733513744308637342012217272379) (((65 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G023082P01AtanShifted.lo = N3.frac (2439788962239707541174689905955481321059638769793337624242612504214954550811873496990384405431265855405253372814885636577401112288169717831016317520140229) (((65 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_1e3d3b89f6614d41
  have hBridge17 : q11EdgeS002G023082P01AtanShifted.hi = N3.frac (2439788962264581109525691274761336050239318082516497594573040830277411503731223329641703366919664477737407345211704766751784733513744308637342012217272379) (((65 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_8563e15b3c812077
  have hInt18 : (((65 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 65 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 64)
  have hInt19 : (((65 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 65 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 64)
  have hInt20 : (2439788962239707541174689905955481321059638769793337624242612504214954550811873496990384405431265855405253372814885636577401112288169717831016317520140229 : Int) * ((65 * 2 ^ 507 : Nat) : Int) = (2439788962239707541174689905955481321059638769793337624242612504214954550811873496990384405431265855405253372814885636577401112288169717831016317520140229 : Int) * ((65 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G023082P01AtanSeries.lo) = q11EdgeS002G023082P01AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((65 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 65 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 64)
  have hInt23 : (((65 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 65 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 64)
  have hInt24 : (2439788962264581109525691274761336050239318082516497594573040830277411503731223329641703366919664477737407345211704766751784733513744308637342012217272379 : Int) * ((65 * 2 ^ 507 : Nat) : Int) = (2439788962264581109525691274761336050239318082516497594573040830277411503731223329641703366919664477737407345211704766751784733513744308637342012217272379 : Int) * ((65 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G023082P01AtanSeries.hi) = q11EdgeS002G023082P01AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G023082P01AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_7cd210944fe3641a : q11EdgeS002G023082P01AtanPositive.lo = N3.frac (769428942945408273712425061022443458756776470350811372375962891317444722484425696057772813380862818874312975968682660890997755247818815449730206049635843655603050938097) (((1239776611328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G023082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_76e6b3015728f051 : q11EdgeS002G023082P01AtanPositive.hi = N3.frac (769428942945882699380896863125377995327749447113796374799490430287969480788294080487020061599758408394105494741524624527622291901056751274321063222972654384649271083279) (((1239776611328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G023082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G023082P01AtanPositive_exact : atanP q11EdgeS002G023082P01AtanMagnitude = q11EdgeS002G023082P01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G023082P01AtanMagnitude q11EdgeS002G023082P01AtanReduced q11EdgeS002G023082P01AtanShifted q11EdgeS002G023082P01AtanPositive
    q11EdgeS002G023082P01AtanReduced_exact q11EdgeS002G023082P01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G023082P01AtanMagnitude = N3.frac (5070190928274948953167) (455427637275000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (455427637275000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 455427637274999999999 rfl
  have hInt7 : (1 : Int) * 455427637275000000000 < (5070190928274948953167 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4614763290999948953166 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G023082P01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G023082P01AtanShifted.lo = N3.frac (2439788962239707541174689905955481321059638769793337624242612504214954550811873496990384405431265855405253372814885636577401112288169717831016317520140229) (((65 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_1e3d3b89f6614d41
  have hBridge24 : q11EdgeS002G023082P01AtanShifted.hi = N3.frac (2439788962264581109525691274761336050239318082516497594573040830277411503731223329641703366919664477737407345211704766751784733513744308637342012217272379) (((65 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_8563e15b3c812077
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((65 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 65 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 64)
  have hInt32 : (((1239776611328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1239776611328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1239776611328124)
  have hInt33 : ((157079632679489661923 : Int) * ((65 * 2 ^ 507 : Nat) : Int) - (2439788962264581109525691274761336050239318082516497594573040830277411503731223329641703366919664477737407345211704766751784733513744308637342012217272379 : Int) * 100000000000000000000) * (((1239776611328125 * 2 ^ 507 : Nat) : Int) : Int) = (769428942945408273712425061022443458756776470350811372375962891317444722484425696057772813380862818874312975968682660890997755247818815449730206049635843655603050938097 : Int) * 100000000000000000000 * ((65 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G023082P01AtanShifted.hi) = N3.frac (769428942945408273712425061022443458756776470350811372375962891317444722484425696057772813380862818874312975968682660890997755247818815449730206049635843655603050938097) (((1239776611328125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((65 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 65 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 64)
  have hInt42 : (((1239776611328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1239776611328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1239776611328124)
  have hInt43 : ((314159265358979323847 : Int) * ((65 * 2 ^ 507 : Nat) : Int) - (2439788962239707541174689905955481321059638769793337624242612504214954550811873496990384405431265855405253372814885636577401112288169717831016317520140229 : Int) * 200000000000000000000) * (((1239776611328125 * 2 ^ 507 : Nat) : Int) : Int) = (769428942945882699380896863125377995327749447113796374799490430287969480788294080487020061599758408394105494741524624527622291901056751274321063222972654384649271083279 : Int) * 200000000000000000000 * ((65 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G023082P01AtanShifted.lo) = N3.frac (769428942945882699380896863125377995327749447113796374799490430287969480788294080487020061599758408394105494741524624527622291901056751274321063222972654384649271083279) (((1239776611328125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G023082P01AtanPositive.lo = N3.frac (769428942945408273712425061022443458756776470350811372375962891317444722484425696057772813380862818874312975968682660890997755247818815449730206049635843655603050938097) (((1239776611328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_7cd210944fe3641a
  have hBridge46 : q11EdgeS002G023082P01AtanPositive.hi = N3.frac (769428942945882699380896863125377995327749447113796374799490430287969480788294080487020061599758408394105494741524624527622291901056751274321063222972654384649271083279) (((1239776611328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_76e6b3015728f051
  have hInt47 : (((1239776611328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1239776611328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1239776611328124)
  have hInt48 : (((1239776611328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1239776611328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1239776611328124)
  have hInt49 : (769428942945408273712425061022443458756776470350811372375962891317444722484425696057772813380862818874312975968682660890997755247818815449730206049635843655603050938097 : Int) * ((1239776611328125 * 2 ^ 507 : Nat) : Int) = (769428942945408273712425061022443458756776470350811372375962891317444722484425696057772813380862818874312975968682660890997755247818815449730206049635843655603050938097 : Int) * ((1239776611328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G023082P01AtanShifted.hi) = q11EdgeS002G023082P01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((1239776611328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1239776611328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1239776611328124)
  have hInt52 : (((1239776611328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1239776611328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1239776611328124)
  have hInt53 : (769428942945882699380896863125377995327749447113796374799490430287969480788294080487020061599758408394105494741524624527622291901056751274321063222972654384649271083279 : Int) * ((1239776611328125 * 2 ^ 507 : Nat) : Int) = (769428942945882699380896863125377995327749447113796374799490430287969480788294080487020061599758408394105494741524624527622291901056751274321063222972654384649271083279 : Int) * ((1239776611328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G023082P01AtanShifted.lo) = q11EdgeS002G023082P01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G023082P01AtanValue_exact : atanI q11EdgeS002G023082P01AtanArgument = q11EdgeS002G023082P01AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G023082P01AtanArgument q11EdgeS002G023082P01AtanMagnitude q11EdgeS002G023082P01AtanPositive q11EdgeS002G023082P01AtanValue
    q11EdgeS002G023082P01AtanMagnitude_exact q11EdgeS002G023082P01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G023082P01AtanArgument = N3.frac (5070190928274948953167) (455427637275000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (455427637275000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 455427637274999999999 rfl
  have hInt7 : (0 : Int) * 455427637275000000000 ≤ (5070190928274948953167 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5070190928274948953167 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G023082P01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G023082P01AtanPositive.lo = N3.frac (769428942945408273712425061022443458756776470350811372375962891317444722484425696057772813380862818874312975968682660890997755247818815449730206049635843655603050938097) (((1239776611328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_7cd210944fe3641a
  have hBridge10 : q11EdgeS002G023082P01AtanPositive.hi = N3.frac (769428942945882699380896863125377995327749447113796374799490430287969480788294080487020061599758408394105494741524624527622291901056751274321063222972654384649271083279) (((1239776611328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_76e6b3015728f051
  have hInt11 : 0 < ((1239776611328125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 1239776611328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1239776611328124)
  have hInt12 : (1628610028239 : Int) * ((1239776611328125 * 2 ^ 507 : Nat) : Int) ≤ (769428942945408273712425061022443458756776470350811372375962891317444722484425696057772813380862818874312975968682660890997755247818815449730206049635843655603050938097 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 258028992584998344513712717334716053728880781743275618647271573841682300185565481421949955375278984840847998935406348455292413180500739002859307157552879858876281782272 rfl
  have hInt13 : (769428942945408273712425061022443458756776470350811372375962891317444722484425696057772813380862818874312975968682660890997755247818815449730206049635843655603050938097 : Int) * 1099511627776 < ((1628610028239 : Int)+1) * ((1239776611328125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 261429966187582762788185061702866819547685949196175580855692144239979557154043517766068980174486079160147202403195713594510129972532831672107378128847120141123718217727 rfl
  have hBridge14 : (rdn q11EdgeS002G023082P01AtanPositive.lo) = N3.frac (1628610028239) 1099511627776 := root129_rdn_cert (1628610028239 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((1239776611328125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 1239776611328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1239776611328124)
  have hInt16 : ((1628610028241 : Int)-1) * ((1239776611328125 * 2 ^ 507 : Nat) : Int) < (769428942945882699380896863125377995327749447113796374799490430287969480788294080487020061599758408394105494741524624527622291901056751274321063222972654384649271083279 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 260206572812565289765507149815832213230177410171893752589260143355320644310931073760537413719712406554358217302049152148907949557585348190575572065183675627980145557503 rfl
  have hInt17 : (769428942945882699380896863125377995327749447113796374799490430287969480788294080487020061599758408394105494741524624527622291901056751274321063222972654384649271083279 : Int) * 1099511627776 ≤ (1628610028241 : Int) * ((1239776611328125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 259252385960015817536390629221750660046389320767557446913703574726341213028677925427481521830052657446636984036552909900894593595448222484391113221216324372019854442496 rfl
  have hBridge18 : (rup q11EdgeS002G023082P01AtanPositive.hi) = N3.frac (1628610028241) 1099511627776 := root129_rup_cert (1628610028241 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G023082P01AtanValue.lo = N3.frac (1628610028239) (1099511627776) := rfl
  have hBridge20 : q11EdgeS002G023082P01AtanValue.hi = N3.frac (1628610028241) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1628610028239 : Int) * 1099511627776 = (1628610028239 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G023082P01AtanPositive.lo) = q11EdgeS002G023082P01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1628610028241 : Int) * 1099511627776 = (1628610028241 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G023082P01AtanPositive.hi) = q11EdgeS002G023082P01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G023082P01 : EV := ⟨⟨((-179655457209 : Rat) / 549755813888), ((-359310914415 : Rat) / 1099511627776)⟩, ⟨((193733236845 : Rat) / 274877906944), ((774932947381 : Rat) / 1099511627776)⟩, ⟨((1628610028239 : Rat) / 1099511627776), ((1628610028241 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS002G023082P01AtU_exact : edge q11EdgeS002G023082P01U q11EdgeS002G023082Y = q11EdgeS002G023082P01 := by
  refine q11Edge082_exact q11EdgeS002G023082P01U q11EdgeS002G023082Y q11EdgeS002G023082P01LogArgument q11EdgeS002G023082P01AtanArgument q11EdgeS002G023082P01LogValue q11EdgeS002G023082P01AtanValue q11EdgeS002G023082P01
    q11EdgeS002G023082P01LogArgument_exact q11EdgeS002G023082P01AtanArgument_exact q11EdgeS002G023082P01LogValue_exact q11EdgeS002G023082P01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G023082P01U = N3.frac (5070190928274948953167) (2515820776323402602500) := rfl
  have hBridge5 : q11EdgeS002G023082Y = N3.frac (182171054910000000) (1006328310529361041) := rfl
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
  have hInt17 : 0 < (2515820776323402602500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2515820776323402602499 rfl
  have hInt18 : (0 : Int) * 2515820776323402602500 ≤ (5070190928274948953167 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5070190928274948953167 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G023082P01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1006328310529361041 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1006328310529361040 rfl
  have hInt22 : (0 : Int) * 1006328310529361041 ≤ (182171054910000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 182171054910000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G023082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G023082P01LogValue.lo = N3.frac (193733236845) (137438953472) := rfl
  have hBridge25 : q11EdgeS002G023082P01LogValue.hi = N3.frac (774932947381) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (193733236845 : Int) * (274877906944 : Int) = (193733236845 : Int) * 2 * 137438953472 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G023082P01LogValue.lo) = N3.frac (193733236845) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (774932947381 : Int) * (1099511627776 : Int) = (774932947381 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G023082P01LogValue.hi) = N3.frac (774932947381) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G023082P01AtanValue.lo = N3.frac (1628610028239) (1099511627776) := rfl
  have hBridge37 : q11EdgeS002G023082P01AtanValue.hi = N3.frac (1628610028241) (1099511627776) := rfl
  have hInt38 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((193733236845 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-81144670099 : Int) * 274877906944 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G023082P01LogValue.lo) - (1 : Rat)) = N3.frac (-81144670099) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (2515820776323402602500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (691543549242006099019442421760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (5070190928274948953167 : Int) * (-81144670099 : Int) * (691543549242006099019442421760000 : Int) = (-411418970213813303970801616253533 : Int) * 2515820776323402602500 * 274877906944 := rfl
  have hBridge47 : (q11EdgeS002G023082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G023082P01LogValue.lo) - (1 : Rat))) = N3.frac (-411418970213813303970801616253533) (691543549242006099019442421760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1006328310529361041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8644294365525076237743030272 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (182171054910000000 : Int) * (1628610028239 : Int) * (8644294365525076237743030272 : Int) = (2317856303760183746902265625 : Int) * 1006328310529361041 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS002G023082Y * q11EdgeS002G023082P01AtanValue.lo) = N3.frac (2317856303760183746902265625) (8644294365525076237743030272) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (691543549242006099019442421760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8644294365525076237743030272 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (691543549242006099019442421760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-411418970213813303970801616253533 : Int) * 8644294365525076237743030272 + (2317856303760183746902265625 : Int) * 691543549242006099019442421760000) * (691543549242006099019442421760000 : Int) = (-225990465912998604218620366253533 : Int) * 691543549242006099019442421760000 * 8644294365525076237743030272 := rfl
  have hBridge57 : ((q11EdgeS002G023082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G023082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS002G023082Y * q11EdgeS002G023082P01AtanValue.lo)) = N3.frac (-225990465912998604218620366253533) (691543549242006099019442421760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((774932947381 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-324578680395 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G023082P01LogValue.hi) - (1 : Rat)) = N3.frac (-324578680395) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (2515820776323402602500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (553234839393604879215553937408000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (5070190928274948953167 : Int) * (-324578680395 : Int) * (553234839393604879215553937408000 : Int) = (-329135176170036604990986303212193 : Int) * 2515820776323402602500 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS002G023082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G023082P01LogValue.hi) - (1 : Rat))) = N3.frac (-329135176170036604990986303212193) (553234839393604879215553937408000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1006328310529361041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8644294365525076237743030272 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (182171054910000000 : Int) * (1628610028241 : Int) * (8644294365525076237743030272 : Int) = (2317856303763030169635234375 : Int) * 1006328310529361041 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS002G023082Y * q11EdgeS002G023082P01AtanValue.hi) = N3.frac (2317856303763030169635234375) (8644294365525076237743030272) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (553234839393604879215553937408000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8644294365525076237743030272 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (553234839393604879215553937408000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-329135176170036604990986303212193 : Int) * 8644294365525076237743030272 + (2317856303763030169635234375 : Int) * 553234839393604879215553937408000) * (553234839393604879215553937408000 : Int) = (-180792372729202674134331303212193 : Int) * 553234839393604879215553937408000 * 8644294365525076237743030272 := rfl
  have hBridge77 : ((q11EdgeS002G023082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G023082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS002G023082Y * q11EdgeS002G023082P01AtanValue.hi)) = N3.frac (-180792372729202674134331303212193) (553234839393604879215553937408000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (691543549242006099019442421760000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-359310914418 : Int) * 691543549242006099019442421760000 ≤ (-225990465912998604218620366253533 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 156684893777650254678653394747392 rfl
  have hInt80 : (-225990465912998604218620366253533 : Int) * 1099511627776 < ((-359310914418 : Int)+1) * 691543549242006099019442421760000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 534858655464355844340789027012607 rfl
  have hBridge81 : (rdn ((q11EdgeS002G023082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G023082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS002G023082Y * q11EdgeS002G023082P01AtanValue.lo))) = N3.frac (-359310914418) 1099511627776 := root129_rdn_cert (-359310914418 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (553234839393604879215553937408000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-359310914415 : Int)-1) * 553234839393604879215553937408000 < (-180792372729202674134331303212193 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 334124205489215139927965913055231 rfl
  have hInt84 : (-180792372729202674134331303212193 : Int) * 1099511627776 ≤ (-359310914415 : Int) * 553234839393604879215553937408000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 219110633904389739287588024352768 rfl
  have hBridge85 : (rup ((q11EdgeS002G023082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G023082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS002G023082Y * q11EdgeS002G023082P01AtanValue.hi))) = N3.frac (-359310914415) 1099511627776 := root129_rup_cert (-359310914415 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G023082P01.g.lo = N3.frac (-179655457209) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-359310914418 : Int) * 549755813888 = (-179655457209 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G023082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G023082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS002G023082Y * q11EdgeS002G023082P01AtanValue.lo))) = q11EdgeS002G023082P01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G023082P01.g.hi = N3.frac (-359310914415) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-359310914415 : Int) * 1099511627776 = (-359310914415 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G023082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G023082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS002G023082Y * q11EdgeS002G023082P01AtanValue.hi))) = q11EdgeS002G023082P01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G023082P01.l.lo = N3.frac (193733236845) (274877906944) := rfl
  have hInt97 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (193733236845 : Int) * 274877906944 = (193733236845 : Int) * 274877906944 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G023082P01LogValue.lo) = q11EdgeS002G023082P01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G023082P01.l.hi = N3.frac (774932947381) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (774932947381 : Int) * 1099511627776 = (774932947381 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G023082P01LogValue.hi) = q11EdgeS002G023082P01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G023082P01.a.lo = N3.frac (1628610028239) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1628610028239 : Int) * 1099511627776 = (1628610028239 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS002G023082P01AtanValue.lo = q11EdgeS002G023082P01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G023082P01.a.hi = N3.frac (1628610028241) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1628610028241 : Int) * 1099511627776 = (1628610028241 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS002G023082P01AtanValue.hi = q11EdgeS002G023082P01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G023082P01_exact : edge (q11EdgeS002G023082X - pinnedEdge 1) q11EdgeS002G023082Y = q11EdgeS002G023082P01 := by
  rw [q11EdgeS002G023082P01U_exact]
  exact q11EdgeS002G023082P01AtU_exact

end Li2Lean.P0.Q11Data
end
